"""Run from the repository root with Python 3.10+. Use --build or --comparator for Lean checks."""
import argparse
import json
import re
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path
import check_mirror as mirror
from check_proof_policy import audit, check_source

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def lean(module, command):
    with tempfile.TemporaryDirectory() as temp:
        probe = Path(temp) / 'Audit.lean'
        probe.write_text(f'import {module}\nset_option pp.all true\n{command}\n')
        result = subprocess.check_output(['lake', 'env', 'lean', str(probe)], text=True)
        return ' '.join(result.split())

def run(*args):
    subprocess.run(args, check=True)

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--build', action='store_true')
parser.add_argument('--comparator', action='store_true')
args = parser.parse_args()
run('python3', 'scripts/check_lean_modules.py')
cfg = json.loads(Path('comparator.json').read_text())
name, = cfg['theorem_names']
challenge = Path('Challenge.lean').read_text()
solution = Path('Solution.lean').read_text()
def statement(text):
    return text.split('theorem '+name.split('.')[-1]+' ',1)[1].split(' :=',1)[0]
require(statement(challenge) == statement(solution), 'Theorem signature differs')
cp, cb = mirror.challenge_block(challenge)
mp, mb = mirror.mirror_block(Path('MultipleRecurrence/Defs.lean').read_text())
require(cb == mb and mirror.context(cp) == mirror.context(mp), 'Definition mirror differs')
anchors = json.loads(Path('docs/frozen-manifest.json').read_text())['anchors']
for a in anchors:
    require(sha256(Path(a['path']).read_bytes()).hexdigest() == a['full_file_sha256'], 'Frozen file changed')
for line in Path('sources/SHA256SUMS').read_text().splitlines():
    digest, file = line.split()
    if not Path(file).is_file():
        raise SystemExit(file+" missing")
    else:
        require(sha256(Path(file).read_bytes()).hexdigest() == digest, file+' changed')
for file in sorted(Path('.').glob('*.lean')):
    check_source(file, file.read_text())
for base in ['MultipleRecurrence', 'vendor']:
    for file in Path(base).rglob('*.lean'):
        check_source(file, file.read_text())
print('Static checks passed. One deliberate Challenge hole.', flush=True)
metadata = Path('formalization.yaml').read_text()
for field in ['authors', 'responsible_maintainers', 'license', 'arxiv', 'msc2020', 'sources']:
    require(re.search(r'(?m)^ *'+field+r':', metadata), 'Missing field '+field)
require('TO ' + 'CONFIRM' not in metadata, 'Metadata requires completion')
require(name in metadata and 'file: "Solution.lean"' in metadata, 'Unexpected main result')
if args.build or args.comparator:
    run('lake', 'build')
    run('python3', 'scripts/check_mirror.py')
    for a in anchors:
        command = ('#print ' if a['kind']=='definition' else '#check @') + a['export']
        rendered = re.sub(r'\._proof_\d+', '._proof_', lean('Challenge',command))
        require(sha256(rendered.encode()).hexdigest() == a['abi_sha256'], 'Elaboration changed for '+a['export'])
    require(lean('Challenge','#check @'+name) == lean('Solution','#check @'+name), 'Type mismatch')
    audit()
if args.comparator:
    tools = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin'
    cfg.pop('enable_nanoda',None)
    cfg['external_kernels'] = {'nanoda':[str(tools/'nanoda_bin')], 'con-ron':[str(tools/'con-ron')]}
    with tempfile.TemporaryDirectory() as temp:
        config = Path(temp)/'config.json'
        config.write_text(json.dumps(cfg))
        run('lake','comparator','--config',str(config))
