"""Check sources and, after building, the transitive axiom report."""
import argparse
import re
import subprocess
import sys
from pathlib import Path

from check_lean_modules import code_mask

ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(
    r'\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|native_decide|'
    r'trustCompiler|run_tac|run_cmd|run_elab|elab|macro|opaque|skipKernelTC|'
    r'kernel\.trust|Lean\.ofReduce\w*)\b|^\s*#eval\b', re.M)
CHALLENGE_IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?Challenge\b', re.M)


def check_source(path, text):
    code = code_mask(text)
    hits = FORBIDDEN.findall(code)
    expected = ['sorry'] if path == Path('Challenge.lean') else []
    if hits != expected or CHALLENGE_IMPORT.search(code):
        raise ValueError(f'{path} violates proof policy: {hits} or imports Challenge')


def check_report(report, names):
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    if not names or [name for name, _ in entries] != names:
        raise ValueError('Missing or unexpected axiom report entries')
    for name, raw in entries:
        extra = {x.strip() for x in raw.split(',')} - ALLOWED
        if extra:
            raise ValueError(f'{name} uses unexpected axioms {extra}')


def audit():
    names = re.findall(r'^#print axioms (\S+)', Path('Verification.lean').read_text(), re.M)
    if len(names) != 4 or names[0] != 'MultilinearJumps.multilinear_jump_inequality':
        raise ValueError('Check the four expected audit targets')
    result = subprocess.check_output(['lake', 'env', 'lean', 'Verification.lean'], text=True)
    print(result)
    check_report(result, names)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-only', action='store_true')
    args = parser.parse_args()
    subprocess.run([sys.executable, '-B', 'scripts/verify.py'], check=True)
    if not args.source_only:
        audit()
