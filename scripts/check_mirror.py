#!/usr/bin/python3 -I
"""Check that MultipleRecurrence/Defs.lean mirrors the frozen definitions of Challenge.lean.

Usage (after `lake build Challenge MultipleRecurrence.Defs`):
    python3 scripts/check_mirror.py

Two checks, both required:
1. text: the declarations between `-- BEGIN FROZEN MIRROR` and `-- END FROZEN MIRROR` in
   Defs.lean equal, byte for byte, the four definitions of Challenge.lean (from the first
   definition's docstring up to the theorem's docstring), and the context lines that precede
   them (`open`, `namespace`, `universe`, `variable`) are the same;
2. elaboration: each definition's `#print` under `pp.all` is identical in both modules.
Exit status 0 on success.
"""

import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NAMES = ["MultilinearJumps.multilinearAverage", "MultilinearJumps.multilinearAverageIter",
         "MultilinearJumps.jumpCount", "MultilinearJumps.rVariation"]
CONTEXT = re.compile(r"^(open .*|namespace .*|universe .*|variable .*|@\[expose\] public section)$")


def read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as fh:
        return fh.read()


def challenge_block(src):
    start = src.index("/-- The multilinear average")
    end = src.index("/-- **Theorem 1.1**")
    return src[:start], src[start:end].rstrip() + "\n"


def mirror_block(src):
    a = src.index("-- BEGIN FROZEN MIRROR\n")
    b = src.index("-- END FROZEN MIRROR")
    return src[:a], src[a + len("-- BEGIN FROZEN MIRROR\n"):b]


def context(prefix):
    return [ln for ln in prefix.splitlines() if CONTEXT.match(ln)]


def printed(module, name):
    text = f"import {module}\nset_option pp.all true\n#print {name}\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as fh:
        fh.write(text)
        probe = fh.name
    try:
        out = subprocess.run(["lake", "env", "lean", probe], cwd=ROOT, capture_output=True,
                             text=True, check=False)
    finally:
        os.unlink(probe)
    if out.returncode != 0:
        raise RuntimeError(f"#print {name} in {module} failed:\n{out.stdout}{out.stderr}")
    return " ".join(out.stdout.split())


def main():
    failures = []
    cpre, cblock = challenge_block(read("Challenge.lean"))
    mpre, mblock = mirror_block(read("MultipleRecurrence/Defs.lean"))
    if cblock != mblock:
        failures.append("text: the mirrored declarations differ from Challenge.lean")
    if context(cpre) != context(mpre):
        failures.append(f"text: context lines differ: {context(cpre)} vs {context(mpre)}")
    for name in NAMES:
        a = printed("Challenge", name)
        b = printed("MultipleRecurrence.Defs", name)
        if a != b:
            failures.append(f"elaboration: {name} prints differently")
    if failures:
        print("check_mirror: FAIL")
        for f in failures:
            print("- " + f)
        return 1
    print(f"check_mirror: PASS ({len(NAMES)} definitions, text and pp.all)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
