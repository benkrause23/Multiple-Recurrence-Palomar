"""Mechanical module-system pass over the ported OAI closure.

Reads every .lean file under SRC/OAI, writes the converted copy under DST/OAI:
  * `module` as the first command;
  * every `import X` -> `public import X`;
  * `@[expose] public section` right after the import block (left open at EOF).
Nothing else changes.
"""
import os, re, sys
src, dst = sys.argv[1], sys.argv[2]
IMP = re.compile(r"^import\s+(\S+)\s*$")
n = 0
HEADER = ["-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.",
          "-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module",
          "-- system); the changes are listed in vendor/openai-math/NOTICE.md."]
for d, _, fs in os.walk(os.path.join(src, "OAI")):
    for f in fs:
        if not f.endswith(".lean"):
            continue
        p = os.path.join(d, f)
        lines = open(p, encoding="utf-8").read().split("\n")
        i = 0
        imports = []
        while i < len(lines) and (lines[i].strip() == "" or IMP.match(lines[i])):
            m = IMP.match(lines[i])
            if m:
                imports.append(m.group(1))
            i += 1
        assert imports, p
        rest = lines[i:]
        assert not any(IMP.match(l) for l in rest), p
        out = HEADER + ["module", ""] + [f"public import {m}" for m in imports] + ["", "@[expose] public section", ""] + rest
        q = os.path.join(dst, os.path.relpath(p, src))
        os.makedirs(os.path.dirname(q), exist_ok=True)
        open(q, "w", encoding="utf-8").write("\n".join(out))
        n += 1
print("converted", n)
