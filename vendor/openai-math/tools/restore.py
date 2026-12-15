"""Restore, under the module system, exactly the set of modules each vendored file saw before the port.

Original world (non-module OAI files): a file sees the transitive closure of ALL imports (public, private, meta).
Module world: a file sees the closure along `public import` edges only (meta imports and private imports do not
re-export). For each vendored file, in import order, add `public import M` for a small set of modules M whose
public closures cover what is missing. Only modules that exist as source files in the project's packages are
considered (Lean core is ignored). Usage: restore.py PROJECT [--apply] REPORT
"""
import os, re, sys, json
P = sys.argv[1]; APPLY = "--apply" in sys.argv; REPORT = sys.argv[-1]
pk = os.path.join(P, ".lake/packages")
roots = [os.path.join(pk, d) for d in sorted(os.listdir(pk))]
V = os.path.join(P, "vendor/openai-math")
IMP = re.compile(r"^(public\s+)?(meta\s+)?import\s+(all\s+)?(\S+)\s*$", re.M)
info = {}
def header(s):
    out = []
    for line in s.split("\n"):
        line = re.sub(r"\s+--.*$", "", line) if not line.lstrip().startswith("--") else line
        t = line.strip()
        if t == "" or t.startswith("--") or t == "module" or IMP.match(line) or t.startswith("prelude"):
            out.append(line); continue
        if t.startswith("/-") and not t.startswith("/-!") and not t.startswith("/--"):
            out.append(line); continue
        # crude: inside a leading block comment
        if out and any(l.strip().startswith("/-") for l in out) and not any("-/" in l for l in out[[i for i,l in enumerate(out) if l.strip().startswith("/-")][-1]:]):
            out.append(line); continue
        break
    return "\n".join(out)
def load(mod):
    if mod in info: return info[mod]
    rel = mod.replace(".", "/") + ".lean"
    p = os.path.join(V, rel)
    if not os.path.exists(p):
        p = next((os.path.join(r, rel) for r in roots if os.path.exists(os.path.join(r, rel))), None)
    if p is None:
        info[mod] = None; return None
    s = open(p, encoding="utf-8").read()
    h = header(s)
    is_mod = re.search(r"^module\s*$", h, re.M) is not None
    edges = []
    for m in IMP.finditer(h):
        pub = (bool(m.group(1)) and not m.group(2)) or not is_mod
        edges.append((m.group(4), pub))
    info[mod] = {"path": p, "is_module": is_mod, "edges": edges, "vendored": p.startswith(V)}
    return info[mod]
sys.setrecursionlimit(1000000)
memo = {}
def clo(mod, pub):
    k = (mod, pub)
    if k in memo: return memo[k]
    out = set()
    d = load(mod)
    if d:
        for y, ispub in d["edges"]:
            if pub and not ispub: continue
            if load(y) is None: continue
            out.add(y); out |= clo(y, pub)
    memo[k] = frozenset(out)
    return memo[k]
# vendored modules, original import lists (the files as converted: every import is public)
vmods = sorted(os.path.relpath(os.path.join(d, f), V)[:-5].replace("/", ".")
               for d, _, fs in os.walk(os.path.join(V, "OAI")) for f in fs if f.endswith(".lean"))
# original closure of a vendored file: all edges of everything
orig = {m: clo(m, False) for m in vmods}
# topological order over vendored modules
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for y, _ in load(m)["edges"]:
        if y in orig: visit(y)
    order.append(m)
for m in vmods: visit(m)
META = ("Aesop", "ImportGraph", "Qq", "Plausible", "ProofWidgets", "LeanSearchClient", "Cli", "Batteries.Lean",
        "Batteries.Tactic", "Batteries.Linter", "Batteries.CodeAction", "Batteries.Util", "Mathlib.Lean.",
        "Mathlib.Tactic", "Mathlib.Util", "Mathlib.Linter", "Mathlib.Init", "Mathlib.Std")
newpub = {}
added = {}
for m in order:
    have = set()
    for y, _ in load(m)["edges"]:
        if load(y) is None: continue
        have.add(y)
        have |= (newpub[y] if y in newpub else clo(y, True))
    rem = set(orig[m]) - have
    rem = {x for x in rem if load(x) and load(x)["is_module"] and not x.startswith(META)}
    picks = []
    while rem:
        best = max(sorted(rem), key=lambda x: len((clo(x, True) | {x}) & rem))
        picks.append(best)
        have |= clo(best, True) | {best}
        rem -= clo(best, True) | {best}
    newpub[m] = frozenset(have)
    assert all(x.startswith(META) or not load(x)["is_module"] for x in orig[m] - newpub[m])
    if picks: added[m] = sorted(picks)
json.dump(added, open(REPORT, "w"), indent=1)
print("files needing imports:", len(added), "total added lines:", sum(len(v) for v in added.values()),
      "max per file:", max((len(v) for v in added.values()), default=0))
nonmod = sorted({x for m in vmods for x in orig[m] if load(x) and not load(x)["is_module"]})
print("non-module modules in original closures (cannot be imported from modules):", len(nonmod), nonmod[:8])
if APPLY:
    NOTE = "-- Module-system port: the public imports below restore the modules this file saw before the port."
    for m, picks in added.items():
        p = load(m)["path"]
        s = open(p, encoding="utf-8").read()
        i = s.index("\n@[expose] public section")
        block = "\n" + NOTE + "\n" + "\n".join(f"public import {x}" for x in picks)
        s = s[:i] + block + s[i:]
        open(p, "w", encoding="utf-8").write(s)
    print("applied")
