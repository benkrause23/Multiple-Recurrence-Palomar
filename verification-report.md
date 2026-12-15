# Verification boundary and reproducible checks

## Local Lean checks

The source checks cover the module layout, the isolated Challenge placeholder,
the mirrored definitions, theorem text, manuscript hashes and Comparator target.
The Challenge and definition modules have compiled locally. The full Solution
build, four-declaration axiom audit and independent Comparator replay still need
a successful run on this revision.

From the repository root, run

```sh
lake exe cache get
lake build
python3 -B scripts/test_proof_policy.py
python3 -B scripts/check_proof_policy.py
```

The default build includes the library, Challenge and Solution. The warning about
the deliberate proof hole in Challenge is expected. For a source-only check
before building, run `python3 -B scripts/check_proof_policy.py --source-only`.

[Verification.lean](Verification.lean) prints the transitive axioms of the main
result and its three immediate proof dependencies. The checker permits only
`propext`, `Classical.choice` and `Quot.sound`. The [historical replay log](docs/ap-port/kernel-replay-vendored.log)
covers the 2,101 vendored modules alone.

## Comparator and independent kernel replay

On Linux with Bubblewrap and working user namespaces, run

```sh
python3 -B scripts/verify.py --comparator
```

This builds the project, compares the elaborated definitions and statement,
checks the frozen hashes and audits the axioms. It then runs Lean 4.35.0’s
`lake comparator` with NanoDa and con-ron in a temporary configuration.
Use `--build` in place of `--comparator` to omit the independent replay.

## Registry verification

[Palomar](https://palomar-registry.org/how-to-submit) reviews a public commit
identified by its full SHA. Local checks provide evidence for the revision
tested. The registry performs its own verification and review.
