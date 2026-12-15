# Author rulings

Rulings by the repository author on the formal statement. Frozen declarations are immutable:
changing one needs a new ruling and a new manifest version, never an in-place edit.

<a id="R1"></a>

## R1 — Theorem 1.1 statement approved (2026-12-14)

The author approved `Challenge.lean` as the frozen statement of Theorem 1.1 (label `main`,
`sources/Multilinear_Jumps_Standalone.tex`, lines 80–106), together with the four definitions it
uses. Recorded in [`frozen-manifest.json`](frozen-manifest.json) as version 1 of each anchor.

Frozen declarations (module `Challenge`):

- `MultilinearJumps.multilinearAverage` — `Z_N` for invertible `T` (integer powers).
- `MultilinearJumps.multilinearAverageIter` — `Z_N` for a possibly non-invertible `T` (iterates).
- `MultilinearJumps.jumpCount` — the jump count `J_λ`, valued in `ℕ∞`.
- `MultilinearJumps.rVariation` — the `r`-variation `V^r`, valued in `ℝ≥0∞`.
- `MultilinearJumps.multilinear_jump_inequality` — Theorem 1.1, state `DRAFT_SORRY`.

Readings approved with the statement:

1. **Joint statement.** All four parts of Theorem 1.1 (jump inequality, a.e. convergence, `L²`
   variation bound, positive-slope non-invertible case) form one declaration (`NOT_SPLIT`), with
   one set of constants `C`, `c`, `r ↦ C_{b,r}` for both the invertible and the positive-slope
   case.
2. **Constants.** `C`, `c` and `Cr : ℝ → ℝ` are chosen after the slopes and before the
   probability space, `T`, the `f_i`, `λ`, `k` and `r`.
3. **Invertibility.** An invertible measure-preserving transformation is `T : X ≃ᵐ X` (a
   bimeasurable bijection) with `MeasurePreserving T μ μ`; `T^s` is `T.toEquiv ^ s`. In the
   positive-slope case `T : X → X` is any measure-preserving map and `T^s` is the iterate.
4. **Ranges.** `0 < λ ≤ 2`, integers `k ≥ 1`, real `r > 2/c`.
5. **Conventions.** Sequences are `ℕ → ℂ` read only at positive indices; the probability space
   ranges over one universe (the theorem is universe-polymorphic).

Toolchain at approval: Lean `v4.35.0`, Mathlib `v4.35.0`
(`56a005855ea17e0b0958f73ec801ae140b0a1679`).
