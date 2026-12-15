module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The four frozen definitions, for the development

Byte-identical copies of the four definitions of `Challenge.lean` (manifest anchors
`def_multilinearAverage_v1`, `def_multilinearAverageIter_v1`, `def_jumpCount_v1`,
`def_rVariation_v1`; ruling R1). The development imports this file and never imports
`Challenge.lean`, whose theorem is a draft (`DRAFT_SORRY`). `scripts/check_mirror.py` checks
that the declaration text between the markers below equals the Challenge's, and that each
definition elaborates to the same `pp.all` form as its Challenge original. Do not edit this
file except through a new manifest version.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

variable {X : Type u} {m : ℕ}

-- BEGIN FROZEN MIRROR
/-- The multilinear average `Z_N(y) = (1/N) ∑_{n=1}^{N} ∏_{i=1}^{m} f_i(T^{b_i n} y)` for an
invertible transformation `T` and integer slopes `b_i` (Section 1 of the source). Here
`T^{b_i n}` is the integer power `T.toEquiv ^ (b_i n)`, so negative slopes use the inverse
of `T`. Only `N ≥ 1` is used. -/
noncomputable def multilinearAverage [MeasurableSpace X] (T : X ≃ᵐ X) (b : Fin m → ℤ)
    (f : Fin m → X → ℂ) (N : ℕ) (y : X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i, f i ((T.toEquiv ^ (b i * n)) y)

/-- The multilinear average `Z_N(y) = (1/N) ∑_{n=1}^{N} ∏_{i=1}^{m} f_i(T^{b_i n} y)` for a map
`T : X → X` that need not be invertible, where `T^{b_i n}` is the `(b_i n)`-fold iterate of
`T`. It is used only when all slopes `b_i` are positive, so that `b_i n ≥ 1` and the
conversion `(b_i n).toNat` is exact. Only `N ≥ 1` is used. -/
noncomputable def multilinearAverageIter (T : X → X) (b : Fin m → ℤ) (f : Fin m → X → ℂ)
    (N : ℕ) (y : X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i, f i (T^[(b i * n).toNat] y)

/-- The jump count `J_λ(z)` of a sequence `z = (z_N)_{N ≥ 1}` at height `λ` (Section 1 of the
source): the supremum, in `ℕ∞`, of the integers `k ≥ 0` for which there are positive integers
`u₀ < v₀ ≤ u₁ < v₁ ≤ ⋯ ≤ u_{k-1} < v_{k-1}` with `|z_{v_j} - z_{u_j}| > λ` for every `j < k`.
Consecutive pairs may share an endpoint. Pairs are indexed from `0` here, and the values of
`u j`, `v j` for `j ≥ k` play no role; `k = 0` is always admissible, and the supremum may be
`⊤`. The source takes `λ > 0`; the theorem uses `0 < λ ≤ 2`. -/
noncomputable def jumpCount (lam : ℝ) (z : ℕ → ℂ) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : ∃ u v : ℕ → ℕ,
      (∀ j < k, 0 < u j ∧ u j < v j ∧ lam < ‖z (v j) - z (u j)‖) ∧
      ∀ j, j + 1 < k → v j ≤ u (j + 1)), (k : ℕ∞)

/-- The `r`-variation `V^r(z) = sup (∑_{j=1}^{l} |z_{N_j} - z_{N_{j-1}}|^r)^{1/r}` of a sequence
`z = (z_N)_{N ≥ 1}` (Section 1 of the source), the supremum running over all finite strictly
increasing sequences `N₀ < N₁ < ⋯ < N_l` of positive integers. Valued in `[0, ∞]`. The case
`l = 0` contributes the empty sum `0`, which does not change the supremum. The source uses
`r ≥ 1` and the theorem below uses `r > 2`; for `r ≤ 0` the value is a meaningless default
that is never used. -/
noncomputable def rVariation (r : ℝ) (z : ℕ → ℂ) : ℝ≥0∞ :=
  ⨆ (l : ℕ) (N : Fin (l + 1) → ℕ) (_ : StrictMono N) (_ : ∀ j, 0 < N j),
    (∑ j : Fin l, ‖z (N j.succ) - z (N j.castSucc)‖ₑ ^ r) ^ (1 / r)
-- END FROZEN MIRROR

end MultilinearJumps

end
