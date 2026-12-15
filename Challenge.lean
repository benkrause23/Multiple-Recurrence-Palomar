module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Multiple Recurrence and Almost Sure Convergence

Statement of Theorem 1.1 (label `main`) of the manuscript *Multiple Recurrence and
Almost Sure Convergence* (pinned source: `sources/Multilinear_Jumps_Standalone.tex`, Section 1).

Fix `m ≥ 2` and distinct nonzero integers `b₁, …, b_m`, the slopes. Let `(X, μ)` be a
probability space, `T` a measure-preserving transformation of `X`, and `f₁, …, f_m : X → ℂ`
measurable functions with `|f_i| ≤ 1`. The multilinear averages are
`Z_N(y) = (1/N) ∑_{n=1}^{N} ∏_{i=1}^{m} f_i(T^{b_i n} y)` for `N ≥ 1`.

The theorem gives constants `C` and `0 < c ≤ 1`, depending only on the slopes, such that:
* (jump inequality) `μ {y : J_λ((Z_N(y))_N) ≥ k} ≤ C λ⁻¹ k^{-c}` for all `0 < λ ≤ 2` and all
  integers `k ≥ 1`;
* (convergence) `Z_N(y)` converges as `N → ∞` for almost every `y`;
* (variation) for every real `r > 2/c` there is a constant `C_{b,r}`, depending only on the
  slopes and `r`, with `‖V^r((Z_N)_N)‖_{L²(μ)} ≤ C_{b,r}`.

These hold for every invertible measure-preserving `T`. When all slopes are positive they also
hold, with the same constants, for every measure-preserving `T`, invertible or not.

Here an invertible measure-preserving transformation is a bijection `T : X ≃ᵐ X` such that `T`
and `T⁻¹` are measurable and `T` preserves `μ` (then so does `T⁻¹`). Maps that are invertible
only after discarding a null set are not covered by the first case. In the positive-slope case
`T : X → X` is only required to be measurable and measure-preserving.

## Formalization notes

* A sequence `(z_N)_{N ≥ 1}` is a function `z : ℕ → ℂ` whose value at `0` is never used: the
  indices in `jumpCount` and `rVariation` are required to be positive, and convergence is along
  `atTop`. (The Lean value `Z_0 = 0⁻¹ · 0 = 0` is therefore irrelevant.)
* For invertible `T : X ≃ᵐ X` and `s ∈ ℤ`, `T^s` is the integer power `T.toEquiv ^ s` in the
  permutation group of `X` (so `T^{-1}` is the inverse map). For a measure-preserving map
  `T : X → X` that need not be invertible, `T^s` is the iterate `T^[s]`; it is only used for
  `s = b_i n ≥ 1`, when all slopes are positive.
* The jump count takes values in `ℕ∞` and the variation in `ℝ≥0∞`, since both can be infinite.
  The definitions accept any `λ` and `r`; they have their source meaning for `λ > 0` and
  `r ≥ 1`, and the theorem only uses `0 < λ ≤ 2` and `r > 2/c ≥ 2`.
* `C`, `c` and the function `r ↦ C_{b,r}` are chosen after the slopes and before the
  probability space, `T`, the `f_i`, `λ`, `k` and `r`, so they depend only on the slopes (and,
  for `C_{b,r}`, on `r`). In Lean `C_{b,r}` is the value `Cr r` of a function `Cr : ℝ → ℝ`;
  its values at `r ≤ 2/c` are never used. Using the same constants for the invertible case and
  the positive-slope case is equivalent to choosing them separately: take the larger `C` and
  `C_{b,r}` and the smaller `c`.
* The set `{y : J_λ((Z_N(y))_N) ≥ k}` is a countable union of measurable sets, and
  `y ↦ V^r((Z_N(y))_N)` is a countable supremum of measurable functions. So `μ` of the set
  and the integral in `eLpNorm` have their usual meaning.
* The probability space ranges over the types of one universe `u`. The theorem is
  universe-polymorphic, so it holds in every universe.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

variable {X : Type u} {m : ℕ}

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

/-- **Theorem 1.1** (label `main` of the source). Let `m ≥ 2` and let `b₁, …, b_m` be distinct
nonzero integers. There are real constants `C` and `0 < c ≤ 1`, and constants `C_{b,r}`
(here `Cr r`), all depending only on `b`, with the following property. Let `(X, μ)` be a
probability space, `f₁, …, f_m : X → ℂ` measurable with `|f_i| ≤ 1`, and `T` either an
invertible measure-preserving transformation `T : X ≃ᵐ X` (any slopes), or, when every
`b_i > 0`, any measure-preserving map `T : X → X`. With
`Z_N(y) = (1/N) ∑_{n=1}^{N} ∏ f_i(T^{b_i n} y)`:

1. `μ {y : J_λ((Z_N(y))_N) ≥ k} ≤ C λ⁻¹ k^{-c}` for all `0 < λ ≤ 2` and all integers `k ≥ 1`;
2. `Z_N(y)` converges for `μ`-almost every `y`;
3. `‖V^r((Z_N)_N)‖_{L²(μ)} ≤ C_{b,r}` for every real `r > 2/c`.

In Lean the statement is `∃ C c Cr, 0 < c ∧ c ≤ 1 ∧ A ∧ B`. Part `A` gives 1–3 for every
invertible `T : X ≃ᵐ X` (with `Z_N = multilinearAverage T b f N`). Part `B` is the source's
final sentence, "If all slopes are positive, invertibility can be omitted": under the
hypothesis `∀ i, 0 < b i` it gives 1–3, with the same constants, for every measure-preserving
`T : X → X` (with `Z_N = multilinearAverageIter T b f N`). -/
theorem multilinear_jump_inequality (hm : 2 ≤ m) (b : Fin m → ℤ) (hb : Function.Injective b)
    (hb0 : ∀ i, b i ≠ 0) :
    ∃ (C c : ℝ) (Cr : ℝ → ℝ), 0 < c ∧ c ≤ 1 ∧
      (∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : X ≃ᵐ X), MeasurePreserving T μ μ →
          ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
            (∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
              μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverage T b f N y)} ≤
                ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) ∧
            (∀ᵐ y ∂μ, ∃ L : ℂ,
              Tendsto (fun N ↦ multilinearAverage T b f N y) atTop (𝓝 L)) ∧
            (∀ r : ℝ, 2 / c < r →
              eLpNorm (fun y ↦ rVariation r (fun N ↦ multilinearAverage T b f N y)) 2 μ ≤
                ENNReal.ofReal (Cr r))) ∧
      ((∀ i, 0 < b i) →
        ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : X → X), MeasurePreserving T μ μ →
          ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
            (∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
              μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverageIter T b f N y)} ≤
                ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) ∧
            (∀ᵐ y ∂μ, ∃ L : ℂ,
              Tendsto (fun N ↦ multilinearAverageIter T b f N y) atTop (𝓝 L)) ∧
            (∀ r : ℝ, 2 / c < r →
              eLpNorm (fun y ↦ rVariation r (fun N ↦ multilinearAverageIter T b f N y)) 2 μ ≤
                ENNReal.ofReal (Cr r))) := by
  sorry

end MultilinearJumps

end
