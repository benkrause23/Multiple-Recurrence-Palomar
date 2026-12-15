module

public import MultipleRecurrence.Paper.TopConditional
public import MultipleRecurrence.Nilseq.NSepMain

/-!
# Solution: Theorem 1.1, proved

The statement of `Challenge.lean`, word for word, with its proof. The definitions it uses
(`jumpCount`, `rVariation`, `multilinearAverage`, `multilinearAverageIter`) are the development's
copies in `MultipleRecurrence/Defs.lean`, byte-identical to the challenge's (checked by
`scripts/check_mirror.py`).

The proof composes:
* `multilinear_jump_inequality_of_oneIncreaseStatement`
  (`MultipleRecurrence/Paper/OneIncreaseStatement.lean`): Theorem 1.1 from Lemma 4.1 (the move
  lemma, the jump estimates and the real-to-complex reduction);
* `oneIncrease_of_separation` (`MultipleRecurrence/Paper/TopConditional.lean`): Lemma 4.1 from
  Property N4, via Proposition `adj` (from the base case (d1)), Proposition `transfer`, Lemma
  `twomarks` and Lemma `avoid`;
* `Nilseq.n_sep` (`MultipleRecurrence/Nilseq/NSepMain.lean`): Property N4 (the separation statement
  of the supplement's Theorem B), using the vendored library of [AP] (`vendor/openai-math`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

variable {X : Type u} {m : ℕ}

/- The development imports Mathlib's C⋆-algebra instance on `ℂ`, through which instance search
would reach the norm on `ℂ` by a different (definitionally equal) path than in `Challenge.lean`,
which imports less. Erasing it in this file makes the statement below elaborate to exactly the
challenge's term. -/
attribute [-instance] instCommCStarAlgebraComplex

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
                ENNReal.ofReal (Cr r))) :=
  multilinear_jump_inequality_of_oneIncreaseStatement hm b hb hb0
    (oneIncrease_of_separation b (Nilseq.n_sep (m - 1) m (slopeLists b)))

end MultilinearJumps

end
