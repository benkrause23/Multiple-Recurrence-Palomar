module

public import MultipleRecurrence.Paper.Chain

/-!
# The statement of Lemma 4.1 (`oneincrease`)

Paper `sources/Multilinear_Jumps_Standalone.tex`, lines 383–389. The statement is the inline
hypothesis `hone` of `multilinear_jump_inequality_of_oneincrease` (`Paper/Chain.lean`), preceded
by the standing assumptions on the slopes (`2 ≤ m`, injective, nonzero), which the paper's proof
uses. Theorem 1.1
follows from it: `multilinear_jump_inequality_of_oneIncreaseStatement`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace MultilinearJumps

universe u

variable {m : ℕ}

/-- Lemma 4.1 (`oneincrease`, paper lines 383–389). -/
def OneIncreaseStatement (b : Fin m → ℤ) : Prop :=
  2 ≤ m → Function.Injective b → (∀ i, b i ≠ 0) →
  ∀ C₀ : ℝ, 8 * (Paper.bStar b : ℝ) ≤ C₀ →
      ∃ C₁ : ℝ, ∀ P : Finset ℤ, Paper.IsDyadicRoot P →
        ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ P, |v i y| ≤ 1) →
        ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b C₀ P) → Paper.SiteCondition P L →
        Paper.HostsOrdered L →
        ∀ p p' ε : ℝ, (∀ I ∈ Paper.occupiedHosts L, Real.exp (-p) ≤ density L I) →
        0 < ε → ε < 1 / 2 → 2 * p' ≤ p → 4 ≤ 2 * p' →
        Real.exp (-p') * (2 + p + ε⁻¹) ^ C₁ ≤ ε →
        ∃ fates : List Paper.Fate, fates.length = L.length ∧
          (∀ q ∈ L.zip fates, q.2.IsAllowed b C₀ P q.1) ∧
          Paper.totalCost b v L fates ≤ ε * P.card ∧
          Paper.HostsOrdered (Paper.applyFates b L fates) ∧
          ∀ I ∈ Paper.occupiedHosts (Paper.applyFates b L fates),
            Real.exp (-p') ≤ density (Paper.applyFates b L fates) I

/-- **Theorem 1.1 from Lemma 4.1**, with the conclusion exactly as in `Challenge.lean`. -/
theorem multilinear_jump_inequality_of_oneIncreaseStatement (hm : 2 ≤ m) (b : Fin m → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) (h : OneIncreaseStatement b) :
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
  multilinear_jump_inequality_of_oneincrease hm b hb hb0 (h hm hb hb0)

end MultilinearJumps

end
