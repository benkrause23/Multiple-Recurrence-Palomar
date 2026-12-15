module

public import MultipleRecurrence.Jumps.Assembly
public import MultipleRecurrence.Paper.FromMove.Count
public import MultipleRecurrence.Paper.FromMove.Measure
public import MultipleRecurrence.Paper.MoveFromOneIncrease

/-!
# The chain from Lemma 4.1 to Theorem 1.1

Assembles the proved links:

* `multilinear_jump_inequality_of_real` (Theorem 1.1 from the real-input jump bound);
* `real_jump_bound_of_count` with `card_retained_ge` and `pointwise_count` (the real-input jump
  bound from Proposition 2.2, source lines 158–186);
* `move_of_oneincrease` (Proposition 2.2 from Lemma 4.1, source lines 390–398).

The result, `multilinear_jump_inequality_of_oneincrease`, has exactly the conclusion of the frozen
`MultilinearJumps.multilinear_jump_inequality` (`Challenge.lean`) and one hypothesis beyond the
standing assumptions: Lemma 4.1 (`oneincrease`) for every `C₀ ≥ 8 b_*`. It is conditional on that
lemma, which is graph node `oneincrease`, not yet proved.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

variable {m : ℕ}

/-- The real-input jump inequality from Proposition 2.2 (graph node `main#real-jump-bound`). -/
theorem real_jump_bound_of_move (hm : 2 ≤ m) (b : Fin m → ℤ) (hb : Function.Injective b)
    (hb0 : ∀ i, b i ≠ 0)
    (hmove : ∀ C₀ : ℝ, 8 * (Paper.bStar b : ℝ) ≤ C₀ →
      ∃ C : ℝ, ∀ P : Finset ℤ, Paper.IsDyadicRoot P →
        ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ P, |v i y| ≤ 1) →
        ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b C₀ P) → Paper.SiteCondition P L →
        Paper.HostsOrdered L →
        ∀ η : ℝ, 0 < η → η < 1 / 2 →
        ∃ fates : List Paper.Fate, fates.length = L.length ∧
          (∀ p ∈ L.zip fates, p.2.IsAllowed b C₀ P p.1) ∧
          Paper.totalCost b v L fates ≤ η * P.card ∧
          Paper.HostsOrdered (Paper.applyFates b L fates) ∧
          (∑ I ∈ Paper.occupiedHosts (Paper.applyFates b L fates), (I.card : ℝ)) ≤
            (2 + η⁻¹) ^ C * P.card) :
    ∃ C c : ℝ, 0 < c ∧ c ≤ 1 ∧
      (∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : X ≃ᵐ X), MeasurePreserving T μ μ →
          ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
          (∀ i y, (f i y).im = 0) →
          ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
            μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverage T b f N y)} ≤
              ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) ∧
      ((∀ i, 0 < b i) →
        ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : X → X), MeasurePreserving T μ μ →
          ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
          (∀ i y, (f i y).im = 0) →
          ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
            μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverageIter T b f N y)} ≤
              ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) :=
  real_jump_bound_of_count hm b hb hb0 hmove
    (fun hR hu huv hv ↦ card_retained_ge (by omega) b hb0 hR hu huv hv)
    (fun C hC _ _ _ hR hk _ _ hlam hlam2 hη hη2 v hv S hS p hp hchain hjump ↦
      pointwise_count (by omega) b hb0 C hC hR hk hlam hlam2 hη hη2 v hv S hS p hp hchain hjump)

/-- **Theorem 1.1 from Lemma 4.1.** The conclusion is exactly the statement of
`MultilinearJumps.multilinear_jump_inequality` in `Challenge.lean`. -/
theorem multilinear_jump_inequality_of_oneincrease (hm : 2 ≤ m) (b : Fin m → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (hone : ∀ C₀ : ℝ, 8 * (Paper.bStar b : ℝ) ≤ C₀ →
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
            Real.exp (-p') ≤ density (Paper.applyFates b L fates) I) :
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
  obtain ⟨C, c, hc, hc1, hinv, hiter⟩ := real_jump_bound_of_move hm b hb hb0
    (fun C₀ hC₀ ↦ move_of_oneincrease hm b hb hb0 C₀ hC₀ (hone C₀ hC₀))
  exact multilinear_jump_inequality_of_real b hc hc1 hinv hiter

end MultilinearJumps

end
