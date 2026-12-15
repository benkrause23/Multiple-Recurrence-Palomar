module

public import MultipleRecurrence.Jumps.Convergence
public import MultipleRecurrence.Jumps.Measurability
public import MultipleRecurrence.Jumps.Variation
public import MultipleRecurrence.Jumps.ComplexToReal

/-! # Theorem 1.1 from the jump bound for real inputs

The root layer of the proof (graph nodes `main#complex-to-real`, `main#ae-convergence`,
`main#variation-inequality`, `main#jump-moment`, `main#variation-integration`): if the jump
inequality holds for real-valued inputs, with constants `C` and `0 < c ≤ 1`, in the invertible
case and, for positive slopes, in the non-invertible case, then the whole conclusion of
Theorem 1.1 holds, in exactly the form of `Challenge.lean`.

The two hypotheses correspond to `main#real-jump-bound` and `main#positive-slope`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

variable {m : ℕ}

namespace Assembly

/-- One-bounded factors give one-bounded averages, for `N ≥ 1`. -/
private lemma norm_avg_le_one {X : Type u} (f : Fin m → X → ℂ) (hf1 : ∀ i y, ‖f i y‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) (P : ℕ → Fin m → X) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i, f i (P n i)‖ ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ n ∈ Finset.Icc 1 N, ∏ i, f i (P n i)‖ ≤ N := by
    calc ‖∑ n ∈ Finset.Icc 1 N, ∏ i, f i (P n i)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖∏ i, f i (P n i)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hf1 i _
      _ = N := by simp
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, ∏ i, f i (P n i)‖ ≤ (N : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN'.le)
    _ = 1 := inv_mul_cancel₀ hN'.ne'

/-- The three conclusions for one family of averages `z y N`, from its jump bound. -/
private lemma conclusions {X : Type u} [MeasurableSpace X] (μ : Measure X) (z : X → ℕ → ℂ)
    {C c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hz : ∀ y N, 1 ≤ N → ‖z y N‖ ≤ 1)
    (hmeas : ∀ N, Measurable fun y ↦ z y N)
    (hjump : ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
      μ {y | (k : ℕ∞) ≤ jumpCount lam (z y)} ≤ ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) :
    (∀ᵐ y ∂μ, ∃ L : ℂ, Tendsto (z y) atTop (𝓝 L)) ∧
      (∀ r : ℝ, 2 / c < r →
        eLpNorm (fun y ↦ rVariation r (z y)) 2 μ ≤ ENNReal.ofReal (variationConst C c r)) := by
  refine ⟨ae_exists_tendsto_of_jump_bound μ z (C := C) hc fun q k hq hq2 hk => ?_, fun r hr => ?_⟩
  · exact hjump q k (by exact_mod_cast hq) (by exact_mod_cast hq2) hk
  · exact eLpNorm_rVariation_le_of_jump_bound μ hz hmeas hc hc1 hr hjump

end Assembly

open Assembly in
/-- **Theorem 1.1 from the real-input jump bound.** The conclusion is exactly the statement of
`MultilinearJumps.multilinear_jump_inequality` in `Challenge.lean` (after its slope
hypotheses, which this step does not use). -/
theorem multilinear_jump_inequality_of_real (b : Fin m → ℤ) {C c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1)
    (hinv : ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
        ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
          (∀ i y, (f i y).im = 0) →
          ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
            μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverage T b f N y)} ≤
              ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c)))
    (hiter : (∀ i, 0 < b i) →
        ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : X → X), MeasurePreserving T μ μ →
        ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
          (∀ i y, (f i y).im = 0) →
          ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
            μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverageIter T b f N y)} ≤
              ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) :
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
  refine ⟨8 ^ m * C, c, fun r ↦ variationConst (8 ^ m * C) c r, hc, hc1, ?_, ?_⟩
  · intro X _ μ _ T hT f hf hf1
    have hjump := jump_bound_of_real μ T b hc hc1 (hinv X μ T hT) f hf hf1
    exact ⟨hjump, conclusions μ (fun y N ↦ multilinearAverage T b f N y) hc hc1
      (fun y N hN ↦ norm_avg_le_one f hf1 N hN _)
      (fun N ↦ measurable_multilinearAverage T b hf N) hjump⟩
  · intro hpos X _ μ _ T hT f hf hf1
    have hjump := jump_bound_of_real_iter μ T b hc hc1 (hiter hpos X μ T hT) f hf hf1
    exact ⟨hjump, conclusions μ (fun y N ↦ multilinearAverageIter T b f N y) hc hc1
      (fun y N hN ↦ norm_avg_le_one f hf1 N hN _)
      (fun N ↦ measurable_multilinearAverageIter hT.measurable b hf N) hjump⟩

end MultilinearJumps

end
