module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.BigOperators.Field
public import MultipleRecurrence.Analysis.ConcentrationDrop
public import MultipleRecurrence.Analysis.LocalizePotential
public import MultipleRecurrence.Analysis.SecondAlternative
public import MultipleRecurrence.Analysis.BohrRegular
public import MultipleRecurrence.Analysis.LocalAlmostPeriodicity

/-! # The second alternative: the difference set, kept pairs and the potential drop
Appendix A, second alternative: `|K'| ≤ 2|S|`, the mean square of `P_C F` from kept pairs
and almost periodicity, and the final potential bound. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

open scoped Pointwise BigOperators

/-- Target 4: the difference set `K'` has at most `2|S|` elements. -/
theorem difference_set_card_le (C : ℝ) (hC : 0 < C) (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (hΩ : Ω.Nonempty) (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr C N Ω ω)
    (S' : Finset (ZMod N)) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hS'sub : S' ⊆ bohrSet N Ω (1 / (C * Ω.card) * ζ * ω)) (s₀ : ZMod N)
    (K' : Finset (ZMod N))
    (hK' : ∀ d ∈ K', ∃ a ∈ bohrSet N Ω ω, ∃ s ∈ S', d = a - (s₀ + s)) :
    (K'.card : ℝ) ≤ 2 * (bohrSet N Ω ω).card := by
  have hb := (regular_translation_bound C hC N Ω hΩ ω hω0 hω1 hreg).1
  have hD : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hτ : 0 < 1 / (C * (Ω.card : ℝ)) := by positivity
  have hsub : K'.image (· + s₀) ⊆ bohrSet N Ω ((1 + 1 / (C * Ω.card)) * ω) := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, ha, s, hs, rfl⟩ := hK' d hd
    have hs' : s ∈ bohrSet N Ω (1 / (C * Ω.card) * ω) :=
      BohrRegular.bohrSet_mono Ω (by nlinarith [mul_pos hτ hω0]) (hS'sub hs)
    have := bohrSet_add_subset N Ω a ha (-s) (BohrRegular.neg_mem_bohrSet Ω hs')
    have e : ω + 1 / (C * Ω.card) * ω = (1 + 1 / (C * Ω.card)) * ω := by ring
    rw [e] at this
    convert this using 1
    ring
  have hc : (K'.card : ℝ) ≤ ((bohrSet N Ω ((1 + 1 / (C * Ω.card)) * ω)).card : ℝ) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (add_left_injective s₀)] at this
    exact_mod_cast this
  linarith

/-- Target 3: kept pairs, almost periodicity, and the mean square of `P_C F`. -/
theorem kept_pairs_mean_square {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A₁ A₂ K C : Finset G) (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hC : C.Nonempty)
    (F : G → ℝ) (hF0 : ∀ x, 0 ≤ F x) {m ρ b α : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (hK : ∀ z ∈ K, ρ ≤ m⁻¹ * ∑ x, F (x + z) * F x)
    (hbad : 1 - b ≤
      (((A₁ ×ˢ A₂).filter fun a ↦ a.1 - a.2 ∈ K).card : ℝ) / (A₁.card * A₂.card))
    (hap : ∀ t ∈ C - C,
      |(((A₁ ×ˢ A₂).filter fun a ↦ a.1 - a.2 + t ∈ K).card : ℝ) / (A₁.card * A₂.card) -
        (((A₁ ×ˢ A₂).filter fun a ↦ a.1 - a.2 ∈ K).card : ℝ) / (A₁.card * A₂.card)| ≤ α) :
    ρ * (1 - b - α) ≤ m⁻¹ * ∑ x, ((C.card : ℝ)⁻¹ * ∑ t ∈ C, F (x + t)) ^ 2 := by
  set R : G → ℝ := fun z ↦ ∑ x, F (x + z) * F x with hR
  set P : G → ℝ := fun x ↦ (C.card : ℝ)⁻¹ * ∑ t ∈ C, F (x + t) with hP
  have hR0 : ∀ z, 0 ≤ R z := fun z ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hF0 _) (hF0 _)
  have hRK : ∀ z ∈ K, m * ρ ≤ R z := by
    intro z hz
    have := hK z hz
    rw [← div_eq_inv_mul, le_div_iff₀ hm] at this
    linarith
  have hcpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hn : (0 : ℝ) < (A₁ ×ˢ A₂).card := by
    rw [Finset.card_product]; exact_mod_cast Nat.mul_pos hA₁.card_pos hA₂.card_pos
  have hn' : ((A₁ ×ˢ A₂).card : ℝ) = A₁.card * A₂.card := by
    rw [Finset.card_product]; push_cast; ring
  -- lower bound for the sum over pairs
  have h1 : ∀ t ∈ C - C, ((A₁ ×ˢ A₂).card : ℝ) * (m * ρ * (1 - b - α)) ≤
      ∑ p ∈ A₁ ×ˢ A₂, R (p.1 - p.2 + t) := by
    intro t ht
    have h2 : ∑ p ∈ A₁ ×ˢ A₂, (if p.1 - p.2 + t ∈ K then m * ρ else 0) ≤
        ∑ p ∈ A₁ ×ˢ A₂, R (p.1 - p.2 + t) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      split_ifs with h
      · exact hRK _ h
      · exact hR0 _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 := (abs_le.mp (hap t ht)).1
    have h4 : 1 - b - α ≤ (((A₁ ×ˢ A₂).filter fun a ↦ a.1 - a.2 + t ∈ K).card : ℝ) /
        (A₁.card * A₂.card) := by linarith
    rw [← hn', le_div_iff₀ hn] at h4
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hm.le hρ)
    nlinarith
  -- the correlation of `P`
  have h5 : ∀ z, ∑ x, P (x + z) * P x =
      (C.card : ℝ)⁻¹ ^ 2 * ∑ t₁ ∈ C, ∑ t₂ ∈ C, R (z + t₁ - t₂) := by
    intro z
    have e : ∀ x, P (x + z) * P x = (C.card : ℝ)⁻¹ ^ 2 *
        ∑ t₁ ∈ C, ∑ t₂ ∈ C, F (x + z + t₁) * F (x + t₂) := by
      intro x
      simp only [hP]
      rw [mul_mul_mul_comm, ← sq, Finset.sum_mul_sum]
    have key : ∀ t₁ t₂ : G, ∑ x, F (x + z + t₁) * F (x + t₂) = R (z + t₁ - t₂) := by
      intro t₁ t₂
      change _ = ∑ x, F (x + (z + t₁ - t₂)) * F x
      refine Fintype.sum_equiv (Equiv.addRight t₂) _ _ fun x ↦ ?_
      simp only [Equiv.coe_addRight]
      congr 2
      abel
    rw [Finset.sum_congr rfl (fun x _ ↦ e x), ← Finset.mul_sum]
    congr 1
    calc ∑ x, ∑ t₁ ∈ C, ∑ t₂ ∈ C, F (x + z + t₁) * F (x + t₂)
        = ∑ t₁ ∈ C, ∑ x, ∑ t₂ ∈ C, F (x + z + t₁) * F (x + t₂) := Finset.sum_comm
      _ = ∑ t₁ ∈ C, ∑ t₂ ∈ C, ∑ x, F (x + z + t₁) * F (x + t₂) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ key t₁ t₂
  have h6 : ∀ z, ∑ x, P (x + z) * P x ≤ ∑ x, P x ^ 2 := by
    intro z
    have := autocorrelation_le_autocorrelation_zero P z
    simpa [sq] using this
  have h7 : ((A₁ ×ˢ A₂).card : ℝ) * (m * ρ * (1 - b - α)) ≤
      ((A₁ ×ˢ A₂).card : ℝ) * ∑ x, P x ^ 2 := by
    have h8 : ∑ p ∈ A₁ ×ˢ A₂, ∑ x, P x ^ 2 ≥
        ∑ p ∈ A₁ ×ˢ A₂, (C.card : ℝ)⁻¹ ^ 2 * ∑ t₁ ∈ C, ∑ t₂ ∈ C, R (p.1 - p.2 + t₁ - t₂) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [← h5]; exact h6 _
    have hcomm : ∀ f : G × G → G → G → ℝ, ∑ p ∈ A₁ ×ˢ A₂, ∑ t₁ ∈ C, ∑ t₂ ∈ C, f p t₁ t₂ =
        ∑ t₁ ∈ C, ∑ t₂ ∈ C, ∑ p ∈ A₁ ×ˢ A₂, f p t₁ t₂ := by
      intro f
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hcomm (fun p t₁ t₂ ↦ R (p.1 - p.2 + t₁ - t₂))] at h8
    have h9 : ∑ t₁ ∈ C, ∑ t₂ ∈ C, ∑ p ∈ A₁ ×ˢ A₂, R (p.1 - p.2 + t₁ - t₂) ≥
        ∑ t₁ ∈ C, ∑ t₂ ∈ C, ((A₁ ×ˢ A₂).card : ℝ) * (m * ρ * (1 - b - α)) := by
      refine Finset.sum_le_sum fun t₁ ht₁ ↦ Finset.sum_le_sum fun t₂ ht₂ ↦ ?_
      have := h1 (t₁ - t₂) (Finset.sub_mem_sub ht₁ ht₂)
      simpa [add_sub_assoc] using this
    simp only [Finset.sum_const, nsmul_eq_mul] at h9
    have h10 : ((C.card : ℝ)⁻¹) ^ 2 * ((C.card : ℝ) * ((C.card : ℝ) *
        (((A₁ ×ˢ A₂).card : ℝ) * (m * ρ * (1 - b - α))))) =
        ((A₁ ×ˢ A₂).card : ℝ) * (m * ρ * (1 - b - α)) := by
      field_simp
    calc _ = ((C.card : ℝ)⁻¹) ^ 2 * ((C.card : ℝ) * ((C.card : ℝ) *
        (((A₁ ×ˢ A₂).card : ℝ) * (m * ρ * (1 - b - α))))) := h10.symm
      _ ≤ (C.card : ℝ)⁻¹ ^ 2 * ∑ t₁ ∈ C, ∑ t₂ ∈ C, ∑ p ∈ A₁ ×ˢ A₂,
          R (p.1 - p.2 + t₁ - t₂) :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
      _ ≤ _ := h8
  have h11 := le_of_mul_le_mul_left h7 hn
  rw [← div_eq_inv_mul, le_div_iff₀ hm]
  linarith

private lemma sqrt_one_sub_le {δ A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 - 2 * δ) :
    Real.sqrt A ≤ 1 - δ := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg δ]

private lemma quarter_le {ι : Type*} (s : Finset ι) (w X₁ X₂ : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hX₁0 : ∀ i ∈ s, 0 ≤ X₁ i) (hX₂0 : ∀ i ∈ s, 0 ≤ X₂ i) :
    ∑ i ∈ s, w i * (X₁ i * X₂ i) ^ ((1 : ℝ) / 4) ≤
      Real.sqrt (∑ i ∈ s, w i * Real.sqrt (X₁ i)) *
        Real.sqrt (∑ i ∈ s, w i * Real.sqrt (X₂ i)) := by
  have h := LocalizePotential.weighted_cs s w (fun i ↦ Real.sqrt (Real.sqrt (X₁ i)))
    (fun i ↦ Real.sqrt (Real.sqrt (X₂ i))) hw
  have e1 : ∀ i ∈ s, w i * (Real.sqrt (Real.sqrt (X₁ i)) * Real.sqrt (Real.sqrt (X₂ i))) =
      w i * (X₁ i * X₂ i) ^ ((1 : ℝ) / 4) := by
    intro i hi
    rw [LocalizePotential.sqrt_sqrt_eq_rpow (hX₁0 i hi),
      LocalizePotential.sqrt_sqrt_eq_rpow (hX₂0 i hi),
      Real.mul_rpow (hX₁0 i hi) (hX₂0 i hi)]
  have e2 : ∀ (X : ι → ℝ), (∀ i ∈ s, 0 ≤ X i) →
      ∑ i ∈ s, w i * Real.sqrt (Real.sqrt (X i)) ^ 2 = ∑ i ∈ s, w i * Real.sqrt (X i) := by
    intro X hX
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [Finset.sum_congr rfl e1, e2 X₁ hX₁0, e2 X₂ hX₂0] at h
  exact h

private lemma drop_aux {ι : Type*} (s : Finset ι) (w X₁ X₂ : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hX₁0 : ∀ i ∈ s, 0 ≤ X₁ i) (hX₂0 : ∀ i ∈ s, 0 ≤ X₂ i) {δ : ℝ}
    (hA : ∑ i ∈ s, w i * Real.sqrt (X₁ i) ≤ 1 - 2 * δ)
    (hm₂ : ∑ i ∈ s, w i * X₂ i ≤ 1) :
    ∑ i ∈ s, w i * (X₁ i * X₂ i) ^ ((1 : ℝ) / 4) ≤ 1 - δ := by
  have h1 := quarter_le s w X₁ X₂ hw hX₁0 hX₂0
  have h2 := LocalizePotential.jensen_sqrt s w X₂ hw hw1 hX₂0 hm₂
  rw [Real.sqrt_one] at h2
  have h3 : Real.sqrt (∑ i ∈ s, w i * Real.sqrt (X₂ i)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact h2
  have hA0 : 0 ≤ ∑ i ∈ s, w i * Real.sqrt (X₁ i) :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.sqrt_nonneg _)
  have h4 := sqrt_one_sub_le hA0 hA
  calc _ ≤ _ := h1
    _ ≤ (1 - δ) * 1 := mul_le_mul h4 h3 (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans h4)
    _ = _ := mul_one _

/-- Target 2: final potential bound of the second alternative. -/
theorem potential_drop_of_second_moment {ι : Type*} (s : Finset ι) (w X₁ X₂ : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hX₁0 : ∀ i ∈ s, 0 ≤ X₁ i) (hX₂0 : ∀ i ∈ s, 0 ≤ X₂ i) {K c : ℝ}
    (hX₁K : ∀ i ∈ s, X₁ i ≤ K) (hX₂K : ∀ i ∈ s, X₂ i ≤ K) (hK : 1 ≤ K) (hc : 0 < c)
    (hm₁ : ∑ i ∈ s, w i * X₁ i ≤ 1) (hm₂ : ∑ i ∈ s, w i * X₂ i ≤ 1)
    (hsq : 1 + c ≤ ∑ i ∈ s, w i * X₁ i ^ 2 ∨ 1 + c ≤ ∑ i ∈ s, w i * X₂ i ^ 2)
    {u₀ v₀ : ℝ} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) :
    ∑ i ∈ s, w i * ((u₀ * X₁ i) * (v₀ * X₂ i)) ^ ((1 : ℝ) / 4) ≤
      (1 - c / (4 * (1 + Real.sqrt K) ^ 2)) * (u₀ * v₀) ^ ((1 : ℝ) / 4) := by
  have _ := hc
  have hfac : ∑ i ∈ s, w i * ((u₀ * X₁ i) * (v₀ * X₂ i)) ^ ((1 : ℝ) / 4) =
      (u₀ * v₀) ^ ((1 : ℝ) / 4) * ∑ i ∈ s, w i * (X₁ i * X₂ i) ^ ((1 : ℝ) / 4) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have e : (u₀ * X₁ i) * (v₀ * X₂ i) = (u₀ * v₀) * (X₁ i * X₂ i) := by ring
    rw [e, Real.mul_rpow (by positivity) (mul_nonneg (hX₁0 i hi) (hX₂0 i hi))]
    ring
  rw [hfac, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hδ : c / (2 * (1 + Real.sqrt K) ^ 2) = 2 * (c / (4 * (1 + Real.sqrt K) ^ 2)) := by
    field_simp; ring
  rcases hsq with h | h
  · have := sqrt_mean_le_of_second_moment s w X₁ hw hw1 hX₁0 hX₁K hm₁ h
    exact drop_aux s w X₁ X₂ hw hw1 hX₁0 hX₂0 (δ := c / (4 * (1 + Real.sqrt K) ^ 2))
      (by linarith) hm₂
  · have := sqrt_mean_le_of_second_moment s w X₂ hw hw1 hX₂0 hX₂K hm₂ h
    have := drop_aux s w X₂ X₁ hw hw1 hX₂0 hX₁0 (δ := c / (4 * (1 + Real.sqrt K) ^ 2))
      (by linarith) hm₁
    simpa [mul_comm] using this

end MultilinearJumps

end
