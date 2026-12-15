module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Exponent bookkeeping for Proposition `adj`
All quantities of the proof are bounded by powers of `2 + p + r + ρ⁻¹` (resp. `2 + ρ⁻¹`); this
file chooses the single exponent `C`. -/

@[expose] public section

namespace MultilinearJumps

namespace AdjProof

lemma nat_mul_pow_le (A e : ℕ) {t : ℝ} (ht : 2 ≤ t) : (A : ℝ) * t ^ e ≤ t ^ (A + e) := by
  have h1 : (A : ℝ) ≤ 2 ^ A := by exact_mod_cast (Nat.lt_two_pow_self (n := A)).le
  have h2 : (2 : ℝ) ^ A ≤ t ^ A := pow_le_pow_left₀ (by norm_num) ht A
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)

lemma const_le_pow {c : ℝ} {t : ℝ} (ht : 2 ≤ t) : c ≤ t ^ ⌈c⌉₊ := by
  have := nat_mul_pow_le ⌈c⌉₊ 0 ht
  simp only [pow_zero, mul_one, add_zero] at this
  exact (Nat.le_ceil c).trans this

lemma pow_mono_exp {t : ℝ} (ht : 1 ≤ t) {a b : ℕ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  pow_le_pow_right₀ ht h

lemma add_le_pow {t : ℝ} (ht : 2 ≤ t) {x y : ℝ} {a b : ℕ} (hx : x ≤ t ^ a) (hy : y ≤ t ^ b) :
    x + y ≤ t ^ (max a b + 1) := by
  have h1 : t ^ a ≤ t ^ max a b := pow_mono_exp (by linarith) (le_max_left _ _)
  have h2 : t ^ b ≤ t ^ max a b := pow_mono_exp (by linarith) (le_max_right _ _)
  have h3 : (2 : ℝ) * t ^ max a b ≤ t ^ (max a b + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < t) (max a b)]
  linarith

lemma mul_le_pow {t : ℝ} (ht : 2 ≤ t) {x y : ℝ} {a b : ℕ} (hy0 : 0 ≤ y)
    (hx : x ≤ t ^ a) (hy : y ≤ t ^ b) : x * y ≤ t ^ (a + b) := by
  rw [pow_add]; exact mul_le_mul hx hy hy0 (by positivity)


lemma exp_mul_le {x a : ℝ} : x * Real.exp a ≤ Real.exp (x + a) := by
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos a).le

theorem exists_exponent (C₀ : ℝ) (bs A₀ C₁ C₃ : ℕ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℕ, ∀ (p r ρ ρ' : ℝ) (G M0 : ℕ), 2 ≤ p → 2 ≤ r → 0 < ρ → ρ < 1 →
      (M0 : ℝ) ≤ A₀ * (2 + ρ⁻¹) ^ 2 → (G : ℝ) ≤ bs * (M0 : ℝ) ^ 2 →
      ρ'⁻¹ = 4 * C₀ * G * ρ⁻¹ →
      (2 + p + r + ρ'⁻¹) ^ C₁ ≤ (2 + p + r + ρ⁻¹) ^ C ∧
      (G : ℝ) * Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
      C₀ * G * Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
      (2 + ((2 + p + r + ρ'⁻¹) ^ C₁ + 5 + bs + 4 * (M0 : ℝ))) ^ C₃ ≤ (2 + p + r + ρ⁻¹) ^ C ∧
      2 * C₀ * G * (2 + ρ'⁻¹) ^ C₁ ≤ (2 + ρ⁻¹) ^ C ∧
      16 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ (2 + p + r + ρ⁻¹) ^ C ∧
      2 * (bs : ℝ) + 3 ≤ (2 + p + r + ρ⁻¹) ^ C := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = ⌈C₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g, g = bs * A₀ ^ 2 + 4 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = 4 + c₀ + g₁ + 1 := ⟨_, rfl⟩
  obtain ⟨g₂', hg₂'⟩ : ∃ g, g = max 1 g₂ + 1 := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ g, g = g₂' * C₁ := ⟨_, rfl⟩
  obtain ⟨g₄, hg₄⟩ : ∃ g, g = g₁ + g₃ + c₀ := ⟨_, rfl⟩
  obtain ⟨g₅, hg₅⟩ : ∃ g, g = g₃ + A₀ + 2 := ⟨_, rfl⟩
  obtain ⟨g₆, hg₆⟩ : ∃ g, g = (12 + bs) + g₅ := ⟨_, rfl⟩
  obtain ⟨g₇, hg₇⟩ : ∃ g, g = 2 + c₀ + g₁ + (g₂ + 3) * C₁ := ⟨_, rfl⟩
  obtain ⟨g₈, hg₈⟩ : ∃ g, g = 18 + 2 * c₀ := ⟨_, rfl⟩
  obtain ⟨Cn, hCn⟩ : ∃ C, C = g₃ + (g₄ + 2) + g₆ * C₃ + g₇ + g₈ + (2 * bs + 3) := ⟨_, rfl⟩
  refine ⟨Cn, ?_⟩
  intro p r ρ ρ' G M0 hp hr hρ hρ1 hM0 hG hρ'
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hρi : 1 < ρ⁻¹ := (one_lt_inv₀ hρ).2 hρ1
  set τ : ℝ := 2 + ρ⁻¹ with hτ
  set t : ℝ := 2 + p + r + ρ⁻¹ with ht
  have hτ3 : 3 ≤ τ := by rw [hτ]; linarith
  have hτ2 : 2 ≤ τ := by linarith
  have hτt : τ ≤ t := by rw [hτ, ht]; linarith
  have ht2 : 2 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  have hC₀c : C₀ ≤ t ^ c₀ := by rw [hc₀]; exact const_le_pow ht2
  have hC₀τ : C₀ ≤ τ ^ c₀ := by rw [hc₀]; exact const_le_pow hτ2
  have hM0' : (M0 : ℝ) ≤ τ ^ (A₀ + 2) := hM0.trans (nat_mul_pow_le A₀ 2 hτ2)
  have hM0pos : (0 : ℝ) ≤ M0 := Nat.cast_nonneg M0
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hG1 : (G : ℝ) ≤ τ ^ g₁ := by
    refine hG.trans ?_
    have h1 : (M0 : ℝ) ^ 2 ≤ (A₀ * τ ^ 2) ^ 2 := pow_le_pow_left₀ hM0pos hM0 2
    calc (bs : ℝ) * (M0 : ℝ) ^ 2 ≤ bs * (A₀ * τ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg bs)
      _ = ((bs * A₀ ^ 2 : ℕ) : ℝ) * τ ^ 4 := by push_cast; ring
      _ ≤ τ ^ (bs * A₀ ^ 2 + 4) := nat_mul_pow_le _ _ hτ2
      _ = τ ^ g₁ := by rw [hg₁]
  have hρ'1 : ρ'⁻¹ ≤ τ ^ g₂ := by
    rw [hρ']
    have h1 : ρ⁻¹ ≤ τ := by rw [hτ]; linarith
    have h0 : 0 ≤ ρ⁻¹ := by positivity
    calc 4 * C₀ * G * ρ⁻¹ ≤ 4 * (τ ^ c₀) * τ ^ g₁ * τ := by gcongr
      _ = ((4 : ℕ) : ℝ) * τ ^ (c₀ + g₁ + 1) := by push_cast; ring
      _ ≤ τ ^ (4 + (c₀ + g₁ + 1)) := nat_mul_pow_le _ _ hτ2
      _ = τ ^ g₂ := by rw [hg₂]; ring_nf
  have hρ'0 : 0 ≤ ρ'⁻¹ := by rw [hρ']; positivity
  -- T₁ and a
  have hT₁ : 2 + p + r + ρ'⁻¹ ≤ t ^ g₂' := by
    have h1 : 2 + p + r + ρ'⁻¹ ≤ t ^ 1 + t ^ g₂ := by
      have : τ ^ g₂ ≤ t ^ g₂ := pow_le_pow_left₀ (by linarith) hτt g₂
      rw [pow_one, ht]; linarith [hρ'1, this, (by positivity : (0 : ℝ) ≤ ρ⁻¹)]
    exact h1.trans (by rw [hg₂']; exact add_le_pow ht2 (le_refl _) (le_refl _))
  have ha : (2 + p + r + ρ'⁻¹) ^ C₁ ≤ t ^ g₃ := by
    calc _ ≤ (t ^ g₂') ^ C₁ := pow_le_pow_left₀ (by positivity) hT₁ C₁
      _ = t ^ g₃ := by rw [← pow_mul, hg₃]
  have hCge : ∀ e : ℕ, e ≤ Cn → t ^ e ≤ t ^ Cn := fun e he => pow_mono_exp ht1 he
  have ha0 : 0 ≤ (2 + p + r + ρ'⁻¹) ^ C₁ := by positivity
  have hGt : (G : ℝ) ≤ t ^ g₁ := hG1.trans (pow_le_pow_left₀ (by linarith) hτt g₁)
  -- G + a and C₀ G + a
  have hGa : (G : ℝ) + (2 + p + r + ρ'⁻¹) ^ C₁ ≤ t ^ Cn := by
    have := add_le_pow ht2 hGt ha
    refine this.trans (hCge _ ?_)
    have : max g₁ g₃ ≤ g₁ + g₃ := max_le (by omega) (by omega)
    omega
  have hCGa : C₀ * (G : ℝ) + (2 + p + r + ρ'⁻¹) ^ C₁ ≤ t ^ Cn := by
    have h1 : C₀ * (G : ℝ) ≤ t ^ (c₀ + g₁) := mul_le_pow ht2 hG0 hC₀c hGt
    have := add_le_pow ht2 h1 ha
    refine this.trans (hCge _ ?_)
    have : max (c₀ + g₁) g₃ ≤ c₀ + g₁ + g₃ := max_le (by omega) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ha.trans (hCge _ (by omega))
  · calc (G : ℝ) * Real.exp _ ≤ Real.exp ((G : ℝ) + _) := exp_mul_le
      _ ≤ _ := Real.exp_le_exp.2 hGa
  · calc C₀ * (G : ℝ) * Real.exp _ ≤ Real.exp (C₀ * (G : ℝ) + _) := exp_mul_le
      _ ≤ _ := Real.exp_le_exp.2 hCGa
  · -- the complexity
    have h1 : (M0 : ℝ) ≤ t ^ (A₀ + 2) := hM0'.trans (pow_le_pow_left₀ (by linarith) hτt _)
    have hP : (2 + ((2 + p + r + ρ'⁻¹) ^ C₁ + 5 + bs + 4 * (M0 : ℝ))) ≤ ((12 + bs : ℕ) : ℝ) *
        t ^ g₅ := by
      have e1 : t ^ g₃ ≤ t ^ g₅ := pow_mono_exp ht1 (by omega)
      have e2 : t ^ (A₀ + 2) ≤ t ^ g₅ := pow_mono_exp ht1 (by omega)
      have e3 : (1 : ℝ) ≤ t ^ g₅ := one_le_pow₀ ht1
      push_cast
      nlinarith [(Nat.cast_nonneg bs : (0 : ℝ) ≤ bs)]
    have h2 : ((12 + bs : ℕ) : ℝ) * t ^ g₅ ≤ t ^ g₆ := by
      have := nat_mul_pow_le (12 + bs) g₅ ht2
      rw [hg₆]; exact this
    calc _ ≤ (t ^ g₆) ^ C₃ := pow_le_pow_left₀ (by positivity) (hP.trans h2) C₃
      _ = t ^ (g₆ * C₃) := by rw [← pow_mul]
      _ ≤ _ := hCge _ (by omega)
  · -- the majorant
    have h1 : 2 + ρ'⁻¹ ≤ τ ^ (g₂ + 3) := by
      have h3 : (3 : ℝ) * τ ^ g₂ ≤ τ ^ (3 + g₂) := by
        have := nat_mul_pow_le 3 g₂ hτ2
        simpa using this
      have h4 : (1 : ℝ) ≤ τ ^ g₂ := one_le_pow₀ hτ1
      calc 2 + ρ'⁻¹ ≤ 3 * τ ^ g₂ := by linarith
        _ ≤ τ ^ (3 + g₂) := h3
        _ = τ ^ (g₂ + 3) := by rw [add_comm]
    have h2 : (2 + ρ'⁻¹) ^ C₁ ≤ τ ^ ((g₂ + 3) * C₁) := by
      calc _ ≤ (τ ^ (g₂ + 3)) ^ C₁ := pow_le_pow_left₀ (by positivity) h1 C₁
        _ = _ := by rw [← pow_mul]
    have h3 : 2 * C₀ ≤ τ ^ (2 + c₀) := by
      have := nat_mul_pow_le 2 c₀ hτ2
      have h5 : (2 : ℝ) * C₀ ≤ 2 * τ ^ c₀ := by linarith
      simpa using h5.trans this
    have h4 : 2 * C₀ * G * (2 + ρ'⁻¹) ^ C₁ ≤ τ ^ (2 + c₀ + g₁ + (g₂ + 3) * C₁) := by
      have := mul_le_pow hτ2 hG0 h3 hG1
      have := mul_le_pow hτ2 (by positivity) this h2
      simpa [add_assoc] using this
    refine h4.trans ?_
    rw [← hg₇]
    exact pow_mono_exp hτ1 (by omega)
  · -- H large
    have h1 : C₀ ^ 2 ≤ t ^ (2 * c₀) := by
      calc C₀ ^ 2 ≤ (t ^ c₀) ^ 2 := pow_le_pow_left₀ hC₀0 hC₀c 2
        _ = _ := by rw [← pow_mul, mul_comm]
    have h2 : (ρ⁻¹) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) (by rw [ht]; linarith) 2
    have h3 : 16 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ ((16 : ℕ) : ℝ) * t ^ (2 * c₀ + 2) := by
      push_cast
      rw [pow_add]
      nlinarith [pow_nonneg hC₀0 2, sq_nonneg ρ⁻¹, pow_nonneg (by linarith : (0 : ℝ) ≤ t) (2 * c₀)]
    refine h3.trans ((nat_mul_pow_le 16 _ ht2).trans (hCge _ (by omega)))
  · have := nat_mul_pow_le (2 * bs + 3) 0 ht2
    simp only [pow_zero, mul_one, add_zero] at this
    push_cast at this
    exact this.trans (hCge _ (by omega))

end AdjProof

end MultilinearJumps

end
