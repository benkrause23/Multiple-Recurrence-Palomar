module

public import MultipleRecurrence.Paper.OneIncModelPoly

/-! # Lemma 4.1, Step 3: polynomial bounds in `X = 2 + p + ε⁻¹`
The tolerances at `a₀ = ε / 100`, and `p_* = oiPstar`, are polynomially bounded in `X`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

lemma le_pow_mono {Y x : ℝ} (hY : 1 ≤ Y) {a b : ℕ} (h : x ≤ Y ^ a) (hab : a ≤ b) :
    x ≤ Y ^ b := h.trans (pow_le_pow_right₀ hY hab)

/-- Elementary facts about `X = 2 + p + ε⁻¹`. -/
lemma X_facts {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    6 ≤ 2 + p + ε⁻¹ ∧ p ≤ 2 + p + ε⁻¹ ∧ ε⁻¹ ≤ 2 + p + ε⁻¹ ∧ 0 < ε / 100 ∧ ε / 100 ≤ 1 ∧
      (ε / 100)⁻¹ ≤ (2 + p + ε⁻¹) ^ 7 := by
  have h1 : 2 < ε⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hε]; linarith
  have hY : 6 ≤ 2 + p + ε⁻¹ := by linarith
  refine ⟨hY, by linarith, by linarith, by positivity, by linarith, ?_⟩
  have h2 : (ε / 100)⁻¹ = 100 * ε⁻¹ := by rw [inv_div]; field_simp
  rw [h2]
  have h3 : (100 : ℝ) ≤ (2 + p + ε⁻¹) ^ 6 := by
    calc (100 : ℝ) ≤ 6 ^ 6 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hY 6
  calc 100 * ε⁻¹ ≤ (2 + p + ε⁻¹) ^ 6 * (2 + p + ε⁻¹) := by
        have : ε⁻¹ ≤ 2 + p + ε⁻¹ := by linarith
        have h0 : 0 ≤ ε⁻¹ := by positivity
        nlinarith
    _ = (2 + p + ε⁻¹) ^ 7 := by ring

/-- The tolerances and `p_*` are polynomially bounded in `X`. -/
theorem num_base (hm1 : 1 ≤ m) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ N : ℕ, ∀ p ε : ℝ, 2 ≤ p → 0 < ε → ε < 1 / 2 →
      ((oiTstar m C₀ (ε / 100) : ℝ) + 1 ≤ (2 + p + ε⁻¹) ^ N) ∧
      (∀ j : Fin m, tolB m C₀ (ε / 100) (j + 1) ≤ (2 + p + ε⁻¹) ^ N) ∧
      (0 ≤ oiPstar m C₀ (ε / 100) p) ∧ oiPstar m C₀ (ε / 100) p ≤ (2 + p + ε⁻¹) ^ N := by
  obtain ⟨-, N₁, h₁⟩ := pb_oiTstar hm1 hC₀
  obtain ⟨-, N₂, h₂⟩ := PB.sum (Finset.range m) (f := fun i a => tolB m C₀ a (i + 1))
    (fun i _ => pb_tolB hm1 hC₀ (i + 1))
  obtain ⟨-, N₃, h₃⟩ := PB.prod (Finset.range m) (f := fun i a => tolB m C₀ a (i + 1))
    (fun i _ => pb_tolB hm1 hC₀ (i + 1))
  refine ⟨N₁ + N₂ + N₃ + 9, fun p ε hp hε hε2 => ?_⟩
  obtain ⟨hY6, hpY, hεY, ha0, ha1, hainv⟩ := X_facts hp hε hε2
  set Y : ℝ := 2 + p + ε⁻¹ with hYdef
  have hY1 : 1 ≤ Y := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have e₁ : (oiTstar m C₀ (ε / 100) : ℝ) + 1 ≤ Y ^ N₁ := h₁ Y (ε / 100) hY2 ha0 ha1 hainv
  have e₂ : ∑ i ∈ Finset.range m, tolB m C₀ (ε / 100) (i + 1) ≤ Y ^ N₂ :=
    h₂ Y (ε / 100) hY2 ha0 ha1 hainv
  have e₃ : ∏ i ∈ Finset.range m, tolB m C₀ (ε / 100) (i + 1) ≤ Y ^ N₃ :=
    h₃ Y (ε / 100) hY2 ha0 ha1 hainv
  have hTol := tolerances_spec hm1 hC₀ ha0 ha1
  have hB1 : ∀ i : ℕ, 1 ≤ i → 1 ≤ tolB m C₀ (ε / 100) i := fun i hi => (hTol.2.1 i hi).2.2
  refine ⟨le_pow_mono hY1 e₁ (by omega), fun j => ?_, ?_, ?_⟩
  · have : tolB m C₀ (ε / 100) (j + 1) ≤ ∑ i ∈ Finset.range m, tolB m C₀ (ε / 100) (i + 1) :=
      Finset.single_le_sum (f := fun i => tolB m C₀ (ε / 100) (i + 1))
        (fun i _ => zero_le_one.trans (hB1 _ (by omega))) (Finset.mem_range.2 j.2)
    exact le_pow_mono hY1 (this.trans e₂) (by omega)
  · unfold oiPstar
    have hPr : 1 ≤ ∏ i ∈ Finset.range m, tolB m C₀ (ε / 100) (i + 1) := by
      calc (1 : ℝ) = ∏ i ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hB1 (i + 1) (by omega)
    have : 1 ≤ (1 + ∏ i ∈ Finset.range m, tolB m C₀ (ε / 100) (i + 1)) / (ε / 100) := by
      rw [le_div_iff₀ ha0]; linarith
    have := Real.log_nonneg this
    linarith
  · unfold oiPstar
    have hPr : 1 ≤ ∏ i ∈ Finset.range m, tolB m C₀ (ε / 100) (i + 1) := by
      calc (1 : ℝ) = ∏ i ∈ Finset.range m, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hB1 (i + 1) (by omega)
    have hpos : 0 < (1 + ∏ i ∈ Finset.range m, tolB m C₀ (ε / 100) (i + 1)) / (ε / 100) := by
      positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hq : (1 + ∏ i ∈ Finset.range m, tolB m C₀ (ε / 100) (i + 1)) / (ε / 100) ≤
        2 * Y ^ (N₃ + 7) := by
      rw [div_eq_mul_inv]
      have h1 : 1 + ∏ i ∈ Finset.range m, tolB m C₀ (ε / 100) (i + 1) ≤ 2 * Y ^ N₃ := by
        have : 1 ≤ Y ^ N₃ := one_le_pow₀ hY1
        linarith
      calc _ ≤ (2 * Y ^ N₃) * Y ^ 7 := mul_le_mul h1 hainv (by positivity) (by positivity)
        _ = 2 * Y ^ (N₃ + 7) := by ring
    have h3 : 3 ≤ Y ^ 2 := by nlinarith
    have hY7 : 1 ≤ Y ^ (N₃ + 7) := one_le_pow₀ hY1
    calc p + Real.log _ ≤ p + 2 * Y ^ (N₃ + 7) := by linarith
      _ ≤ Y + 2 * Y ^ (N₃ + 7) := by linarith
      _ ≤ Y ^ (N₃ + 7) * Y + 2 * Y ^ (N₃ + 7) := by
          have : Y ≤ Y ^ (N₃ + 7) * Y := by nlinarith
          linarith
      _ = Y ^ (N₃ + 7) * (Y + 2) := by ring
      _ ≤ Y ^ (N₃ + 7) * Y ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = Y ^ (N₃ + 9) := by ring
      _ ≤ Y ^ (N₁ + N₂ + N₃ + 9) := pow_le_pow_right₀ hY1 (by omega)

end OneIncModel

end MultilinearJumps

end
