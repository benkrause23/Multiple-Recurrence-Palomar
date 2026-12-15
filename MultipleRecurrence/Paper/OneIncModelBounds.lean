module

public import MultipleRecurrence.Paper.OneIncModelNum

/-! # Lemma 4.1, Step 3: bookkeeping of the polynomial bounds
Elementary closure properties of the bounds `x ≤ Y ^ a` for `Y ≥ 2`, used to bound the
parameters `qq`, `K`, the constant `Cst` and the lower bound for the sizes of the updates. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

lemma pb_add {Y x y : ℝ} {a b : ℕ} (hY : 2 ≤ Y) (hx : x ≤ Y ^ a) (hy : y ≤ Y ^ b) :
    x + y ≤ Y ^ (a + b + 1) := by
  have h1 : Y ^ a ≤ Y ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : Y ^ b ≤ Y ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 ≤ Y ^ (a + b) := by positivity
  calc x + y ≤ Y ^ (a + b) + Y ^ (a + b) := by linarith
    _ = 2 * Y ^ (a + b) := by ring
    _ ≤ Y * Y ^ (a + b) := by gcongr
    _ = Y ^ (a + b + 1) := by ring

lemma pb_mul {Y x y : ℝ} {a b : ℕ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ Y ^ a)
    (hy : y ≤ Y ^ b) : x * y ≤ Y ^ (a + b) := by
  rw [pow_add]; exact mul_le_mul hx hy hy0 (hx0.trans hx)

lemma pb_pow {Y x : ℝ} {a : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ Y ^ a) (n : ℕ) : x ^ n ≤ Y ^ (a * n) := by
  rw [pow_mul]; exact pow_le_pow_left₀ hx0 hx n

lemma pb_base4 {Y x y z : ℝ} {a b c : ℕ} (hY : 2 ≤ Y) (hx : x ≤ Y ^ a) (hy : y ≤ Y ^ b)
    (hz : z ≤ Y ^ c) : 4 + x + y + z ≤ Y ^ (a + b + c + 3) := by
  have hY1 : 1 ≤ Y := by linarith
  have h1 : Y ^ a ≤ Y ^ (a + b + c) := pow_le_pow_right₀ hY1 (by omega)
  have h2 : Y ^ b ≤ Y ^ (a + b + c) := pow_le_pow_right₀ hY1 (by omega)
  have h3 : Y ^ c ≤ Y ^ (a + b + c) := pow_le_pow_right₀ hY1 (by omega)
  have h4 : 1 ≤ Y ^ (a + b + c) := one_le_pow₀ hY1
  have h5 : (8 : ℝ) ≤ Y ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY 3
  calc 4 + x + y + z ≤ 7 * Y ^ (a + b + c) := by linarith
    _ ≤ 8 * Y ^ (a + b + c) := by linarith
    _ ≤ Y ^ 3 * Y ^ (a + b + c) := by gcongr
    _ = Y ^ (a + b + c + 3) := by ring

lemma pb_le_succ {Y x : ℝ} {a : ℕ} (hY : 2 ≤ Y) (hx : x ≤ Y ^ a) (n : ℕ) (hn : a ≤ n) :
    x ≤ Y ^ n := hx.trans (pow_le_pow_right₀ (by linarith) hn)

/-- The constant `Cst` of the choice of the `ρ_i` is polynomially bounded. -/
lemma cst_bound {Y cE cH t : ℝ} {kE kH N₁ : ℕ} (hY : 2 ≤ Y) (hcE0 : 0 ≤ cE) (hcH0 : 0 ≤ cH)
    (ht1 : 1 ≤ t) (hcE : cE ≤ Y ^ kE) (hcH : cH ≤ Y ^ kH) (ht : t ≤ Y ^ N₁) (m : ℕ) :
    1 + cE * t ^ 4 * (max 1 (cH * t ^ 2)) ^ m ≤ Y ^ (kE + N₁ * 4 + (kH + N₁ * 2) * m + 1) := by
  have hY1 : 1 ≤ Y := by linarith
  have ht0 : 0 ≤ t := by linarith
  have h1 : t ^ 4 ≤ Y ^ (N₁ * 4) := pb_pow ht0 ht 4
  have h2 : t ^ 2 ≤ Y ^ (N₁ * 2) := pb_pow ht0 ht 2
  have h3 : cH * t ^ 2 ≤ Y ^ (kH + N₁ * 2) := pb_mul hcH0 (by positivity) hcH h2
  have h4 : max 1 (cH * t ^ 2) ≤ Y ^ (kH + N₁ * 2) := max_le (one_le_pow₀ hY1) h3
  have h5 : (max 1 (cH * t ^ 2)) ^ m ≤ Y ^ ((kH + N₁ * 2) * m) :=
    pb_pow (le_max_of_le_left zero_le_one) h4 m
  have h6 : cE * t ^ 4 * (max 1 (cH * t ^ 2)) ^ m ≤ Y ^ (kE + N₁ * 4 + (kH + N₁ * 2) * m) :=
    pb_mul (mul_nonneg hcE0 (by positivity)) (by positivity)
      (pb_mul hcE0 (by positivity) hcE h1) h5
  have h7 : 1 ≤ Y ^ (kE + N₁ * 4 + (kH + N₁ * 2) * m) := one_le_pow₀ hY1
  calc 1 + cE * t ^ 4 * (max 1 (cH * t ^ 2)) ^ m
      ≤ Y ^ (kE + N₁ * 4 + (kH + N₁ * 2) * m) + Y ^ (kE + N₁ * 4 + (kH + N₁ * 2) * m) := by
        linarith
    _ = 2 * Y ^ (kE + N₁ * 4 + (kH + N₁ * 2) * m) := by ring
    _ ≤ Y * Y ^ (kE + N₁ * 4 + (kH + N₁ * 2) * m) := by gcongr
    _ = _ := by ring

/-- The bound for the parameter `qq`. -/
lemma qq_bound {Y pstar r t S : ℝ} {N₁ kr c Cadj : ℕ} (hY : 2 ≤ Y) (hp0 : 0 ≤ pstar)
    (hp : pstar ≤ Y ^ N₁) (hr0 : 0 ≤ r) (hr : r ≤ Y ^ kr) (hS0 : 0 ≤ S) (hS : S ≤ Y ^ c)
    (ht : t ≤ Y ^ N₁) (ht1 : 1 ≤ t) :
    max ((2 + (pstar + 2) + r + S) ^ Cadj + Real.log t) 2 ≤
      Y ^ ((N₁ + kr + c + 3) * Cadj + N₁ + 1) := by
  have hY1 : 1 ≤ Y := by linarith
  have hb : 2 + (pstar + 2) + r + S ≤ Y ^ (N₁ + kr + c + 3) := by
    have := pb_base4 hY hp hr hS
    linarith
  have hb0 : 0 ≤ 2 + (pstar + 2) + r + S := by positivity
  have h1 : (2 + (pstar + 2) + r + S) ^ Cadj ≤ Y ^ ((N₁ + kr + c + 3) * Cadj) := pb_pow hb0 hb Cadj
  have h2 : Real.log t ≤ Y ^ N₁ := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
    linarith
  have h3 := pb_add hY h1 h2
  refine max_le ?_ ?_
  · exact h3
  · have : (2 : ℝ) ≤ Y ^ 1 := by simpa using hY
    exact this.trans (pow_le_pow_right₀ hY1 (by omega))

/-- The bound for the parameter `K`. -/
lemma K_bound {Y t a₀ : ℝ} {N₁ km Dρ Cadj : ℕ} (hY : 2 ≤ Y) (ρ : Fin m → ℝ)
    (hρ : ∀ i, 0 < ρ i ∧ (ρ i)⁻¹ ≤ Y ^ Dρ) (ht : t ≤ Y ^ N₁) (ht0 : 0 ≤ t)
    (hm : (m : ℝ) ≤ Y ^ km) (ha : a₀⁻¹ ≤ Y ^ 7) (ha0 : 0 < a₀) :
    1 + (∑ i, t ^ 2 * (2 + (ρ i)⁻¹) ^ Cadj) * (m / a₀) ≤
      Y ^ (km + (N₁ * 2 + (1 + Dρ + 1) * Cadj) + (km + 7) + 1) := by
  have hY1 : 1 ≤ Y := by linarith
  have h2 : (2 : ℝ) ≤ Y ^ 1 := by simpa using hY
  have hX : ∀ i, t ^ 2 * (2 + (ρ i)⁻¹) ^ Cadj ≤ Y ^ (N₁ * 2 + (1 + Dρ + 1) * Cadj) := by
    intro i
    have hr0 : 0 < (ρ i)⁻¹ := inv_pos.2 (hρ i).1
    have h1 : 2 + (ρ i)⁻¹ ≤ Y ^ (1 + Dρ + 1) := pb_add hY h2 (hρ i).2
    exact pb_mul (by positivity) (by positivity) (pb_pow ht0 ht 2) (pb_pow (by positivity) h1 Cadj)
  have hsum : ∑ i, t ^ 2 * (2 + (ρ i)⁻¹) ^ Cadj ≤ Y ^ (km + (N₁ * 2 + (1 + Dρ + 1) * Cadj)) := by
    calc ∑ i, t ^ 2 * (2 + (ρ i)⁻¹) ^ Cadj ≤ ∑ _i : Fin m, Y ^ (N₁ * 2 + (1 + Dρ + 1) * Cadj) :=
          Finset.sum_le_sum fun i _ => hX i
      _ = m * Y ^ (N₁ * 2 + (1 + Dρ + 1) * Cadj) := by simp
      _ ≤ _ := by rw [pow_add Y km]; exact mul_le_mul_of_nonneg_right hm (by positivity)
  have hma : (m : ℝ) / a₀ ≤ Y ^ (km + 7) := by
    rw [div_eq_mul_inv, pow_add]
    exact mul_le_mul hm ha (inv_nonneg.2 ha0.le) (by positivity)
  have hprod := pb_mul (Finset.sum_nonneg fun i _ => by
      have := inv_pos.2 (hρ i).1; positivity)
    (div_nonneg (Nat.cast_nonneg _) ha0.le) hsum hma
  have := pb_add hY (x := 1) (a := 0) (by simp) hprod
  simpa [zero_add] using this

end OneIncModel

end MultilinearJumps

end
