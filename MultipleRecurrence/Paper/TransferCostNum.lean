module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Proposition `transfer`: the numerical absorption of the costs

With `X = 2 + q + K + ξ⁻¹` and `Λ = C_* X²`, the cutoff cost and the unmarked cost are at most
`ξ / 5` once `C_*` is large depending only on the fixed constants. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCost

theorem exp_dom (A0 k c X : ℝ) (hA0 : 0 ≤ A0) (hk : 0 ≤ k) (hX : 1 ≤ X) (hc : k + A0 ≤ c) :
    A0 * Real.exp (k * X) ≤ Real.exp (c * X ^ 2) := by
  have hc0 : 0 ≤ c := by linarith
  have h1 : k * X + (c - k) ≤ c * X ^ 2 := by
    nlinarith [mul_nonneg hc0 (mul_nonneg (by linarith : 0 ≤ X) (by linarith : 0 ≤ X - 1)),
      mul_nonneg (by linarith : 0 ≤ c - k) (by linarith : 0 ≤ X - 1)]
  calc A0 * Real.exp (k * X) ≤ (c - k + 1) * Real.exp (k * X) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (c - k) * Real.exp (k * X) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c - k)]) (Real.exp_pos _).le
    _ = Real.exp (k * X + (c - k)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 h1

theorem pow_le_exp {X : ℝ} (hX : 0 ≤ X) (m : ℕ) : X ^ m ≤ Real.exp (m * X) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hX (by linarith [Real.add_one_le_exp X]) m

theorem cut_term {Ccut : ℝ} (hC : 0 < Ccut) (m : ℕ) {q K ξ Cstar : ℝ} (hq : 2 ≤ q) (hK : 1 ≤ K)
    (hξ : 0 < ξ) (hCs : 4 * ((m + 1) + 10 * Ccut) ≤ Cstar) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2))) :
    Ccut * (1 + K) ^ m * r ^ ((1 : ℝ) / 4) ≤ ξ / 5 := by
  set X : ℝ := 2 + q + K + ξ⁻¹ with hXdef
  have hξi : 0 < ξ⁻¹ := inv_pos.2 hξ
  have hX1 : 1 ≤ X := by rw [hXdef]; linarith
  have hX0 : 0 ≤ X := by linarith
  have hr4 : r ^ ((1 : ℝ) / 4) ≤ 2 * Real.exp (-(Cstar * X ^ 2 / 4)) := by
    refine (Real.rpow_le_rpow hr0 hr (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    refine mul_le_mul ?_ (Real.exp_le_exp.2 (by nlinarith [sq_nonneg X])) (Real.exp_pos _).le
      (by norm_num)
    calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hCs' : (m + 1 : ℝ) + 10 * Ccut ≤ Cstar / 4 := by linarith
  have key : 10 * Ccut * (1 + K) ^ m * ξ⁻¹ ≤ Real.exp (Cstar * X ^ 2 / 4) := by
    have h1 : (1 + K) ^ m ≤ Real.exp (m * X) :=
      (pow_le_pow_left₀ (by linarith) (by rw [hXdef]; linarith : 1 + K ≤ X) m).trans
        (pow_le_exp hX0 m)
    have h2 : ξ⁻¹ ≤ Real.exp X := by
      linarith [Real.add_one_le_exp X, (by rw [hXdef]; linarith : ξ⁻¹ ≤ X)]
    calc 10 * Ccut * (1 + K) ^ m * ξ⁻¹ ≤ 10 * Ccut * Real.exp (m * X) * Real.exp X := by
          gcongr
      _ = 10 * Ccut * Real.exp ((m + 1 : ℝ) * X) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Cstar / 4 * X ^ 2) := exp_dom _ _ _ _ (by positivity) (by positivity) hX1 hCs'
      _ = _ := by ring_nf
  have key2 : 10 * Ccut * (1 + K) ^ m ≤ Real.exp (Cstar * X ^ 2 / 4) * ξ :=
    (mul_inv_le_iff₀ hξ).1 key
  have hE := Real.exp_pos (Cstar * X ^ 2 / 4)
  have hneg : Real.exp (-(Cstar * X ^ 2 / 4)) = (Real.exp (Cstar * X ^ 2 / 4))⁻¹ := Real.exp_neg _
  calc Ccut * (1 + K) ^ m * r ^ ((1 : ℝ) / 4)
      ≤ Ccut * (1 + K) ^ m * (2 * Real.exp (-(Cstar * X ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left hr4 (by positivity)
    _ = (10 * Ccut * (1 + K) ^ m) * (Real.exp (Cstar * X ^ 2 / 4))⁻¹ / 5 := by rw [hneg]; ring
    _ ≤ (Real.exp (Cstar * X ^ 2 / 4) * ξ) * (Real.exp (Cstar * X ^ 2 / 4))⁻¹ / 5 := by
        gcongr
    _ = ξ / 5 := by field_simp

theorem unmarked_term {C1p : ℝ} (hC : 0 ≤ C1p) (m : ℕ) {q K ξ Cstar : ℝ} (hq : 2 ≤ q) (hK : 1 ≤ K)
    (hξ : 0 < ξ) (hCs : (m + 1 : ℝ) + 5 * 2 ^ m * C1p ≤ Cstar) :
    (Real.exp q + 1) ^ m * C1p * Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2)) ≤ ξ / 5 := by
  set X : ℝ := 2 + q + K + ξ⁻¹ with hXdef
  have hξi : 0 < ξ⁻¹ := inv_pos.2 hξ
  have hX1 : 1 ≤ X := by rw [hXdef]; linarith
  have hX0 : 0 ≤ X := by linarith
  have hq1 : 1 ≤ Real.exp q := Real.one_le_exp (by linarith)
  have h1 : (Real.exp q + 1) ^ m ≤ 2 ^ m * Real.exp (m * X) := by
    calc (Real.exp q + 1) ^ m ≤ (2 * Real.exp X) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ m
          have : Real.exp q ≤ Real.exp X := Real.exp_le_exp.2 (by rw [hXdef]; linarith)
          linarith
      _ = 2 ^ m * Real.exp (m * X) := by rw [mul_pow, ← Real.exp_nat_mul]
  have h2 : ξ⁻¹ ≤ Real.exp X := by
    linarith [Real.add_one_le_exp X, (by rw [hXdef]; linarith : ξ⁻¹ ≤ X)]
  have key : 5 * ((Real.exp q + 1) ^ m * C1p) * ξ⁻¹ ≤ Real.exp (Cstar * X ^ 2) := by
    calc 5 * ((Real.exp q + 1) ^ m * C1p) * ξ⁻¹
        ≤ 5 * ((2 ^ m * Real.exp (m * X)) * C1p) * Real.exp X := by gcongr
      _ = (5 * 2 ^ m * C1p) * Real.exp ((m + 1 : ℝ) * X) := by
          have : Real.exp ((m + 1 : ℝ) * X) = Real.exp (m * X) * Real.exp X := by
            rw [← Real.exp_add]; ring_nf
          rw [this]; ring
      _ ≤ _ := exp_dom _ _ _ _ (by positivity) (by positivity) hX1 hCs
  have key2 : 5 * ((Real.exp q + 1) ^ m * C1p) ≤ Real.exp (Cstar * X ^ 2) * ξ :=
    (mul_inv_le_iff₀ hξ).1 key
  have hE := Real.exp_pos (Cstar * X ^ 2)
  calc (Real.exp q + 1) ^ m * C1p * Real.exp (-(Cstar * X ^ 2))
      = (5 * ((Real.exp q + 1) ^ m * C1p)) * (Real.exp (Cstar * X ^ 2))⁻¹ / 5 := by
        rw [Real.exp_neg]; ring
    _ ≤ (Real.exp (Cstar * X ^ 2) * ξ) * (Real.exp (Cstar * X ^ 2))⁻¹ / 5 := by gcongr
    _ = ξ / 5 := by field_simp

end TransferCost

end MultilinearJumps

end
