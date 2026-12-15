module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # The coefficients of the signed testing lemma
The constants `a_d(δ)` of Lemma `signlem`: closed form, bounds and the recursion step. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

/-- `a_0(δ) = δ/8`, `a_d(δ) = a_{d-1}(δ²/3)/4`. -/
noncomputable def signCoeff : ℕ → ℝ → ℝ
  | 0, δ => δ / 8
  | d + 1, δ => signCoeff d (δ ^ 2 / 3) / 4

theorem signCoeff_eq (d : ℕ) (δ : ℝ) :
    signCoeff d δ = δ ^ (2 ^ d) / (8 * 4 ^ d * 3 ^ (2 ^ d - 1)) := by
  induction d generalizing δ with
  | zero => simp [signCoeff]
  | succ d ih =>
    rw [signCoeff, ih]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ d = m + 1 :=
      ⟨2 ^ d - 1, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
    have h2 : 2 ^ (d + 1) = 2 * m + 1 + 1 := by rw [pow_succ, hm]; ring
    rw [h2, hm]
    simp only [Nat.add_sub_cancel]
    rw [div_pow, ← pow_mul]
    field_simp
    ring

private lemma pow_le_self' {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (N : ℕ) (hN : 1 ≤ N) :
    δ ^ N ≤ δ := by
  simpa using pow_le_pow_of_le_one h0.le h1.le hN

theorem signCoeff_bounds (d : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < signCoeff d δ ∧ signCoeff d δ ≤ δ / 8 ∧
      (signCoeff d δ)⁻¹ ≤ (24 / δ) ^ (2 ^ d) * 4 ^ d := by
  rw [signCoeff_eq]
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ d = m + 1 := ⟨2 ^ d - 1, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  rw [hm]
  simp only [Nat.add_sub_cancel]
  have h4 : (1:ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  have h3 : (1:ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have hp : 0 < δ ^ (m + 1) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := pow_le_self' hδ0 hδ1 (m + 1) (by omega)
    nlinarith [mul_le_mul this (by nlinarith : (8:ℝ) ≤ 8 * 4 ^ d * 3 ^ m) (by norm_num) hδ0.le]
  · rw [inv_div, div_pow]
    have e : (24:ℝ) ^ (m + 1) = 8 * 3 ^ m * (3 * 8 ^ m) := by
      rw [show (24:ℝ) = 8 * 3 by norm_num, mul_pow, pow_succ, pow_succ]; ring
    rw [e, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
    have h8 : (1:ℝ) ≤ 3 * 8 ^ m := by
      have : (1:ℝ) ≤ 8 ^ m := one_le_pow₀ (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left h8 (by positivity : (0:ℝ) ≤ 8 * 3 ^ m * 4 ^ d)
    nlinarith

theorem signCoeff_step (d : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 * signCoeff (d + 1) δ + signCoeff (d + 1) δ ^ 2 ≤ 4 * signCoeff (d + 1) δ ∧
      4 * signCoeff (d + 1) δ = signCoeff d (δ ^ 2 / 3) := by
  refine ⟨?_, by rw [signCoeff]; ring⟩
  obtain ⟨h0, h1, -⟩ := signCoeff_bounds (d + 1) hδ0 hδ1
  nlinarith

end MultilinearJumps

end
