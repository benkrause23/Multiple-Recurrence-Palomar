module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Paper.SignedTesting
public import MultipleRecurrence.Tests.Basic

/-! # The base case `d = 0` of the signed testing inequality
Paper line 601: `D` is a constant of modulus at most one; test against `1` and use `𝔼 W ≤ 1`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace SignedTestingZero

/-- Probability norms dominate the mean: `𝔼 W ≤ ‖W‖_{s}` for `W ≥ 0`, `s ≥ 1`. -/
theorem mean_le_avgNorm {n : ℕ} [NeZero n] {s : ℝ} (hs : 1 ≤ s) {W : ZMod n → ℝ}
    (hW : ∀ y, 0 ≤ W y) :
    (n : ℝ)⁻¹ * ∑ y, W y ≤ avgNorm Finset.univ s W := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs0 : 0 < s := by linarith
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (ZMod n))
    (fun _ => (n : ℝ)⁻¹) W (fun _ _ => (inv_pos.2 hn).le)
    (by simp [Finset.card_univ, ZMod.card, hn.ne']) (fun y _ => hW y) hs
  simp only [← Finset.mul_sum] at hJ
  unfold avgNorm
  simp only [Finset.card_univ, ZMod.card]
  have h2 : (n : ℝ)⁻¹ * ∑ y, |W y| ^ s = (n : ℝ)⁻¹ * ∑ y, W y ^ s := by
    congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [abs_of_nonneg (hW y)]
  rw [h2]
  have hm : 0 ≤ (n : ℝ)⁻¹ * ∑ y, W y :=
    mul_nonneg (inv_pos.2 hn).le (Finset.sum_nonneg fun y _ => hW y)
  have h3 : ((n : ℝ)⁻¹ * ∑ y, W y) = (((n : ℝ)⁻¹ * ∑ y, W y) ^ s) ^ (1 / s) := by
    rw [← Real.rpow_mul hm]
    simp [hs0.ne']
  rw [h3]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hm _) hJ (by positivity)

theorem exp_neg_le {δ Q : ℝ} (hδ : 0 < δ) (hQ : 4 + δ⁻¹ ≤ Q) :
    Real.exp (-Q) ≤ 3 * δ / 4 := by
  have hQ0 : 0 ≤ Q := by have := inv_pos.2 hδ; linarith
  have h1 := Real.quadratic_le_exp_of_nonneg hQ0
  have h2 : δ⁻¹ ≤ Q := by have := inv_pos.2 hδ; linarith
  have hpos : 0 < Real.exp Q := Real.exp_pos Q
  rw [Real.exp_neg, inv_le_comm₀ hpos (by positivity)]
  have h4' : 4 ≤ Q := by have := inv_pos.2 hδ; linarith
  have h3 : 2 * Q ≤ Q ^ 2 / 2 := by nlinarith
  have h4 : (3 * δ / 4)⁻¹ = 4 / 3 * δ⁻¹ := by field_simp
  rw [h4]
  have : 0 ≤ δ⁻¹ := (inv_pos.2 hδ).le
  nlinarith

end SignedTestingZero

theorem signedTesting_zero : SignedTestingStatement 0 := by
  refine ⟨1, ?_⟩
  intro p δ β hp hδ0 hδ1 hβ0 hβ1 n _ _ _ _ c _ _ μ χ hμ hEμ hχ u hu W F hW hWn hF hT
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hδi : 0 < δ⁻¹ := inv_pos.2 hδ0
  have hβi : 1 ≤ β⁻¹ := one_le_inv_iff₀.2 ⟨hβ0, hβ1⟩
  simp only [pow_one] at hT ⊢
  have hQ4 : 4 + δ⁻¹ ≤ 2 + p + δ⁻¹ + β⁻¹ := by linarith
  have hQ2 : 2 ≤ 2 + p + δ⁻¹ + β⁻¹ := by linarith
  have hmem : (fun _ : ℤ => (1 : ℝ)) ∈ Nils 0 (2 + p + δ⁻¹ + β⁻¹) :=
    (Nils_zero_iff hQ2).2 ⟨1, zero_le_one, le_rfl, rfl⟩
  have h := hT _ hmem
  simp only [mul_one, signCoeff] at h
  have hEW : (n : ℝ)⁻¹ * ∑ y, W y ≤ 1 :=
    (SignedTestingZero.mean_le_avgNorm (by linarith) hW).trans hWn
  have hsum : (n : ℝ)⁻¹ * ∑ y, (1 + W y) = 1 + (n : ℝ)⁻¹ * ∑ y, W y := by
    rw [Finset.sum_add_distrib]
    simp [mul_add, hn.ne']
  rw [hsum] at h
  have hK : ∀ y, |cycD c μ χ u y| ≤ 1 := fun y =>
    abs_cycD_le c μ χ u (fun x => (hμ x).1) hEμ hχ hu y
  have hconst : ∀ y, cycD c μ χ u y = cycD c μ χ u 0 := by
    intro y; simp [cycD]
  have hEq : (n : ℝ)⁻¹ * ∑ y, F y * cycD c μ χ u y =
      cycD c μ χ u 0 * ((n : ℝ)⁻¹ * ∑ y, F y) := by
    simp only [hconst, ← Finset.sum_mul]
    ring
  have hle : |(n : ℝ)⁻¹ * ∑ y, F y * cycD c μ χ u y| ≤ |(n : ℝ)⁻¹ * ∑ y, F y| := by
    rw [hEq, abs_mul]
    calc _ ≤ 1 * |(n : ℝ)⁻¹ * ∑ y, F y| := by
          gcongr; exact hK 0
      _ = _ := one_mul _
  have hexp := SignedTestingZero.exp_neg_le hδ0 hQ4
  refine hle.trans (h.trans ?_)
  nlinarith

end MultilinearJumps

end
