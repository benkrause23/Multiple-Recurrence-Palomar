module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Int.Interval
public import MultipleRecurrence.Paper.TransferDefs
public import MultipleRecurrence.Tests.Basic

/-! # Proposition `transfer`: pointwise estimates for the cutoff

Products of factors with a cutoff, the bound `|W_i| ≤ H_i`, and sample points of an average
lying in the root. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCost

/-- `|∏ w_i - ∏ w_i c_i| ≤ ∑_j 1[c_j ≠ 1] ∏ h_i` when `|w_i| ≤ h_i` and `c_i ∈ [0,1]`. -/
theorem prod_diff_le (w h c : Fin m → ℝ) (hw : ∀ i, |w i| ≤ h i)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    |∏ i, w i - ∏ i, w i * c i| ≤ ∑ j, (if c j = 1 then (0 : ℝ) else 1) * ∏ i, h i := by
  have hh : ∀ i, 0 ≤ h i := fun i => (abs_nonneg _).trans (hw i)
  have hph : 0 ≤ ∏ i, h i := Finset.prod_nonneg fun i _ => hh i
  by_cases hall : ∀ j, c j = 1
  · simp only [hall, mul_one, sub_self, abs_zero, ite_true, zero_mul, Finset.sum_const_zero]
    exact le_rfl
  · push Not at hall
    obtain ⟨j0, hj0⟩ := hall
    have hpc0 : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ => (hc i).1
    have hpc1 : ∏ i, c i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hc i).1) fun i _ => (hc i).2
    have e1 : ∏ i, w i * c i = (∏ i, w i) * ∏ i, c i := Finset.prod_mul_distrib
    have h1 : |∏ i, w i| ≤ ∏ i, h i := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hw i
    have h2 : |∏ i, w i - ∏ i, w i * c i| ≤ |∏ i, w i| := by
      rw [e1, ← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 hpc1)]
      have : 1 - ∏ i, c i ≤ 1 := by linarith
      calc |∏ i, w i| * (1 - ∏ i, c i) ≤ |∏ i, w i| * 1 :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := mul_one _
    have h3 : (if c j0 = 1 then (0 : ℝ) else 1) * ∏ i, h i ≤
        ∑ j, (if c j = 1 then (0 : ℝ) else 1) * ∏ i, h i :=
      Finset.single_le_sum (f := fun j => (if c j = 1 then (0 : ℝ) else 1) * ∏ i, h i)
        (fun j _ => mul_nonneg (by split_ifs <;> norm_num) hph) (Finset.mem_univ j0)
    simp only [hj0, ↓reduceIte, one_mul] at h3
    exact h2.trans (h1.trans h3)

theorem abs_W_le {q : ℝ} (T : TestSums m q) (i : Fin m) (y : ℤ) : |T.W i y| ≤ T.H i y := by
  unfold TestSums.W TestSums.H
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [abs_mul, abs_of_nonneg (Nils.mem_Icc (T.ψ_mem i u) y).1]

theorem H_nonneg {q : ℝ} (T : TestSums m q) (i : Fin m) (y : ℤ) : 0 ≤ T.H i y :=
  (abs_nonneg _).trans (abs_W_le T i y)

theorem sample_mem_Icc {s t x c : ℤ} {N n : ℕ} (hx : x ∈ Finset.Icc s t)
    (hxN : x + c * N ∈ Finset.Icc s t) (hnN : n ≤ N) :
    x + c * n ∈ Finset.Icc s t := by
  rw [Finset.mem_Icc] at hx hxN ⊢
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
  have hnN' : (n : ℤ) ≤ N := by exact_mod_cast hnN
  rcases le_total 0 c with hc | hc
  · have : c * n ≤ c * N := mul_le_mul_of_nonneg_left hnN' hc
    have : 0 ≤ c * n := mul_nonneg hc hn0
    constructor <;> linarith
  · have : c * N ≤ c * n := mul_le_mul_of_nonpos_left hnN' hc
    have : c * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hn0
    constructor <;> linarith

end TransferCost

end MultilinearJumps

end
