module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The second alternative: averaging lemmas
Three elementary averaging lemmas used in the second alternative of the base case:
a square-root mean bound from a second-moment lower bound, the autocorrelation maximum at
zero, and the choice of a good outcome from a weighted average. -/

@[expose] public section

namespace MultilinearJumps

universe u

theorem sqrt_mean_le_of_second_moment {ι : Type u} (s : Finset ι) (w X : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {K c : ℝ}
    (hX0 : ∀ i ∈ s, 0 ≤ X i) (hXK : ∀ i ∈ s, X i ≤ K)
    (hmean : ∑ i ∈ s, w i * X i ≤ 1) (hsq : 1 + c ≤ ∑ i ∈ s, w i * X i ^ 2) :
    ∑ i ∈ s, w i * Real.sqrt (X i) ≤ 1 - c / (2 * (1 + Real.sqrt K) ^ 2) := by
  set D := ∑ i ∈ s, w i * (1 - Real.sqrt (X i)) ^ 2 with hD
  have hpos : 0 < (1 + Real.sqrt K) ^ 2 := by positivity
  have h1 : ∑ i ∈ s, w i * (1 - X i) ^ 2 = 1 - 2 * ∑ i ∈ s, w i * X i
      + ∑ i ∈ s, w i * X i ^ 2 := by
    have : ∀ i ∈ s, w i * (1 - X i) ^ 2 = w i - 2 * (w i * X i) + w i * X i ^ 2 := by
      intro i _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hw1]
  have h2 : ∑ i ∈ s, w i * (1 - X i) ^ 2 ≤ D * (1 + Real.sqrt K) ^ 2 := by
    rw [hD, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have ht : Real.sqrt (X i) ≤ Real.sqrt K := Real.sqrt_le_sqrt (hXK i hi)
    have ht0 := Real.sqrt_nonneg (X i)
    have hX := Real.sq_sqrt (hX0 i hi)
    have : (1 - X i) ^ 2 ≤ (1 - Real.sqrt (X i)) ^ 2 * (1 + Real.sqrt K) ^ 2 := by
      have e : (1 - X i) ^ 2 = (1 - Real.sqrt (X i)) ^ 2 * (1 + Real.sqrt (X i)) ^ 2 := by
        rw [← mul_pow]; conv_lhs => rw [← hX]
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc w i * (1 - X i) ^ 2 ≤ w i * ((1 - Real.sqrt (X i)) ^ 2 * (1 + Real.sqrt K) ^ 2) :=
          mul_le_mul_of_nonneg_left this (hw i hi)
      _ = _ := by ring
  have h3 : c ≤ D * (1 + Real.sqrt K) ^ 2 := by linarith
  have h4 : c / (1 + Real.sqrt K) ^ 2 ≤ D := by
    rw [div_le_iff₀ hpos]; exact h3
  have h5 : ∑ i ∈ s, w i * Real.sqrt (X i) = (1 + ∑ i ∈ s, w i * X i - D) / 2 := by
    have : ∀ i ∈ s, w i * Real.sqrt (X i)
        = (w i + w i * X i - w i * (1 - Real.sqrt (X i)) ^ 2) / 2 := by
      intro i hi
      have hX := Real.sq_sqrt (hX0 i hi)
      have : X i = Real.sqrt (X i) ^ 2 := hX.symm
      nth_rewrite 2 [this]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hw1]
  rw [h5]
  have : c / (2 * (1 + Real.sqrt K) ^ 2) = c / (1 + Real.sqrt K) ^ 2 / 2 := by
    field_simp
  rw [this]
  linarith

theorem autocorrelation_le_autocorrelation_zero {G : Type u} [AddCommGroup G] [Fintype G]
    (g : G → ℝ) (z : G) :
    ∑ x, g (x + z) * g x ≤ ∑ x, g x * g x := by
  have hs : ∑ x, g (x + z) * g (x + z) = ∑ x, g x * g x :=
    Fintype.sum_equiv (Equiv.addRight z) _ _ (fun x => rfl)
  have : ∑ x, g (x + z) * g x ≤ ∑ x, (g (x + z) * g (x + z) + g x * g x) / 2 :=
    Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (g (x + z) - g x)]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hs] at this
  linarith

theorem exists_outcome_of_bad_fraction {ι : Type u} (s : Finset ι) (w Z Zb : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hZ : ∀ i ∈ s, 0 ≤ Z i) {c : ℝ} (hc : 0 < c)
    (hbad : ∑ i ∈ s, w i * Zb i ≤ c / 1000 * ∑ i ∈ s, w i * Z i) :
    ∃ i ∈ s, (∑ i ∈ s, w i * Z i) / 2 ≤ Z i - 100 * Zb i / c := by
  have hEZ : 0 ≤ ∑ i ∈ s, w i * Z i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hZ i hi)
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj, hwj⟩ : ∃ j ∈ s, 0 < w j := by
    by_contra h
    push Not at h
    have : ∑ i ∈ s, w i = 0 :=
      Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (hw i hi)
    linarith
  have hlt : ∑ i ∈ s, w i * (Z i - 100 * Zb i / c)
      < ∑ i ∈ s, w i * ((∑ j ∈ s, w j * Z j) / 2) :=
    Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (hcon i hi).le (hw i hi))
      ⟨j, hj, mul_lt_mul_of_pos_left (hcon j hj) hwj⟩
  have e1 : ∑ i ∈ s, w i * ((∑ j ∈ s, w j * Z j) / 2) = (∑ j ∈ s, w j * Z j) / 2 := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have e2 : ∑ i ∈ s, w i * (Z i - 100 * Zb i / c)
      = ∑ i ∈ s, w i * Z i - 100 / c * ∑ i ∈ s, w i * Zb i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e1, e2] at hlt
  have h3 : 100 / c * ∑ i ∈ s, w i * Zb i ≤ 100 / c * (c / 1000 * ∑ i ∈ s, w i * Z i) :=
    mul_le_mul_of_nonneg_left hbad (by positivity)
  have h4 : 100 / c * (c / 1000 * ∑ i ∈ s, w i * Z i) = (∑ i ∈ s, w i * Z i) / 10 := by
    field_simp; ring
  linarith

end MultilinearJumps

end
