module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The potential after localizing
Weighted Cauchy-Schwarz and Jensen for the square root, giving
`E (U W)^{1/4} ≤ (u₀ v₀)^{1/4}` for a finite probability law. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace LocalizePotential

/-- Weighted Cauchy-Schwarz. -/
lemma weighted_cs {ι : Type u} (s : Finset ι) (w x y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * (x i * y i) ≤
      Real.sqrt (∑ i ∈ s, w i * x i ^ 2) * Real.sqrt (∑ i ∈ s, w i * y i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * x i)
    (fun i => Real.sqrt (w i) * y i)
  have e1 : ∑ i ∈ s, (Real.sqrt (w i) * x i) * (Real.sqrt (w i) * y i)
      = ∑ i ∈ s, w i * (x i * y i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Real.mul_self_sqrt (hw i hi)
    calc _ = (Real.sqrt (w i) * Real.sqrt (w i)) * (x i * y i) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ z : ι → ℝ, ∑ i ∈ s, (Real.sqrt (w i) * z i) ^ 2 = ∑ i ∈ s, w i * z i ^ 2 := by
    intro z
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [e1, e2, e2] at h
  have hA : 0 ≤ ∑ i ∈ s, w i * x i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hB : 0 ≤ ∑ i ∈ s, w i * y i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le h

lemma jensen_sqrt {ι : Type u} (s : Finset ι) (w U : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hU : ∀ i ∈ s, 0 ≤ U i) {u₀ : ℝ}
    (hEU : ∑ i ∈ s, w i * U i ≤ u₀) :
    ∑ i ∈ s, w i * Real.sqrt (U i) ≤ Real.sqrt u₀ := by
  have h := weighted_cs s w (fun i => Real.sqrt (U i)) (fun _ => 1) hw
  simp only [mul_one, one_pow] at h
  have e : ∑ i ∈ s, w i * Real.sqrt (U i) ^ 2 = ∑ i ∈ s, w i * U i :=
    Finset.sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hU i hi)]
  rw [e, hw1, Real.sqrt_one, mul_one] at h
  exact h.trans (Real.sqrt_le_sqrt hEU)

lemma sqrt_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num

end LocalizePotential

open LocalizePotential in
theorem expect_rpow_quarter_le {ι : Type u} (s : Finset ι) (hs : s.Nonempty) (w U W : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hU : ∀ i ∈ s, 0 ≤ U i)
    (hW : ∀ i ∈ s, 0 ≤ W i) {u₀ v₀ : ℝ} (hEU : ∑ i ∈ s, w i * U i ≤ u₀)
    (hEW : ∑ i ∈ s, w i * W i ≤ v₀) :
    ∑ i ∈ s, w i * (U i * W i) ^ ((1 : ℝ) / 4) ≤ (u₀ * v₀) ^ ((1 : ℝ) / 4) := by
  have _ := hs
  have hu0 : 0 ≤ u₀ := le_trans (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hU i hi)) hEU
  have hv0 : 0 ≤ v₀ := le_trans (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hW i hi)) hEW
  have e : ∀ i ∈ s, w i * (U i * W i) ^ ((1 : ℝ) / 4) =
      w i * (Real.sqrt (Real.sqrt (U i)) * Real.sqrt (Real.sqrt (W i))) := by
    intro i hi
    rw [sqrt_sqrt_eq_rpow (hU i hi), sqrt_sqrt_eq_rpow (hW i hi),
      Real.mul_rpow (hU i hi) (hW i hi)]
  rw [Finset.sum_congr rfl e]
  refine (weighted_cs s w _ _ hw).trans ?_
  have sq : ∀ z : ι → ℝ, (∀ i ∈ s, 0 ≤ z i) →
      ∑ i ∈ s, w i * Real.sqrt (Real.sqrt (z i)) ^ 2 = ∑ i ∈ s, w i * Real.sqrt (z i) :=
    fun z hz => Finset.sum_congr rfl fun i hi => by
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [sq U hU, sq W hW, ← sqrt_sqrt_eq_rpow (mul_nonneg hu0 hv0), Real.sqrt_mul hu0,
    Real.sqrt_mul (Real.sqrt_nonneg _)]
  have h1 := jensen_sqrt s w U hw hw1 hU hEU
  have h2 := jensen_sqrt s w W hw hw1 hW hEW
  refine mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end MultilinearJumps

end
