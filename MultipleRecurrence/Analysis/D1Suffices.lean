module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # (d1) suffices
If the bilinear inequality (d1) holds for all `[0,1]`-valued tests, then at most an `e^{-p}`
fraction of shifts violate the degree-one conclusion for the constant test `1`. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace D1Suffices

/-- Reindexing identity for the bilinear form with `H₂ = 1_U(-·)`. -/
lemma bilinear_eq {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] (a J : G → ℝ)
    (c : ℝ) (U : Finset G) :
    ∑ x, ∑ y, (c * J x) * (if -y ∈ U then (1 : ℝ) else 0) * a (x + y) =
      c * ∑ h ∈ U, ∑ y, a y * J (y + h) := by
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Equiv.neg G)]
  simp only [Equiv.neg_apply, neg_neg]
  have : ∀ y : G, ∑ x, (c * J x) * (if y ∈ U then (1 : ℝ) else 0) * a (x + -y) =
      if y ∈ U then c * ∑ z, a z * J (z + y) else 0 := by
    intro y
    by_cases hy : y ∈ U
    · simp only [hy, ite_true, mul_one]
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addRight y)]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Equiv.coe_addRight, add_neg_cancel_right]
      ring
    · simp [hy]
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

end D1Suffices

set_option linter.unusedDecidableInType false in
theorem d1_suffices {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] (a J : G → ℝ) {p : ℝ}
    (hp : 0 < p) (hJ0 : ∀ y, 0 ≤ J y) (hJ : ∀ y, J y ≤ Real.exp p)
    (hd1 : ∀ H₁ H₂ : G → ℝ, (∀ x, 0 ≤ H₁ x ∧ H₁ x ≤ 1) → (∀ y, 0 ≤ H₂ y ∧ H₂ y ≤ 1) →
      ((Fintype.card G : ℝ)⁻¹) ^ 2 * ∑ x, ∑ y, H₁ x * H₂ y * a (x + y) ≤ Real.exp (-(4 * p))) :
    ((Finset.univ.filter fun h ↦
        Real.exp (-p) < (Fintype.card G : ℝ)⁻¹ * ∑ y, a y * J (y + h)).card : ℝ) ≤
      Real.exp (-p) * Fintype.card G := by
  by_contra hcon
  push Not at hcon
  set U := Finset.univ.filter fun h ↦
        Real.exp (-p) < (Fintype.card G : ℝ)⁻¹ * ∑ y, a y * J (y + h) with hU
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  have hep : 0 < Real.exp (-p) := Real.exp_pos _
  have hpe : Real.exp (-p) * Real.exp p = 1 := by
    rw [← Real.exp_add]; simp
  have h1 := hd1 (fun x => Real.exp (-p) * J x) (fun y => if -y ∈ U then 1 else 0)
    (fun x => ⟨mul_nonneg hep.le (hJ0 x), by
      calc Real.exp (-p) * J x ≤ Real.exp (-p) * Real.exp p :=
            mul_le_mul_of_nonneg_left (hJ x) hep.le
        _ = 1 := hpe⟩)
    (fun y => by split_ifs <;> simp)
  rw [D1Suffices.bilinear_eq] at h1
  have hS : ∀ h ∈ U, Real.exp (-p) * N ≤ ∑ y, a y * J (y + h) := by
    intro h hh
    rw [hU, Finset.mem_filter] at hh
    have := hh.2
    rw [← div_eq_inv_mul, lt_div_iff₀ hNpos] at this
    nlinarith
  have hsum : (U.card : ℝ) * (Real.exp (-p) * N) ≤ ∑ h ∈ U, ∑ y, a y * J (y + h) := by
    have := Finset.card_nsmul_le_sum U (fun h => ∑ y, a y * J (y + h)) (Real.exp (-p) * N) hS
    simpa using this
  have e3 : Real.exp (-(4 * p)) < Real.exp (-p) * Real.exp (-p) * Real.exp (-p) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr; linarith
  have hN2 : 0 < N⁻¹ ^ 2 := by positivity
  have key : Real.exp (-p) * Real.exp (-p) * Real.exp (-p) * N ^ 2 <
      Real.exp (-p) * ((U.card : ℝ) * (Real.exp (-p) * N)) := by
    have : Real.exp (-p) * N < U.card := hcon
    nlinarith [mul_pos hep hNpos, mul_pos (mul_pos hep hep) hNpos]
  have h2 : Real.exp (-p) * ((U.card : ℝ) * (Real.exp (-p) * N)) ≤
      Real.exp (-p) * ∑ h ∈ U, ∑ y, a y * J (y + h) :=
    mul_le_mul_of_nonneg_left hsum hep.le
  have h3 : N⁻¹ ^ 2 * (Real.exp (-p) * Real.exp (-p) * Real.exp (-p) * N ^ 2) =
      Real.exp (-p) * Real.exp (-p) * Real.exp (-p) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_left (key.trans_le h2) hN2
  linarith

end MultilinearJumps

end
