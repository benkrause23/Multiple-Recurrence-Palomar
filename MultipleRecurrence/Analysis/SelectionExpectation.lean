module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-! # Expectations of the random selection in the second alternative
Averaging the keep probabilities over the random shifts `z`, and the bounds on the
kept fraction of pairs. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

set_option linter.unusedDecidableInType false in
theorem keep_pair_expectation {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (L Lp : Finset G) (F : G → ℝ) (hsupp : ∀ x ∉ L, F x = 0) {M : ℝ} (q : ℕ) (a₁ a₂ : G)
    (h₁ : ∀ x ∈ L, x - a₁ ∈ Lp) :
    ((Lp.card : ℝ)⁻¹) ^ q * ∑ z ∈ Fintype.piFinset (fun _ : Fin q ↦ Lp),
        ∏ i, (F (z i + a₁) / M) * (F (z i + a₂) / M) =
      ((Lp.card * M ^ 2 : ℝ)⁻¹ * ∑ x, F (x + (a₂ - a₁)) * F x) ^ q := by
  rw [← Finset.prod_univ_sum (fun _ : Fin q ↦ Lp)
    (fun _ z ↦ (F (z + a₁) / M) * (F (z + a₂) / M))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]
  congr 1
  have h1 : ∑ z ∈ Lp, (F (z + a₁) / M) * (F (z + a₂) / M) =
      ∑ z, (F (z + a₁) / M) * (F (z + a₂) / M) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have : F (z + a₁) = 0 := by
      apply hsupp
      intro hL
      exact hz (by simpa using h₁ _ hL)
    simp [this]
  have h2 : ∑ z, (F (z + a₁) / M) * (F (z + a₂) / M) =
      (M ^ 2)⁻¹ * ∑ x, F (x + (a₂ - a₁)) * F x := by
    rw [← Equiv.sum_comp (Equiv.addRight a₁) (fun x ↦ F (x + (a₂ - a₁)) * F x),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Equiv.coe_addRight]
    have : z + a₁ + (a₂ - a₁) = z + a₂ := by abel
    rw [this]
    field_simp
  rw [h1, h2, mul_inv, mul_assoc]

theorem kept_fraction_bounds {ι : Type u} (P : Finset ι) (R : ι → ℝ) (hR : ∀ i ∈ P, 0 ≤ R i)
    {κ c₂ : ℝ} (hκ : 0 ≤ κ) (hc₂ : 0 < c₂) {q : ℕ}
    (hmom : (1 + c₂) ^ q ≤ (P.card : ℝ)⁻¹ * ∑ i ∈ P, R i ^ q) :
    κ ^ q * (1 + c₂) ^ q ≤ (P.card : ℝ)⁻¹ * ∑ i ∈ P, (κ * R i) ^ q ∧
    (P.card : ℝ)⁻¹ * ∑ i ∈ P.filter (fun i ↦ R i < 1 + c₂ / 2), (κ * R i) ^ q ≤
      ((1 + c₂ / 2) / (1 + c₂)) ^ q * ((P.card : ℝ)⁻¹ * ∑ i ∈ P, (κ * R i) ^ q) := by
  have hE : (P.card : ℝ)⁻¹ * ∑ i ∈ P, (κ * R i) ^ q =
      κ ^ q * ((P.card : ℝ)⁻¹ * ∑ i ∈ P, R i ^ q) := by
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  have hc : (0 : ℝ) < 1 + c₂ := by linarith
  have hcard : (0 : ℝ) ≤ (P.card : ℝ)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · rw [hE]
    exact mul_le_mul_of_nonneg_left hmom (by positivity)
  · set r : ℝ := (1 + c₂ / 2) / (1 + c₂) with hr
    have hbad : ∑ i ∈ P.filter (fun i ↦ R i < 1 + c₂ / 2), (κ * R i) ^ q ≤
        ∑ i ∈ P.filter (fun i ↦ R i < 1 + c₂ / 2), (κ * (1 + c₂ / 2)) ^ q := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_filter] at hi
      apply pow_le_pow_left₀ (mul_nonneg hκ (hR i hi.1))
      exact mul_le_mul_of_nonneg_left hi.2.le hκ
    have hcnt : ((P.filter (fun i ↦ R i < 1 + c₂ / 2)).card : ℝ) ≤ P.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hpos : (0 : ℝ) ≤ (κ * (1 + c₂ / 2)) ^ q := by positivity
    have h3 : ∑ i ∈ P.filter (fun i ↦ R i < 1 + c₂ / 2), (κ * (1 + c₂ / 2)) ^ q ≤
        P.card * (κ * (1 + c₂ / 2)) ^ q := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcnt hpos
    have h4 : (1 + c₂ / 2) ^ q = r ^ q * (1 + c₂) ^ q := by
      rw [← mul_pow, hr, div_mul_cancel₀ _ hc.ne']
    have h5 : (κ * (1 + c₂ / 2)) ^ q ≤ r ^ q * (κ ^ q *
        ((P.card : ℝ)⁻¹ * ∑ i ∈ P, R i ^ q)) := by
      rw [mul_pow, h4]
      have := mul_le_mul_of_nonneg_left hmom (by positivity : 0 ≤ κ ^ q * r ^ q)
      nlinarith [this]
    rw [hE]
    have hP : (P.card : ℝ)⁻¹ * ∑ i ∈ P.filter (fun i ↦ R i < 1 + c₂ / 2), (κ * R i) ^ q ≤
        (P.card : ℝ)⁻¹ * (P.card * (κ * (1 + c₂ / 2)) ^ q) :=
      mul_le_mul_of_nonneg_left (hbad.trans h3) hcard
    refine hP.trans ?_
    rcases Nat.eq_zero_or_pos P.card with h0 | h0
    · rw [h0]; simp
    · have : (P.card : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
      exact h5

end MultilinearJumps

end
