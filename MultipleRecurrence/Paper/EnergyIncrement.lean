module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.Basic

/-! # The energy decrement of one update (Lemma 4.1, Step 2)

Adding `(a / C₀²) D` on an interval `J` on which the correlation with the adjoint `D` exceeds
`a |J|` decreases the energy `∑_P |v - g|²` by at least `a² C₀⁻² |J|`. Summing over a chain of
updates bounds the total size of the update intervals by `C₀² a⁻² |P|`. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace EnergyIncrement

private lemma pointwise (r d a C : ℝ) (b : Prop) [Decidable b] :
    (r - (if b then a / C ^ 2 * d else 0)) ^ 2 =
      r ^ 2 - if b then (2 * (a / C ^ 2) * (r * d) - (a / C ^ 2) ^ 2 * d ^ 2) else 0 := by
  split_ifs <;> ring

end EnergyIncrement

theorem energy_decrement (P J : Finset ℤ) (hJ : J ⊆ P) (v g D : ℤ → ℝ) {a C₀ : ℝ} (ha : 0 < a)
    (hC₀ : 0 < C₀) (hD : ∀ y ∈ J, |D y| ≤ C₀)
    (hcorr : a * J.card < ∑ y ∈ J, (v y - g y) * D y) :
    ∑ y ∈ P, (v y - (g y + if y ∈ J then a / C₀ ^ 2 * D y else 0)) ^ 2 ≤
      ∑ y ∈ P, (v y - g y) ^ 2 - a ^ 2 / C₀ ^ 2 * J.card := by
  have h1 : ∀ y ∈ P, (v y - (g y + if y ∈ J then a / C₀ ^ 2 * D y else 0)) ^ 2 =
      (v y - g y) ^ 2 - if y ∈ J then (2 * (a / C₀ ^ 2) * ((v y - g y) * D y)
        - (a / C₀ ^ 2) ^ 2 * D y ^ 2) else 0 := by
    intro y _
    rw [← EnergyIncrement.pointwise (v y - g y) (D y) a C₀ (y ∈ J)]
    congr 1; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hJ]
  have h2 : ∑ y ∈ J, (2 * (a / C₀ ^ 2) * ((v y - g y) * D y) - (a / C₀ ^ 2) ^ 2 * D y ^ 2) ≥
      a ^ 2 / C₀ ^ 2 * J.card := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 : ∑ y ∈ J, D y ^ 2 ≤ ∑ y ∈ J, C₀ ^ 2 := by
      refine Finset.sum_le_sum fun y hy => ?_
      have := hD y hy
      rw [← sq_abs (D y)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have hl : 0 < a / C₀ ^ 2 := by positivity
    have h4 : (a / C₀ ^ 2) ^ 2 * ∑ y ∈ J, D y ^ 2 ≤ (a / C₀ ^ 2) ^ 2 * (J.card * C₀ ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 2 * (a / C₀ ^ 2) * (a * J.card) ≤
        2 * (a / C₀ ^ 2) * ∑ y ∈ J, (v y - g y) * D y :=
      mul_le_mul_of_nonneg_left hcorr.le (by positivity)
    have h6 : 2 * (a / C₀ ^ 2) * (a * J.card) - (a / C₀ ^ 2) ^ 2 * (J.card * C₀ ^ 2) =
        a ^ 2 / C₀ ^ 2 * J.card := by
      field_simp
      ring
    linarith
  linarith

theorem sum_update_sizes_le (P : Finset ℤ) (v : ℤ → ℝ) (hv : ∀ y ∈ P, |v y| ≤ 1) {a C₀ : ℝ}
    (ha : 0 < a) (hC₀ : 0 < C₀) (n : ℕ) (J : ℕ → Finset ℤ) (D : ℕ → ℤ → ℝ)
    (hJ : ∀ t < n, J t ⊆ P) (hD : ∀ t < n, ∀ y ∈ J t, |D t y| ≤ C₀) (g : ℕ → ℤ → ℝ)
    (hg0 : g 0 = 0)
    (hgs : ∀ t < n, g (t + 1) = fun y ↦ g t y + if y ∈ J t then a / C₀ ^ 2 * D t y else 0)
    (hcorr : ∀ t < n, a * (J t).card < ∑ y ∈ J t, (v y - g t y) * D t y) :
    ∑ t ∈ Finset.range n, ((J t).card : ℝ) ≤ C₀ ^ 2 / a ^ 2 * P.card := by
  have key : ∀ m ≤ n, ∑ y ∈ P, (v y - g m y) ^ 2 ≤
      ∑ y ∈ P, (v y) ^ 2 - a ^ 2 / C₀ ^ 2 * ∑ t ∈ Finset.range m, ((J t).card : ℝ) := by
    intro m
    induction m with
    | zero => intro _; simp [hg0]
    | succ m ih =>
      intro hm
      have h := energy_decrement P (J m) (hJ m hm) v (g m) (D m) ha hC₀ (hD m hm) (hcorr m hm)
      rw [hgs m hm]
      rw [Finset.sum_range_succ, mul_add]
      have := ih (by omega)
      linarith
  have h0 := key n le_rfl
  have hE : ∑ y ∈ P, (v y) ^ 2 ≤ P.card := by
    have : ∑ y ∈ P, (v y) ^ 2 ≤ ∑ y ∈ P, (1 : ℝ) := by
      refine Finset.sum_le_sum fun y hy => ?_
      rw [← sq_abs (v y)]
      have := hv y hy
      nlinarith [abs_nonneg (v y)]
    simpa using this
  have hn : 0 ≤ ∑ y ∈ P, (v y - g n y) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 < a ^ 2 / C₀ ^ 2 := by positivity
  have : a ^ 2 / C₀ ^ 2 * ∑ t ∈ Finset.range n, ((J t).card : ℝ) ≤ P.card := by linarith
  have h7 : C₀ ^ 2 / a ^ 2 * (a ^ 2 / C₀ ^ 2) = 1 := by field_simp
  calc ∑ t ∈ Finset.range n, ((J t).card : ℝ)
      = C₀ ^ 2 / a ^ 2 * (a ^ 2 / C₀ ^ 2 * ∑ t ∈ Finset.range n, ((J t).card : ℝ)) := by
        rw [← mul_assoc, h7, one_mul]
    _ ≤ C₀ ^ 2 / a ^ 2 * P.card := mul_le_mul_of_nonneg_left this (by positivity)

end MultilinearJumps

end
