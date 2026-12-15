module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic

/-! # Nonnegative moments of the autocorrelation and the binomial lower bound

Appendix A, lemma `basecase`, step "two alternatives": the moments of the autocorrelation
`R_A` against `ν = m_S * m_S` are nonnegative, and a large `2j`-th moment forces a large
moment of `1 + R_A`. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace AutocorrelationMoments

open Nat in
lemma pow_le_choose_mul (m k : ℕ) : m ^ k ≤ (m * k).choose k := by
  have h1 : m ^ k * k ! ≤ (m * k).descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_range_add_one_eq_factorial,
      ← Finset.prod_range_reflect (fun i => i + 1) k]
    have : m ^ k = ∏ _j ∈ Finset.range k, m := by simp
    rw [this, ← Finset.prod_mul_distrib]
    gcongr with j hj
    have hj := Finset.mem_range.1 hj
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h3 : m * k = m * (k - j) + m * j := by rw [← Nat.mul_add]; congr 1; omega
      have h2 : j ≤ m * j := Nat.le_mul_of_pos_left j hm
      have h4 : k - 1 - j + 1 = k - j := by omega
      rw [h4]; omega
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (m * k) k
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_left (by rwa [mul_comm] at h1) (Nat.factorial_pos k)

lemma moment_term {G : Type u} [AddCommGroup G] [Fintype G] (A : G → ℝ) (k : ℕ) (s s' : G) :
    (∑ x, A (x + (s - s')) * A x) ^ k =
      ∑ y : Fin k → G, (∏ j, A (y j + s)) * ∏ j, A (y j + s') := by
  have h : ∑ x, A (x + (s - s')) * A x = ∑ y, A (y + s) * A (y + s') := by
    refine Fintype.sum_equiv (Equiv.subRight s') _ _ (fun x => ?_)
    simp only [Equiv.subRight_apply]
    congr 2 <;> abel
  rw [h, ← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

end AutocorrelationMoments

open AutocorrelationMoments

theorem autocorrelation_moments_nonneg {G : Type u} [AddCommGroup G] [Fintype G]
    (S : Finset G) (A : G → ℝ) (k : ℕ) :
    0 ≤ ∑ s ∈ S, ∑ s' ∈ S, (∑ x, A (x + (s - s')) * A x) ^ k := by
  simp_rw [moment_term]
  simp_rw [Finset.sum_comm (s := S) (t := (Finset.univ : Finset (Fin k → G)))]
  refine Finset.sum_nonneg (fun y _ => ?_)
  have : ∑ s ∈ S, ∑ s' ∈ S, (∏ j, A (y j + s)) * ∏ j, A (y j + s') =
      (∑ s ∈ S, ∏ j, A (y j + s)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [this]
  exact sq_nonneg _

theorem binomial_moment_lower {ι : Type u} (s : Finset ι) (w R : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmom : ∀ k : ℕ, 0 ≤ ∑ i ∈ s, w i * R i ^ k) {δ : ℝ} (hδ : 0 < δ) {j R₀ : ℕ} (hj : 1 ≤ j)
    (hR₀ : 32 / δ ^ 2 ≤ R₀) (hlarge : (δ ^ 2 / 8) ^ (2 * j) ≤ ∑ i ∈ s, w i * R i ^ (2 * j)) :
    (4 : ℝ) ^ (2 * j) ≤ ∑ i ∈ s, w i * (1 + R i) ^ (2 * R₀ * j) := by
  have _ := hw
  have _ := hj
  set n := 2 * R₀ * j with hn
  have hexp : ∑ i ∈ s, w i * (1 + R i) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ∑ i ∈ s, w i * R i ^ k := by
    have h1 : ∀ i, w i * (1 + R i) ^ n =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (w i * R i ^ k) := by
      intro i
      rw [add_comm, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [one_pow, mul_one]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  have hR0pos : 0 < (R₀ : ℝ) := lt_of_lt_of_le (by positivity) hR₀
  have hR0 : 1 ≤ R₀ := by exact_mod_cast hR0pos
  have hle : 2 * j ≤ n + 1 - 1 := by rw [hn]; simp only [Nat.add_sub_cancel]; nlinarith
  have hmem : 2 * j ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range]; omega
  have hsingle := Finset.single_le_sum (f := fun k : ℕ =>
      (n.choose k : ℝ) * ∑ i ∈ s, w i * R i ^ k)
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hmom k)) hmem
  rw [hexp]
  refine le_trans ?_ hsingle
  have hch : (R₀ : ℝ) ^ (2 * j) ≤ (n.choose (2 * j) : ℝ) := by
    have : n = R₀ * (2 * j) := by rw [hn]; ring
    rw [this]
    exact_mod_cast pow_le_choose_mul R₀ (2 * j)
  have h4 : (4 : ℝ) ≤ R₀ * (δ ^ 2 / 8) := by
    have hδ2 : 0 < δ ^ 2 := by positivity
    rw [div_le_iff₀ hδ2] at hR₀
    nlinarith
  calc (4 : ℝ) ^ (2 * j) ≤ (R₀ * (δ ^ 2 / 8)) ^ (2 * j) := pow_le_pow_left₀ (by norm_num) h4 _
    _ = (R₀ : ℝ) ^ (2 * j) * (δ ^ 2 / 8) ^ (2 * j) := mul_pow _ _ _
    _ ≤ (n.choose (2 * j) : ℝ) * ∑ i ∈ s, w i * R i ^ (2 * j) := by
      gcongr

end MultilinearJumps

end
