module

public import Mathlib.Data.ZMod.Basic
public import MultipleRecurrence.Analysis.Elementary
public import MultipleRecurrence.Basic.Norms

/-! # Normalized norm estimates for Proposition `adj`
Finite sums, restriction from the cycle to an embedded interval, and the passage from an `L^1`
bound with a pointwise bound to an `L^w` bound. -/

@[expose] public section

namespace MultilinearJumps

namespace AdjProof

lemma avgNorm_nonneg' {α : Type*} (E : Finset α) (s : ℝ) (F : α → ℝ) : 0 ≤ avgNorm E s F :=
  Real.rpow_nonneg (Elementary.avgNorm_nonneg_aux E F) _

lemma avgNorm_zero' {α : Type*} (E : Finset α) {s : ℝ} (hs : 0 < s) :
    avgNorm E s (fun _ => (0 : ℝ)) = 0 := by
  unfold avgNorm
  simp [Real.zero_rpow hs.ne', Real.zero_rpow (inv_ne_zero hs.ne')]

lemma avgNorm_sum_le {α ι : Type*} (E : Finset α) {s : ℝ} (hs : 1 ≤ s) (S : Finset ι)
    (F : ι → α → ℝ) :
    avgNorm E s (fun x => ∑ i ∈ S, F i x) ≤ ∑ i ∈ S, avgNorm E s (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avgNorm_zero' E (zero_lt_one.trans_le hs)]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (Elementary.avgNorm_add_le E hs _ _).trans (add_le_add_right ih _)

lemma avgNorm_mono' {α : Type*} (E : Finset α) {s : ℝ} (hs : 0 < s) {f g : α → ℝ}
    (h : ∀ x ∈ E, |f x| ≤ |g x|) : avgNorm E s f ≤ avgNorm E s g := by
  unfold avgNorm
  refine Real.rpow_le_rpow (Elementary.avgNorm_nonneg_aux E f) ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) (by positivity)
  exact Real.rpow_le_rpow (abs_nonneg _) (h x hx) hs.le

lemma avgNorm_comp_le {n : ℕ} [NeZero n] (I : Finset ℤ) (e : ℤ → ZMod n) (he : Set.InjOn e I)
    (hn : (n : ℝ) ≤ 2 * I.card) {s : ℝ} (hs : 1 ≤ s) (F : ZMod n → ℝ) :
    avgNorm I s (fun y => F (e y)) ≤ 2 * avgNorm Finset.univ s F := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hA := Elementary.avgNorm_nonneg_aux (Finset.univ : Finset (ZMod n)) (s := s) F
  have hApow : (avgNorm Finset.univ s F) ^ s =
      ((Finset.univ : Finset (ZMod n)).card : ℝ)⁻¹ * ∑ x, |F x| ^ s := by
    unfold avgNorm
    rw [← Real.rpow_mul hA, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hcardU : ((Finset.univ : Finset (ZMod n)).card : ℝ) = n := by simp [ZMod.card]
  rw [hcardU] at hApow
  have hA0 := avgNorm_nonneg' (Finset.univ : Finset (ZMod n)) s F
  refine Elementary.avgNorm_le_of I hs0 (by positivity) _ ?_
  rw [Real.mul_rpow (by norm_num) (avgNorm_nonneg' _ _ _), hApow]
  have h2 : (2 : ℝ) ≤ 2 ^ s := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  have hsum : ∑ y ∈ I, |F (e y)| ^ s ≤ ∑ x, |F x| ^ s := by
    rw [← Finset.sum_image (f := fun z => |F z| ^ s) he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hI : (0 : ℝ) < I.card := by
    by_contra hc
    have h0 : (I.card : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [h0] at hn
    linarith
  have hinv : (I.card : ℝ)⁻¹ ≤ 2 * (n : ℝ)⁻¹ := by
    rw [inv_le_comm₀ hI (by positivity), mul_inv, inv_inv]
    · linarith
  have hS : 0 ≤ ∑ x, |F x| ^ s := Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  calc (I.card : ℝ)⁻¹ * ∑ y ∈ I, |F (e y)| ^ s
      ≤ (2 * (n : ℝ)⁻¹) * ∑ x, |F x| ^ s :=
        mul_le_mul hinv hsum (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
          (by positivity)
    _ = 2 * ((n : ℝ)⁻¹ * ∑ x, |F x| ^ s) := by ring
    _ ≤ 2 ^ s * ((n : ℝ)⁻¹ * ∑ x, |F x| ^ s) := by
        have : 0 ≤ (n : ℝ)⁻¹ * ∑ x, |F x| ^ s := by positivity
        exact mul_le_mul_of_nonneg_right h2 this


lemma avgNorm_congr' {α : Type*} (E : Finset α) (s : ℝ) {f g : α → ℝ} (h : ∀ x ∈ E, f x = g x) :
    avgNorm E s f = avgNorm E s g := by
  unfold avgNorm
  congr 2
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx]

/-- An `L^1` bound together with a pointwise bound gives an `L^w` bound. -/
lemma avgNorm_le_of_l1 (I : Finset ℤ) (e : ℤ → ℝ) {C₀ Hr ρ w : ℝ} {M0 : ℕ}
    (hw1 : 1 < w) (hw2 : w < 2) (hC₀ : 1 ≤ C₀) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hM0 : 0 < M0)
    (hcard : (I.card : ℝ) = Hr) (hHr : 0 < Hr)
    (hpt : ∀ y ∈ I, |e y| ≤ C₀) (hsum : ∑ y ∈ I, |e y| ≤ C₀ * (8 * Hr / M0 + 2))
    (hM : 64 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ M0) (hH : 16 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ Hr) :
    avgNorm I w e ≤ ρ / 2 := by
  have hw0 : 0 < w := by linarith
  have hMr : (0 : ℝ) < M0 := by exact_mod_cast hM0
  refine Elementary.avgNorm_le_of I hw0 (by positivity) e ?_
  have h1 : ∀ y ∈ I, |e y| ^ w ≤ C₀ ^ (w - 1) * |e y| := by
    intro y hy
    have : |e y| ^ w = |e y| ^ (w - 1) * |e y| := by
      rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith)]
      congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hpt y hy) (by linarith))
      (abs_nonneg _)
  have h2 : ∑ y ∈ I, |e y| ^ w ≤ C₀ ^ w * (8 * Hr / M0 + 2) := by
    calc ∑ y ∈ I, |e y| ^ w ≤ ∑ y ∈ I, C₀ ^ (w - 1) * |e y| := Finset.sum_le_sum h1
      _ = C₀ ^ (w - 1) * ∑ y ∈ I, |e y| := by rw [Finset.mul_sum]
      _ ≤ C₀ ^ (w - 1) * (C₀ * (8 * Hr / M0 + 2)) :=
          mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by linarith) _)
      _ = C₀ ^ w * (8 * Hr / M0 + 2) := by
          rw [← mul_assoc, ← Real.rpow_add_one' (by linarith) (by linarith)]
          congr 2; ring
  rw [hcard]
  have h3 : Hr⁻¹ * ∑ y ∈ I, |e y| ^ w ≤ C₀ ^ w * (8 / M0 + 2 / Hr) := by
    calc Hr⁻¹ * ∑ y ∈ I, |e y| ^ w ≤ Hr⁻¹ * (C₀ ^ w * (8 * Hr / M0 + 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C₀ ^ w * (8 / M0 + 2 / Hr) := by field_simp
  refine h3.trans ?_
  have hρ2 : (0 : ℝ) < ρ⁻¹ ^ 2 := by positivity
  have h4 : 8 / (M0 : ℝ) ≤ ρ ^ 2 / (8 * C₀ ^ 2) := by
    rw [div_le_div_iff₀ hMr (by positivity)]
    have : 64 * C₀ ^ 2 * ρ⁻¹ ^ 2 * ρ ^ 2 = 64 * C₀ ^ 2 := by field_simp
    nlinarith [sq_nonneg ρ]
  have h5 : 2 / Hr ≤ ρ ^ 2 / (8 * C₀ ^ 2) := by
    rw [div_le_div_iff₀ hHr (by positivity)]
    have : 16 * C₀ ^ 2 * ρ⁻¹ ^ 2 * ρ ^ 2 = 16 * C₀ ^ 2 := by field_simp
    nlinarith [sq_nonneg ρ]
  have h6 : C₀ ^ w ≤ C₀ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC₀ hw2.le
  have h7 : (ρ / 2) ^ (2 : ℝ) ≤ (ρ / 2) ^ w :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hw2.le
  have h8 : C₀ ^ w * (8 / M0 + 2 / Hr) ≤ C₀ ^ (2 : ℝ) * (ρ ^ 2 / (4 * C₀ ^ 2)) := by
    refine mul_le_mul h6 ?_ (by positivity) (by positivity)
    have : ρ ^ 2 / (4 * C₀ ^ 2) = ρ ^ 2 / (8 * C₀ ^ 2) + ρ ^ 2 / (8 * C₀ ^ 2) := by ring
    rw [this]; linarith
  refine h8.trans ?_
  have h9 : C₀ ^ (2 : ℝ) * (ρ ^ 2 / (4 * C₀ ^ 2)) = (ρ / 2) ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.rpow_two]
    field_simp
    ring
  rw [h9]; exact h7

end AdjProof

end MultilinearJumps

end
