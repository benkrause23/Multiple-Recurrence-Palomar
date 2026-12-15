module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1: groups with a large majorant
(C7) Chebyshev counting: a group whose majorant has a large normalized `100 m`-norm has a large
`r`-th moment, so such groups have small total size. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncNum

/-- `K < ‖F‖_{s,A}` forces `K^r |A| ≤ ∑_A |F|^r` for `s ≤ r` (power mean + Chebyshev). -/
private lemma cheb {A : Finset ℤ} {F : ℤ → ℝ} {K s r : ℝ} (hK : 0 < K) (hs : 0 < s)
    (hsr : s ≤ r) (h : K < avgNorm A s F) :
    K ^ r * A.card ≤ ∑ y ∈ A, |F y| ^ r := by
  unfold avgNorm at h
  set M : ℝ := (A.card : ℝ)⁻¹ * ∑ x ∈ A, |F x| ^ s with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have h1 : K ^ s < M := by
    calc K ^ s < (M ^ (1 / s)) ^ s := Real.rpow_lt_rpow hK.le h hs
      _ = M := by rw [← Real.rpow_mul hM0, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hApos : 0 < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · exfalso
      have : M = 0 := by rw [hMdef]; simp [h0]
      have := Real.rpow_pos_of_pos hK s
      linarith
    · exact h0
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hApos
  have hp : 1 ≤ r / s := by rw [le_div_iff₀ hs]; linarith
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow A (fun _ => (A.card : ℝ)⁻¹)
    (fun y => |F y| ^ s) (fun _ _ => by positivity)
    (by simp [Finset.sum_const, hc.ne']) (fun _ _ => by positivity) hp
  have hMeq : ∑ y ∈ A, (A.card : ℝ)⁻¹ * |F y| ^ s = M := by rw [hMdef, Finset.mul_sum]
  rw [hMeq] at hJ
  have h2 : ∑ y ∈ A, (A.card : ℝ)⁻¹ * (|F y| ^ s) ^ (r / s) =
      (A.card : ℝ)⁻¹ * ∑ y ∈ A, |F y| ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs.ne']
  rw [h2] at hJ
  have h3 : K ^ r ≤ M ^ (r / s) := by
    calc K ^ r = (K ^ s) ^ (r / s) := by rw [← Real.rpow_mul hK.le, mul_div_cancel₀ _ hs.ne']
      _ ≤ M ^ (r / s) := Real.rpow_le_rpow (by positivity) h1.le (by linarith)
  have h4 := h3.trans hJ
  calc K ^ r * A.card ≤ ((A.card : ℝ)⁻¹ * ∑ y ∈ A, |F y| ^ r) * A.card :=
        mul_le_mul_of_nonneg_right h4 hc.le
    _ = ∑ y ∈ A, |F y| ^ r := by field_simp

/-- `(x / K)^r = x^r / K^r` for `K > 0`, `r > 0` and arbitrary real `x`. -/
private lemma div_rpow_pos {K r : ℝ} (x : ℝ) (hK : 0 < K) (hr : 0 < r) :
    (x / K) ^ r = x ^ r / K ^ r := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hxK : x / K < 0 := div_neg_of_neg_of_pos hx hK
    rw [Real.rpow_def_of_neg hxK, Real.rpow_def_of_neg hx, Real.log_div hx.ne hK.ne',
      Real.rpow_def_of_pos hK]
    rw [sub_mul, Real.exp_sub]; ring
  · subst hx; simp [Real.zero_rpow hr.ne']
  · exact Real.div_rpow hx.le hK.le r

end OneIncNum

open OneIncNum in
/-- (C7) groups with a large majorant have small total size. -/
theorem large_majorant_size (Gs : Finset (Finset ℤ)) (Hm : Finset ℤ → Fin m → ℤ → ℝ)
    (K r : ℝ) (hr : 100 * (m : ℝ) ≤ r) (hK : 0 < K) (Bnd : Fin m → ℝ) (Pc : ℝ)
    (hnu2 : ∀ i, ∑ A ∈ Gs, ∑ y ∈ A, |Hm A i y| ^ r ≤ Bnd i ^ r * Pc) :
    ∑ A ∈ Gs.filter (fun A => ∃ i, K < avgNorm A (100 * (m : ℝ)) (Hm A i)), (A.card : ℝ) ≤
      ∑ i, (Bnd i / K) ^ r * Pc := by
  classical
  by_cases hm : m = 0
  · subst hm
    have : Gs.filter (fun A => ∃ i : Fin 0, K < avgNorm A (100 * ((0 : ℕ) : ℝ)) (Hm A i)) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun A _ => ?_
      rintro ⟨i, _⟩; exact i.elim0
    rw [this]; simp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hs : (0 : ℝ) < 100 * m := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le hs hr
  have hKr : 0 < K ^ r := Real.rpow_pos_of_pos hK r
  have hA : ∀ A ∈ Gs.filter (fun A => ∃ i, K < avgNorm A (100 * (m : ℝ)) (Hm A i)),
      (A.card : ℝ) ≤ ∑ i, (K ^ r)⁻¹ * ∑ y ∈ A, |Hm A i y| ^ r := by
    intro A hA
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hA).2
    have h := cheb hK hs hr hi
    have h2 : (A.card : ℝ) ≤ (K ^ r)⁻¹ * ∑ y ∈ A, |Hm A i y| ^ r := by
      rw [← div_eq_inv_mul, le_div_iff₀ hKr]; linarith
    refine h2.trans (Finset.single_le_sum (f := fun i => (K ^ r)⁻¹ * ∑ y ∈ A, |Hm A i y| ^ r)
      (fun j _ => by positivity) (Finset.mem_univ i))
  calc _ ≤ ∑ A ∈ Gs.filter (fun A => ∃ i, K < avgNorm A (100 * (m : ℝ)) (Hm A i)),
        ∑ i, (K ^ r)⁻¹ * ∑ y ∈ A, |Hm A i y| ^ r := Finset.sum_le_sum hA
    _ ≤ ∑ A ∈ Gs, ∑ i, (K ^ r)⁻¹ * ∑ y ∈ A, |Hm A i y| ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    _ = ∑ i, (K ^ r)⁻¹ * ∑ A ∈ Gs, ∑ y ∈ A, |Hm A i y| ^ r := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i, (K ^ r)⁻¹ * (Bnd i ^ r * Pc) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnu2 i) (by positivity)
    _ = ∑ i, (Bnd i / K) ^ r * Pc := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_rpow_pos _ hK hr0]; field_simp

end MultilinearJumps

end
