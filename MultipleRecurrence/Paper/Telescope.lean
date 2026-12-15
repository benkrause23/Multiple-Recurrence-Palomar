module

public import MultipleRecurrence.Paper.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Telescoping the product from `v` to the models
Source Section 4, Step 2 (lines 433–434): replacing the factors in order, with the earlier factors
`g_j` divided by `B_j`, costs at most `∑ i, a i * ∏_{j<i} B j` in mean absolute error on every
tested set. Graph node `oneincrease#telescope-model`. -/

@[expose] public section

namespace MultilinearJumps

variable {m : ℕ}

namespace Telescope

/-- The product over `univ.erase i` splits into the factors below and above `i`. -/
private lemma prod_erase_split (f : Fin m → ℝ) (i : Fin m) :
    ∏ j ∈ Finset.univ.erase i, f j =
      (∏ j ∈ Finset.univ.filter (· < i), f j) * ∏ j ∈ Finset.univ.filter (i < ·), f j := by
  classical
  have h : Finset.univ.erase i =
      Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim (ne_of_lt) (ne_of_gt)⟩
  rw [h, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro j hj hj'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
  exact lt_asymm hj hj'

/-- The `i`-th telescoping term, pointwise. -/
private lemma term_eq (b : Fin m → ℤ) (v g : Fin m → ℤ → ℝ) (B : Fin m → ℝ)
    (hB : ∀ i, 1 ≤ B i) (i : Fin m) (y : ℤ) (n : ℕ) :
    (v i (y + b i * n) - g i (y + b i * n)) *
        (∏ j ∈ Finset.univ.filter (i < ·), v j (y + b j * n)) *
        ∏ j ∈ Finset.univ.filter (· < i), g j (y + b j * n) =
      (∏ j ∈ Finset.univ.filter (· < i), B j) *
        ((v i (y + b i * n) - g i (y + b i * n)) *
          ∏ j ∈ Finset.univ.erase i,
            (fun (j : Fin m) (z : ℤ) => if j < i then g j z / B j else v j z) j
              (y + b j * n)) := by
  have hBpos : 0 < ∏ j ∈ Finset.univ.filter (· < i), B j :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le one_pos (hB j)
  rw [prod_erase_split]
  have h1 : ∏ j ∈ Finset.univ.filter (· < i),
      (fun (j : Fin m) (z : ℤ) => if j < i then g j z / B j else v j z) j (y + b j * n) =
      (∏ j ∈ Finset.univ.filter (· < i), g j (y + b j * n)) /
        ∏ j ∈ Finset.univ.filter (· < i), B j := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  have h2 : ∏ j ∈ Finset.univ.filter (i < ·),
      (fun (j : Fin m) (z : ℤ) => if j < i then g j z / B j else v j z) j (y + b j * n) =
      ∏ j ∈ Finset.univ.filter (i < ·), v j (y + b j * n) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [not_lt.mpr hj.le]
  rw [h1, h2]
  field_simp

private lemma u_bound (v g : Fin m → ℤ → ℝ) (B : Fin m → ℝ) (hB : ∀ i, 1 ≤ B i)
    (hv : ∀ i y, |v i y| ≤ 1) (hg : ∀ i y, |g i y| ≤ B i) (i : Fin m) :
    ∀ j y, |(fun (j : Fin m) (z : ℤ) => if j < i then g j z / B j else v j z) j y| ≤ 1 := by
  intro j y
  by_cases h : j < i
  · simp only [h, ite_true]
    have hp : 0 < B j := lt_of_lt_of_le one_pos (hB j)
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact hg j y
  · simp only [h, ite_false]
    exact hv j y

end Telescope

open Classical in
theorem telescope_models (b : Fin m → ℤ) (F : Finset ℤ) (N : ℤ → ℕ) (v g : Fin m → ℤ → ℝ)
    (B a : Fin m → ℝ) (hB : ∀ i, 1 ≤ B i) (hv : ∀ i y, |v i y| ≤ 1) (hg : ∀ i y, |g i y| ≤ B i)
    (htest : ∀ (i : Fin m) (u : Fin m → ℤ → ℝ), (∀ j y, |u j y| ≤ 1) →
      (F.card : ℝ)⁻¹ * ∑ x ∈ F, |(N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
        (v i (x + b i * n) - g i (x + b i * n)) *
          ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)| ≤ a i) :
    (F.card : ℝ)⁻¹ * ∑ x ∈ F, |Paper.intAverage b v (N x) x - Paper.intAverage b g (N x) x| ≤
      ∑ i, a i * ∏ j ∈ Finset.univ.filter (· < i), B j := by
  set u : Fin m → Fin m → ℤ → ℝ :=
    fun i j z => if j < i then g j z / B j else v j z with hu
  -- pointwise telescoping
  have hpt : ∀ (x : ℤ) (n : ℕ), (∏ i, v i (x + b i * n)) - ∏ i, g i (x + b i * n) =
      ∑ i, (∏ j ∈ Finset.univ.filter (· < i), B j) *
        ((v i (x + b i * n) - g i (x + b i * n)) *
          ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n)) := by
    intro x n
    have h := Finset.prod_add_ordered' (Finset.univ : Finset (Fin m))
      (fun i => g i (x + b i * n)) (fun i => v i (x + b i * n) - g i (x + b i * n))
    simp only [add_sub_cancel] at h
    rw [h, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Telescope.term_eq b v g B hB i x n]
  have hP : ∀ i, 0 < ∏ j ∈ Finset.univ.filter (· < i), B j := fun i =>
    Finset.prod_pos fun j _ => lt_of_lt_of_le one_pos (hB j)
  have hdiff : ∀ x, Paper.intAverage b v (N x) x - Paper.intAverage b g (N x) x =
      ∑ i, (∏ j ∈ Finset.univ.filter (· < i), B j) *
        ((N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
          (v i (x + b i * n) - g i (x + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n)) := by
    intro x
    unfold Paper.intAverage
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun n _ => hpt x n, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring
  have hbound : ∀ i, (F.card : ℝ)⁻¹ * ∑ x ∈ F, |(∏ j ∈ Finset.univ.filter (· < i), B j) *
        ((N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
          (v i (x + b i * n) - g i (x + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n))| ≤
      a i * ∏ j ∈ Finset.univ.filter (· < i), B j := by
    intro i
    have h := htest i (u i) (Telescope.u_bound v g B hB hv hg i)
    rw [Finset.sum_congr rfl fun x _ => (by rw [abs_mul, abs_of_pos (hP i)] :
      |(∏ j ∈ Finset.univ.filter (· < i), B j) *
        ((N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
          (v i (x + b i * n) - g i (x + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n))| =
      (∏ j ∈ Finset.univ.filter (· < i), B j) *
        |(N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
          (v i (x + b i * n) - g i (x + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n)|), ← Finset.mul_sum]
    calc (F.card : ℝ)⁻¹ * ((∏ j ∈ Finset.univ.filter (· < i), B j) * ∑ x ∈ F,
          |(N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
          (v i (x + b i * n) - g i (x + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n)|)
        = (∏ j ∈ Finset.univ.filter (· < i), B j) * ((F.card : ℝ)⁻¹ * ∑ x ∈ F,
          |(N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
          (v i (x + b i * n) - g i (x + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n)|) := by ring
      _ ≤ (∏ j ∈ Finset.univ.filter (· < i), B j) * a i :=
          mul_le_mul_of_nonneg_left h (hP i).le
      _ = _ := mul_comm _ _
  calc (F.card : ℝ)⁻¹ * ∑ x ∈ F, |Paper.intAverage b v (N x) x - Paper.intAverage b g (N x) x|
      = (F.card : ℝ)⁻¹ * ∑ x ∈ F, |∑ i, (∏ j ∈ Finset.univ.filter (· < i), B j) *
        ((N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
          (v i (x + b i * n) - g i (x + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n))| := by
        simp_rw [hdiff]
    _ ≤ (F.card : ℝ)⁻¹ * ∑ x ∈ F, ∑ i, |(∏ j ∈ Finset.univ.filter (· < i), B j) *
        ((N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
          (v i (x + b i * n) - g i (x + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n))| := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∑ i, (F.card : ℝ)⁻¹ * ∑ x ∈ F, |(∏ j ∈ Finset.univ.filter (· < i), B j) *
        ((N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
          (v i (x + b i * n) - g i (x + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u i j (x + b j * n))| := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hbound i

end MultilinearJumps

end
