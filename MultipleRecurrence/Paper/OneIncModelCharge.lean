module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1, Step 3: the charging of updates to groups
Combinatorial bookkeeping for display (nu): the updates used in the groups containing a site are
charged to the updates of the slot, with the multiplicity of repeated updates (at most the list
length) and the multiplicity of groups (at most `T_* + 1`). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

namespace OneIncModel

/-- The sum over a list is at least the sum over its distinct elements, for nonnegative terms. -/
lemma toFinset_sum_le_list_sum {ι : Type*} [DecidableEq ι] (l : List ι) (f : ι → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  rw [Finset.sum_list_map_count]
  refine Finset.sum_le_sum fun x hx => ?_
  have h1 : 1 ≤ List.count x l := List.count_pos_iff.2 (List.mem_toFinset.1 hx)
  rw [nsmul_eq_mul]
  have : (1 : ℝ) ≤ (List.count x l : ℝ) := by exact_mod_cast h1
  nlinarith [hf x]

/-- The sum over a list with multiplicities is at most the length times the sum over its
distinct elements. -/
lemma list_sum_le_length_mul {ι : Type*} [DecidableEq ι] (l : List ι) (f : ι → ℝ)
    (hf : ∀ x, 0 ≤ f x) {T : ℝ} (hT : (l.length : ℝ) ≤ T) :
    (l.map f).sum ≤ T * ∑ x ∈ l.toFinset, f x := by
  rw [Finset.sum_list_map_count, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h1 : List.count x l ≤ l.length := List.count_le_length
  rw [nsmul_eq_mul]
  have : (List.count x l : ℝ) ≤ T := le_trans (by exact_mod_cast h1) hT
  exact mul_le_mul_of_nonneg_right this (hf x)

/-- Charging: the sum over all groups and all (repeated) updates used in them is at most
`T * Tm` times the sum over the distinct updates of their full intervals. -/
theorem charge {ι : Type*} [DecidableEq ι] (groups : Finset (Finset ℤ))
    (ups : Finset ℤ → List ι) (all : List ι) (J : ι → Finset ℤ) {T Tm : ℝ} (hT : 0 ≤ T)
    (hmem : ∀ A ∈ groups, ∀ U ∈ ups A, U ∈ all ∧ A ⊆ J U)
    (hlen : ∀ A ∈ groups, ((ups A).length : ℝ) ≤ T)
    (hmass : ∀ y, ((groups.filter fun A => y ∈ A).card : ℝ) ≤ Tm)
    (e : ι → ℤ → ℝ) (he : ∀ U y, 0 ≤ e U y) :
    ∑ A ∈ groups, ((ups A).map fun U => ∑ y ∈ A, e U y).sum ≤
      T * Tm * ∑ U ∈ all.toFinset, ∑ y ∈ J U, e U y := by
  have hf : ∀ A (U : ι), 0 ≤ ∑ y ∈ A, e U y := fun A U => Finset.sum_nonneg fun y _ => he U y
  -- step 1: one group
  have h1 : ∀ A ∈ groups, ((ups A).map fun U => ∑ y ∈ A, e U y).sum ≤
      T * ∑ U ∈ all.toFinset, (if U ∈ ups A then ∑ y ∈ A, e U y else 0) := by
    intro A hA
    refine (list_sum_le_length_mul (ups A) _ (hf A) (hlen A hA)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hT
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf A _)
    intro U hU
    rw [Finset.mem_filter]
    have := List.mem_toFinset.1 hU
    exact ⟨List.mem_toFinset.2 (hmem A hA U this).1, this⟩
  -- step 2: one update
  have h2 : ∀ U : ι, ∑ A ∈ groups, (if U ∈ ups A then ∑ y ∈ A, e U y else 0) ≤
      Tm * ∑ y ∈ J U, e U y := by
    intro U
    calc ∑ A ∈ groups, (if U ∈ ups A then ∑ y ∈ A, e U y else 0)
        ≤ ∑ A ∈ groups, ∑ y ∈ J U, (if y ∈ A then e U y else 0) := by
          refine Finset.sum_le_sum fun A hA => ?_
          by_cases hU : U ∈ ups A
          · have hsub := (hmem A hA U hU).2
            have : ∑ y ∈ J U, (if y ∈ A then e U y else 0) = ∑ y ∈ A, e U y := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
            simp only [hU, ↓reduceIte]
            exact this.ge
          · simp only [hU, ↓reduceIte]
            exact Finset.sum_nonneg fun y _ => by split_ifs <;> simp [he]
      _ = ∑ y ∈ J U, ∑ A ∈ groups, (if y ∈ A then e U y else 0) := Finset.sum_comm
      _ ≤ ∑ y ∈ J U, Tm * e U y := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right (hmass y) (he U y)) |>.trans_eq' rfl
      _ = Tm * ∑ y ∈ J U, e U y := by rw [Finset.mul_sum]
  calc ∑ A ∈ groups, ((ups A).map fun U => ∑ y ∈ A, e U y).sum
      ≤ ∑ A ∈ groups, T * ∑ U ∈ all.toFinset, (if U ∈ ups A then ∑ y ∈ A, e U y else 0) :=
        Finset.sum_le_sum h1
    _ = T * ∑ U ∈ all.toFinset, ∑ A ∈ groups, (if U ∈ ups A then ∑ y ∈ A, e U y else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ T * ∑ U ∈ all.toFinset, Tm * ∑ y ∈ J U, e U y :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ => h2 U) hT
    _ = T * Tm * ∑ U ∈ all.toFinset, ∑ y ∈ J U, e U y := by
        rw [← Finset.mul_sum, ← mul_assoc]

end OneIncModel

end MultilinearJumps

end
