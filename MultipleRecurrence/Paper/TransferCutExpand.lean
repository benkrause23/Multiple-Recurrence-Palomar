module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Sign.Defs
public import MultipleRecurrence.Paper.TransferDefs

/-! # Proposition `transfer`: expansion of the cut-off average

Multilinear expansion of `intAverage` of the cut-off sums into label products (T3). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCut

/-- Distribute a product of sums over label tuples that select a label in every slot. -/
theorem prod_sum_eq_sum_labelTuple {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    (F : (i : Fin m) → Ω i → ℝ) :
    ∏ i, ∑ u, F i u =
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple Ω => ∀ i, (τ i).isSome),
        ∏ i, (τ i).elim (1 : ℝ) (fun u => F i u) := by
  classical
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij' (fun p _ i => some (p i))
    (fun τ hτ i => (τ i).get ((Finset.mem_filter.mp hτ).2 i)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    simp
  · intro τ hτ
    simp
  · intro p _
    funext i
    simp
  · intro τ hτ
    funext i
    have := (Finset.mem_filter.mp hτ).2 i
    cases h : τ i with
    | none => simp [h] at this
    | some u => simp [h]
  · intro p _
    simp

end TransferCut

/-- (T3) sign expansion of an average of cut-off sums into label products. -/
theorem intAverage_expand {q Λ : ℝ} {κ : ℕ} (S : Summands m q Λ κ) (b : Fin m → ℤ) (N : ℕ)
    (x : ℤ) :
    Paper.intAverage b (fun i y => ∑ u, S.coef i u * (S.ψ i u y * S.cut y)) N x =
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome),
        (∏ i, (τ i).elim (1 : ℝ) (fun u => (SignType.sign (S.coef i u) : ℝ))) *
          labelProduct S.h b τ N x := by
  classical
  have key : ∀ y : Fin m → ℤ,
      ∏ i, ∑ u, S.coef i u * (S.ψ i u (y i) * S.cut (y i)) =
        ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome),
          (∏ i, (τ i).elim (1 : ℝ) (fun u => (SignType.sign (S.coef i u) : ℝ))) *
            ∏ i, (τ i).elim (1 : ℝ) (fun u => S.h i u (y i)) := by
    intro y
    rw [TransferCut.prod_sum_eq_sum_labelTuple]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases τ i with
    | none => simp
    | some u =>
      simp only [Option.elim]
      have : (SignType.sign (S.coef i u) : ℝ) * |S.coef i u| = S.coef i u := by
        rcases lt_trichotomy (S.coef i u) 0 with h | h | h
        · simp [h, abs_of_neg h]
        · simp [h]
        · simp [h, abs_of_pos h]
      unfold Summands.h
      linear_combination (-(S.ψ i u (y i) * S.cut (y i))) * this
  unfold Paper.intAverage labelProduct
  simp only [key, Finset.mul_sum, Finset.sum_comm (s := Finset.Icc 1 N)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

end MultilinearJumps

end
