module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildDense
public import MultipleRecurrence.Paper.OneIncCostDest

/-! # Lemma 4.1, Steps 4-5: general summation lemmas for the discard accounting -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

theorem sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- Fibrewise bound for sums over `Fin n`. -/
theorem fiber_sum_le {n : ℕ} (w : Fin n → ℝ) (q : Fin n → Prop) [DecidablePred q]
    (f : Fin n → Finset ℤ)
    (S : Finset (Finset ℤ)) (β : Finset ℤ → ℝ) (hmaps : ∀ a, q a → f a ∈ S)
    (h : ∀ J ∈ S, ∑ a, (if q a ∧ f a = J then w a else 0) ≤ β J) :
    ∑ a, (if q a then w a else 0) ≤ ∑ J ∈ S, β J := by
  classical
  have hpt : ∀ a, (if q a then w a else 0) =
      ∑ J ∈ S, (if q a ∧ f a = J then w a else 0) := by
    intro a
    by_cases hq : q a
    · have : ∀ J ∈ S, (if q a ∧ f a = J then w a else 0) = if f a = J then w a else 0 := by
        intro J _
        simp [hq]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
      simp [hq, hmaps a hq]
    · simp [hq]
  calc ∑ a, (if q a then w a else 0)
      = ∑ a, ∑ J ∈ S, (if q a ∧ f a = J then w a else 0) :=
        Finset.sum_congr rfl fun a _ => hpt a
    _ = ∑ J ∈ S, ∑ a, (if q a ∧ f a = J then w a else 0) := Finset.sum_comm
    _ ≤ ∑ J ∈ S, β J := Finset.sum_le_sum h

theorem fin_sum_pred (L : List Paper.Entry) (c : Paper.Entry → Prop) [DecidablePred c] :
    ∑ a : Fin L.length, (if c L[a] then L[a].weight else 0) =
      ((L.filter fun e => decide (c e)).map Paper.Entry.weight).sum := by
  rw [OneIncCost.fin_sum_eq_list_sum L (fun e => if c e then e.weight else 0),
    SparseDiscard.filter_sum_eq]
  simp

theorem ite_le_sum7 {w : ℝ} (hw : 0 ≤ w) {p1 p2 p3 p4 p5 p6 p7 : Prop} [Decidable p1]
    [Decidable p2] [Decidable p3] [Decidable p4] [Decidable p5] [Decidable p6] [Decidable p7]
    (h : p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) :
    w ≤ (if p1 then w else 0) + (if p2 then w else 0) + (if p3 then w else 0) +
      (if p4 then w else 0) + (if p5 then w else 0) + (if p6 then w else 0) +
      (if p7 then w else 0) := by
  have n1 : 0 ≤ (if p1 then w else 0) := ite_nonneg hw le_rfl
  have n2 : 0 ≤ (if p2 then w else 0) := ite_nonneg hw le_rfl
  have n3 : 0 ≤ (if p3 then w else 0) := ite_nonneg hw le_rfl
  have n4 : 0 ≤ (if p4 then w else 0) := ite_nonneg hw le_rfl
  have n5 : 0 ≤ (if p5 then w else 0) := ite_nonneg hw le_rfl
  have n6 : 0 ≤ (if p6 then w else 0) := ite_nonneg hw le_rfl
  have n7 : 0 ≤ (if p7 then w else 0) := ite_nonneg hw le_rfl
  rcases h with h | h | h | h | h | h | h
  · have : (if p1 then w else 0) = w := by simp only [h, ↓reduceIte]
    linarith
  · have : (if p2 then w else 0) = w := by simp only [h, ↓reduceIte]
    linarith
  · have : (if p3 then w else 0) = w := by simp only [h, ↓reduceIte]
    linarith
  · have : (if p4 then w else 0) = w := by simp only [h, ↓reduceIte]
    linarith
  · have : (if p5 then w else 0) = w := by simp only [h, ↓reduceIte]
    linarith
  · have : (if p6 then w else 0) = w := by simp only [h, ↓reduceIte]
    linarith
  · have : (if p7 then w else 0) = w := by simp only [h, ↓reduceIte]
    linarith

end OneIncPlanBuild

end MultilinearJumps

end

