module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1: the total cost
(C14) The total cost of a plan is at most `13 a₀ |P|`: deleted weight `≤ 6 a₀ |P|` plus the
movement cost `≤ 7 a₀ |P|`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncCost

/-- Sum over a zipped list with `List.ofFn` is the sum over the index type. -/
theorem zip_ofFn_sum {α β : Type} (L : List α) (f : Fin L.length → β) (g : β → α → ℝ) :
    ((L.zip (List.ofFn f)).map fun p => g p.2 p.1).sum = ∑ a : Fin L.length, g (f a) L[a] := by
  have h : L.zip (List.ofFn f) = List.ofFn fun a : Fin L.length => (L[a], f a) := by
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp
  rw [h, List.map_ofFn, List.sum_ofFn]
  rfl

end OneIncCost

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

open Classical in
/-- (C14) the total cost is at most `13 a₀ |P|`. -/
theorem total_cost_le (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p p' : ℝ)
    (pl : Plan S3 p p')
    (hmove : ∑ a, (if ∃ J, pl.fate a = Paper.Fate.moved J then (pl.fate a).cost b v L[a]
      else 0) ≤ 7 * a₀ * P.card) :
    Paper.totalCost b v L (List.ofFn pl.fate) ≤ 13 * a₀ * P.card := by
  unfold Paper.totalCost
  rw [OneIncCost.zip_ofFn_sum L pl.fate (fun f a => f.cost b v a)]
  have hpt : ∀ a : Fin L.length, (pl.fate a).cost b v L[a] =
      (if pl.fate a = Paper.Fate.deleted then L[a].weight else 0) +
        (if ∃ J, pl.fate a = Paper.Fate.moved J then (pl.fate a).cost b v L[a] else 0) := by
    intro a
    rcases h : pl.fate a with _ | _ | J
    · simp [Paper.Fate.cost]
    · simp [Paper.Fate.cost]
    · simp
  rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_add_distrib]
  have := pl.deleted_weight
  linarith

end MultilinearJumps

end
