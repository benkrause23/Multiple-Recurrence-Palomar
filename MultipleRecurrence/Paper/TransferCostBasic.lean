module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Interval
public import MultipleRecurrence.Paper.TransferDefs
public import MultipleRecurrence.Paper.AvoidTruncation

/-! # Proposition `transfer`: basic facts about entry lists

The site condition as a sum over `Fin L.length`, the point sum `∑_a w_a f(x_a) ≤ ∑_{y ∈ A} f(y)`,
and the cardinality of a dyadic root. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCost

theorem card_root (s : ℤ) (e : ℕ) : (Finset.Icc s (s + 2 ^ e - 1)).card = 2 ^ e := by
  rw [Int.card_Icc]
  have : s + 2 ^ e - 1 + 1 - s = ((2 ^ e : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

theorem site_fin {A : Finset ℤ} {L : List Paper.Entry} (hsite : Paper.SiteCondition A L) :
    ∀ y ∈ A, ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].center = y),
      L[a].weight ≤ 1 := by
  intro y hy
  have h := hsite y hy
  rw [AvoidTrunc.list_sum_filter] at h
  calc ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].center = y), L[a].weight
      = ∑ a : Fin L.length, (fun e : Paper.Entry =>
          if decide (e.center = y) = true then e.weight else 0) L[a] := by
        rw [Finset.sum_filter]; simp
    _ = _ := Fin.sum_univ_fun_getElem L (fun e : Paper.Entry =>
          if decide (e.center = y) = true then e.weight else 0)
    _ ≤ 1 := h

/-- The site condition turns entry sums into point sums. -/
theorem point_sum_le {A : Finset ℤ} {L : List Paper.Entry} (hsite : Paper.SiteCondition A L)
    (hx : ∀ a : Fin L.length, L[a].center ∈ A)
    (f : ℤ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ a : Fin L.length, L[a].weight * f L[a].center ≤ ∑ y ∈ A, f y := by
  classical
  calc ∑ a : Fin L.length, L[a].weight * f L[a].center
      = ∑ y ∈ A, ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].center = y),
          L[a].weight * f L[a].center :=
        (Finset.sum_fiberwise_of_maps_to (fun a _ => hx a)
          (fun a => L[a].weight * f L[a].center)).symm
    _ = ∑ y ∈ A, (∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].center = y),
          L[a].weight) * f y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
    _ ≤ ∑ y ∈ A, 1 * f y :=
        Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_right (site_fin hsite y hy) (hf y)
    _ = ∑ y ∈ A, f y := by simp

end TransferCost

end MultilinearJumps

end
