module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1, Step 3: the weight of entries grouped at bad groups
By the site condition (2.1), the total weight of the entries whose centers lie in a set `U` is at
most `|U|`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

namespace OneIncModel

/-- Sum over a list, split by center. -/
lemma sum_split (S : Finset ℤ) (f : Paper.Entry → ℝ) (L : List Paper.Entry)
    (h : ∀ a ∈ L, a.center ∈ S) :
    (L.map f).sum = ∑ x ∈ S, ((L.filter fun a => decide (a.center = x)).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hx := h a List.mem_cons_self
    have : ∀ x ∈ S, (((a :: L).filter fun a => decide (a.center = x)).map f).sum =
        (if a.center = x then f a else 0) +
          ((L.filter fun a => decide (a.center = x)).map f).sum := by
      intro x _
      by_cases hax : a.center = x <;> simp [hax]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← ih']
    simp [hx]

/-- Restricting a nonnegative-weight sum to a subset of entries decreases it. -/
lemma filter_sum_le' (q : Paper.Entry → Prop) [DecidablePred q] (x : ℤ) (L : List Paper.Entry)
    (hw : ∀ a ∈ L, 0 ≤ a.weight) :
    (((L.filter fun a => decide (q a)).filter fun a => decide (a.center = x)).map
        Paper.Entry.weight).sum ≤
      ((L.filter fun a => decide (a.center = x)).map Paper.Entry.weight).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have ha := hw a List.mem_cons_self
    by_cases h1 : q a <;> by_cases h2 : a.center = x <;>
      simp only [List.filter_cons, h1, h2, decide_true, decide_false, ite_true, ite_false,
        List.map_cons, List.sum_cons, Bool.false_eq_true] <;> linarith

/-- The weight of the entries whose centers lie in `U` is at most `|U|`. -/
theorem weight_le_card {P : Finset ℤ} (L : List Paper.Entry) (hsite : Paper.SiteCondition P L)
    (hc : ∀ a ∈ L, a.center ∈ P) (hw : ∀ a ∈ L, 0 ≤ a.weight)
    (q : Paper.Entry → Prop) [DecidablePred q] (U : Finset ℤ)
    (hq : ∀ a ∈ L, q a → a.center ∈ U) :
    ((L.filter fun a => decide (q a)).map Paper.Entry.weight).sum ≤ U.card := by
  classical
  rw [sum_split P _ _ (fun a ha => hc a (List.mem_of_mem_filter ha))]
  calc _ ≤ ∑ x ∈ P, (if x ∈ U then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun x hx => ?_
        by_cases hxU : x ∈ U
        · simp only [hxU, ↓reduceIte]
          exact le_trans (filter_sum_le' q x L hw) (hsite x hx)
        · simp only [hxU, ↓reduceIte]
          have : ((L.filter fun a => decide (q a)).filter fun a => decide (a.center = x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha hcx
            have hh := List.mem_filter.1 ha
            have h1 : q a := by simpa using hh.2
            have hcx' : a.center = x := by simpa using hcx
            exact hxU (hcx' ▸ hq a hh.1 h1)
          rw [this]; simp
    _ ≤ U.card := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_card (fun y hy => (Finset.mem_filter.1 hy).2)

end OneIncModel

end MultilinearJumps

end
