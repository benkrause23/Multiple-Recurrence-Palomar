module

public import MultipleRecurrence.Paper.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Weight discarded at stopped branches (Lemma 4.1, Step 2)

The counting core of the stopping rule of `sources/Multilinear_Jumps_Standalone.tex`
(line 429): the total weight of the entries whose center lies in at least `T + 1` of the update
intervals is at most `∑ |I| / (T + 1)`. -/

@[expose] public section

namespace MultilinearJumps

namespace StoppedBranches

/-- Double counting: `∑_{y ∈ P} #{I ∈ U : y ∈ I} ≤ ∑_{I ∈ U} |I|`. -/
lemma sum_count_le (P : Finset ℤ) (U : List (Finset ℤ)) :
    ∑ y ∈ P, ((U.filter fun I ↦ decide (y ∈ I)).length : ℝ) ≤
      (U.map fun I ↦ (I.card : ℝ)).sum := by
  induction U with
  | nil => simp
  | cons I U ih =>
    have h1 : ∀ y, (((I :: U).filter fun J ↦ decide (y ∈ J)).length : ℝ) =
        (if y ∈ I then 1 else 0) + ((U.filter fun J ↦ decide (y ∈ J)).length : ℝ) := by
      intro y
      by_cases hy : y ∈ I
      · simp [hy]; ring
      · simp [hy]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    have h2 : ∑ y ∈ P, (if y ∈ I then (1 : ℝ) else 0) ≤ (I.card : ℝ) := by
      rw [Finset.sum_boole]
      exact_mod_cast Finset.card_le_card fun y hy ↦ (Finset.mem_filter.mp hy).2
    linarith

/-- Regrouping a list of entries by center. -/
lemma sum_group (Q : Finset ℤ) (F : List Paper.Entry) (h : ∀ a ∈ F, a.center ∈ Q) :
    (F.map Paper.Entry.weight).sum =
      ∑ y ∈ Q, ((F.filter fun a ↦ decide (a.center = y)).map Paper.Entry.weight).sum := by
  induction F with
  | nil => simp
  | cons a F ih =>
    have ha := h a (by simp)
    have ih' := ih fun b hb ↦ h b (by simp [hb])
    have h1 : ∀ y, (((a :: F).filter fun b ↦ decide (b.center = y)).map
        Paper.Entry.weight).sum =
        (if a.center = y then a.weight else 0) +
          ((F.filter fun b ↦ decide (b.center = y)).map Paper.Entry.weight).sum := by
      intro y
      by_cases hy : a.center = y
      · simp [hy]
      · simp [hy]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq (s := Q) (a := a.center)]
    simp [ha, ih']

end StoppedBranches

theorem stopped_branches_weight (P : Finset ℤ) (L : List Paper.Entry)
    (hsite : Paper.SiteCondition P L) (hcenters : ∀ a ∈ L, a.center ∈ P)
    (hw : ∀ a ∈ L, 0 ≤ a.weight) (U : List (Finset ℤ)) (T : ℕ) :
    ((L.filter fun a ↦ decide (T + 1 ≤ (U.filter fun I ↦ decide (a.center ∈ I)).length)).map
        Paper.Entry.weight).sum ≤ (U.map fun I ↦ (I.card : ℝ)).sum / (T + 1) := by
  set c : ℤ → ℕ := fun y ↦ (U.filter fun I ↦ decide (y ∈ I)).length with hc
  set Q : Finset ℤ := P.filter fun y ↦ T + 1 ≤ c y with hQ
  set F := L.filter fun a ↦ decide (T + 1 ≤ c a.center) with hF
  have hFQ : ∀ a ∈ F, a.center ∈ Q := by
    intro a ha
    rw [hF, List.mem_filter] at ha
    rw [hQ, Finset.mem_filter]
    exact ⟨hcenters a ha.1, by simpa using ha.2⟩
  rw [StoppedBranches.sum_group Q F hFQ]
  have h1 : ∀ y ∈ Q, ((F.filter fun a ↦ decide (a.center = y)).map
      Paper.Entry.weight).sum ≤ 1 := by
    intro y hy
    have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
    refine le_trans ?_ (hsite y hyP)
    have hsub : (F.filter fun a ↦ decide (a.center = y)).Sublist
        (L.filter fun a ↦ decide (a.center = y)) :=
      by rw [hF, List.filter_comm]; exact List.filter_sublist
    refine List.Sublist.sum_le_sum (hsub.map _) ?_
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hw a (List.mem_of_mem_filter ha)
  have h2 : ∑ y ∈ Q, ((F.filter fun a ↦ decide (a.center = y)).map
      Paper.Entry.weight).sum ≤ (Q.card : ℝ) := by
    calc _ ≤ ∑ y ∈ Q, (1 : ℝ) := Finset.sum_le_sum h1
      _ = _ := by simp
  have h3 : ((T : ℝ) + 1) * Q.card ≤ ∑ y ∈ P, (c y : ℝ) := by
    calc ((T : ℝ) + 1) * Q.card = ∑ y ∈ Q, ((T : ℝ) + 1) := by simp [mul_comm]
      _ ≤ ∑ y ∈ Q, (c y : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        have := (Finset.mem_filter.mp hy).2
        exact_mod_cast this
      _ ≤ ∑ y ∈ P, (c y : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ Nat.cast_nonneg _)
  have h4 := StoppedBranches.sum_count_le P U
  have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hT]
  nlinarith

end MultilinearJumps

end
