module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildOrder

/-! # Lemma 4.1, Steps 4-5: the fates of the plan

Dense entries are kept; a surviving sparse entry is moved to its destination when the collection of
entries of its group with the same destination is heavy enough; everything else is deleted. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

open Classical in
/-- The weight of the movable entries of the group of `a` with the same destination. -/
noncomputable def keyW (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p' : ℝ) (R₀ : ℕ)
    (a : Fin L.length) : ℝ :=
  ∑ a' : Fin L.length, if (Movable S3 R₀ L[a'] ∧ S3.co.grp L[a'].host = S3.co.grp L[a].host ∧
    dest S3 p' L[a'] = dest S3 p' L[a]) then L[a'].weight else 0

open Classical in
/-- The threshold for a collection with destination `J`. -/
noncomputable def thr (p p' : ℝ) (L : List Paper.Entry) (J : Finset ℤ) : ℝ :=
  if Real.exp (-p') ≤ density L J then Real.exp (-p) * J.card else Real.exp (-p') * J.card

open Classical in
/-- The fates. -/
noncomputable def planFate (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p p' : ℝ) (R₀ : ℕ)
    (a : Fin L.length) : Paper.Fate :=
  if Real.exp (-p') ≤ density L L[a].host then Paper.Fate.kept
  else if Movable S3 R₀ L[a] ∧ thr p p' L (dest S3 p' L[a]) ≤ keyW S3 p' R₀ a then
    Paper.Fate.moved (dest S3 p' L[a])
  else Paper.Fate.deleted

theorem planFate_cases (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p p' : ℝ) (R₀ : ℕ)
    (a : Fin L.length) :
    (Real.exp (-p') ≤ density L L[a].host ∧ planFate S3 p p' R₀ a = Paper.Fate.kept) ∨
    (¬ Real.exp (-p') ≤ density L L[a].host ∧ Movable S3 R₀ L[a] ∧
      thr p p' L (dest S3 p' L[a]) ≤ keyW S3 p' R₀ a ∧
      planFate S3 p p' R₀ a = Paper.Fate.moved (dest S3 p' L[a])) ∨
    (¬ Real.exp (-p') ≤ density L L[a].host ∧
      ¬ (Movable S3 R₀ L[a] ∧ thr p p' L (dest S3 p' L[a]) ≤ keyW S3 p' R₀ a) ∧
      planFate S3 p p' R₀ a = Paper.Fate.deleted) := by
  by_cases h1 : Real.exp (-p') ≤ density L L[a].host
  · left; exact ⟨h1, by unfold planFate; simp only [h1, ↓reduceIte]⟩
  · by_cases h2 : Movable S3 R₀ L[a] ∧ thr p p' L (dest S3 p' L[a]) ≤ keyW S3 p' R₀ a
    · right; left
      exact ⟨h1, h2.1, h2.2, by unfold planFate; simp only [h1, h2, and_self, ↓reduceIte]⟩
    · right; right; exact ⟨h1, h2, by unfold planFate; simp only [h1, h2, ↓reduceIte]⟩

theorem admissible_maxLen (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0) (hC₀ : 0 ≤ C₀) {J : Finset ℤ}
    (hJ : ∃ l h : ℤ, J = Finset.Icc l h) {x : ℤ} {N : ℕ} (hadm : Paper.Admissible b C₀ J x N) :
    Paper.Admissible b C₀ J x (Paper.maxLen b J x) := by
  have hi0 : Fin m := ⟨0, hm⟩
  have hNT : N ≤ J.card := OneIncCost.admissible_le_card hJ hadm hi0 (hb0 hi0)
  have hP : ∀ i, x + b i * (N : ℤ) ∈ J := hadm.2.2.1
  have hmax1 : N ≤ Paper.maxLen b J x := by
    unfold Paper.maxLen
    exact Nat.le_findGreatest hNT (fun i => hP i)
  have hspec : ∀ i, x + b i * (Paper.maxLen b J x : ℕ) ∈ J := by
    have := Nat.findGreatest_spec (P := fun n : ℕ => ∀ i, x + b i * n ∈ J) (m := N)
      (n := J.card) hNT (fun i => hP i)
    exact this
  refine ⟨by have := hadm.1; omega, hadm.2.1, hspec, ?_⟩
  calc (J.card : ℝ) ≤ C₀ * N := hadm.2.2.2
    _ ≤ C₀ * (Paper.maxLen b J x : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hmax1) hC₀

theorem planFate_allowed (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0) (h8 : 8 * (Paper.bStar b : ℝ) ≤ C₀)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p p' : ℝ) (R₀ : ℕ) (a : Fin L.length) :
    (planFate S3 p p' R₀ a).IsAllowed b C₀ P L[a] := by
  have hC₀ : 0 ≤ C₀ := le_trans (by positivity) h8
  have hmem : L[a] ∈ L := List.getElem_mem a.2
  rcases planFate_cases S3 p p' R₀ a with ⟨-, h⟩ | ⟨-, hmv, -, h⟩ | ⟨-, -, h⟩
  · rw [h]; trivial
  · rw [h]
    refine ⟨?_, host_sub_dest S3 hL p' hmem hmv, ?_⟩
    · exact (Subdivision.mem_dyadicGrid.1 (dest_mem_grid S3 hP hL p' hmem hmv)).2
    · have hgrid := dest_mem_grid S3 hP hL p' hmem hmv
      have hJ : ∃ l h : ℤ, dest S3 p' L[a] = Finset.Icc l h := by
        obtain ⟨l, t, h⟩ := OneIncDyadic.exists_Icc_of_mem_dyadicGrid hgrid
        exact ⟨l, _, h⟩
      unfold dest
      rcases destK_cases p' L L[a].center L[a].host (propJ S3 L[a]) with
        h1 | ⟨e'', he'', hc'', -, hh''⟩
      · rw [h1]
        obtain ⟨hJg, -, -, -, hmid⟩ := propJ_facts S3 hL hmem hmv
        exact (proposal_admissible hm b hb0 C₀ h8 _ _ _ hJg hmid L[a].center
          (hL _ hmem).2.2.1.2.1 L[a].len (hL _ hmem).2.2.1).2
      · have hadm := (hL e'' he'').2.2.1
        rw [← hh'']
        rw [← hc'']
        refine admissible_maxLen hm hb0 hC₀ ?_ hadm
        obtain ⟨l, t, h⟩ := OneIncDyadic.exists_Icc_of_mem_dyadicGrid (host_mem_grid hL he'')
        exact ⟨l, _, h⟩
  · rw [h]; trivial

end OneIncPlanBuild

end MultilinearJumps

end

