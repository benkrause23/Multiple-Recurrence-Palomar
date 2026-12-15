module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncreaseDefs
public import MultipleRecurrence.Paper.OneIncDyadic
public import MultipleRecurrence.Paper.OneIncCostBasic

/-! # Lemma 4.1, Steps 4-5: destinations of the plan (C12)

The destination of a surviving sparse entry: the smallest chain interval whose middle half contains
its host (`candJ`, `argminCard`), truncated to the smallest dense host at its center lying between
the host and that interval (`candK`, `destK`). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

open Classical in
/-- Candidate proposals: dyadic chain intervals of `B` in whose middle half `I` lies. -/
noncomputable def candJ (A B I : Finset ℤ) : Finset (Finset ℤ) :=
  (dyadicGrid A).filter fun J => I ⊆ J ∧ J ⊆ B ∧ OnChain B J ∧ InMiddleHalf J I

open Classical in
/-- A member of minimal cardinality (the smallest member of a chain). -/
noncomputable def argminCard (S : Finset (Finset ℤ)) : Finset ℤ :=
  if h : S.Nonempty then (S.exists_min_image Finset.card h).choose else ∅

theorem argminCard_mem {S : Finset (Finset ℤ)} (h : S.Nonempty) : argminCard S ∈ S := by
  unfold argminCard
  simp only [h, ↓reduceDIte]
  exact (S.exists_min_image Finset.card h).choose_spec.1

theorem argminCard_le {S : Finset (Finset ℤ)} {D : Finset ℤ} (hD : D ∈ S) :
    (argminCard S).card ≤ D.card := by
  have h : S.Nonempty := ⟨D, hD⟩
  unfold argminCard
  simp only [h, ↓reduceDIte]
  exact (S.exists_min_image Finset.card h).choose_spec.2 D hD

theorem argminCard_subset {A : Finset ℤ} (hA : Paper.IsDyadicRoot A) {S : Finset (Finset ℤ)}
    {I : Finset ℤ} (hI : I.Nonempty) (hS : ∀ D ∈ S, D ∈ dyadicGrid A ∧ I ⊆ D) {D : Finset ℤ}
    (hD : D ∈ S) : argminCard S ⊆ D := by
  have hm := argminCard_mem ⟨D, hD⟩
  rcases dyadic_nested_or_disjoint A hA (hS _ hm).1 (hS _ hD).1 with h | h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (argminCard_le hD)).symm.subset
  · exfalso
    obtain ⟨x, hx⟩ := hI
    exact Finset.disjoint_left.1 h ((hS _ hm).2 hx) ((hS _ hD).2 hx)

theorem mem_candJ {A B I J : Finset ℤ} :
    J ∈ candJ A B I ↔ J ∈ dyadicGrid A ∧ I ⊆ J ∧ J ⊆ B ∧ OnChain B J ∧ InMiddleHalf J I := by
  simp [candJ]

theorem candJ_nonempty {A B I : Finset ℤ} (hB : B ∈ dyadicGrid A) (hI : I ∈ dyadicGrid A)
    (hIB : I ⊆ B) (hnot : ¬ OnChain B I) : (candJ A B I).Nonempty := by
  obtain ⟨J, hJ, -⟩ := proposal_unique_exists A B I hB hI hIB hnot
  exact ⟨J, mem_candJ.2 ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hJ.2.2.2.2.1⟩⟩

theorem argminJ_spec {A B I : Finset ℤ} (hA : Paper.IsDyadicRoot A) (hB : B ∈ dyadicGrid A)
    (hI : I ∈ dyadicGrid A) (hIB : I ⊆ B) (hnot : ¬ OnChain B I) (hne : I.Nonempty) :
    argminCard (candJ A B I) ∈ candJ A B I ∧
      ∀ J' ∈ candJ A B I, argminCard (candJ A B I) ⊆ J' :=
  ⟨argminCard_mem (candJ_nonempty hB hI hIB hnot), fun _ hJ' =>
    argminCard_subset hA hne (fun _ hD => ⟨(mem_candJ.1 hD).1, (mem_candJ.1 hD).2.1⟩) hJ'⟩

open Classical in
/-- Dense hosts at the center `x` between `I` and `J`. -/
noncomputable def candK (p' : ℝ) (L : List Paper.Entry) (x : ℤ) (I J : Finset ℤ) :
    Finset (Finset ℤ) :=
  ((L.filter fun e => decide (e.center = x ∧ Real.exp (-p') ≤ density L e.host)).map
    Paper.Entry.host).toFinset.filter fun D => I ⊆ D ∧ D ⊆ J

theorem mem_candK {p' : ℝ} {L : List Paper.Entry} {x : ℤ} {I J D : Finset ℤ} :
    D ∈ candK p' L x I J ↔
      (∃ e ∈ L, e.center = x ∧ Real.exp (-p') ≤ density L e.host ∧ e.host = D) ∧
        I ⊆ D ∧ D ⊆ J := by
  unfold candK
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e, ⟨he, h1, h2⟩, rfl⟩, h3⟩
    exact ⟨⟨e, he, h1, h2, rfl⟩, h3⟩
  · rintro ⟨⟨e, he, h1, h2, rfl⟩, h3⟩
    exact ⟨⟨e, ⟨he, h1, h2⟩, rfl⟩, h3⟩

open Classical in
/-- The destination: the smallest dense host at the center between `I` and `J` if there is one,
else `J`. -/
noncomputable def destK (p' : ℝ) (L : List Paper.Entry) (x : ℤ) (I J : Finset ℤ) : Finset ℤ :=
  if (candK p' L x I J).Nonempty then argminCard (candK p' L x I J) else J

theorem destK_sub (p' : ℝ) (L : List Paper.Entry) (x : ℤ) (I J : Finset ℤ) :
    destK p' L x I J ⊆ J := by
  unfold destK
  split_ifs with h
  · exact (mem_candK.1 (argminCard_mem h)).2.2
  · exact subset_rfl

theorem sub_destK (p' : ℝ) (L : List Paper.Entry) (x : ℤ) (I J : Finset ℤ) (h : I ⊆ J) :
    I ⊆ destK p' L x I J := by
  unfold destK
  split_ifs with h'
  · exact (mem_candK.1 (argminCard_mem h')).2.1
  · exact h

theorem destK_cases (p' : ℝ) (L : List Paper.Entry) (x : ℤ) (I J : Finset ℤ) :
    destK p' L x I J = J ∨
      ∃ e ∈ L, e.center = x ∧ Real.exp (-p') ≤ density L e.host ∧ e.host = destK p' L x I J := by
  unfold destK
  split_ifs with h
  · right
    exact (mem_candK.1 (argminCard_mem h)).1
  · left; rfl

variable {C₀ : ℝ} {P : Finset ℤ} {b : Fin m → ℤ}

theorem host_mem_grid {L : List Paper.Entry} (hL : ∀ a ∈ L, a.IsValid b C₀ P) {e : Paper.Entry}
    (he : e ∈ L) : e.host ∈ dyadicGrid P :=
  Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn (hL e he).2.1, (hL e he).2.1⟩

theorem destK_mem_grid (hP : Paper.IsDyadicRoot P) {p' : ℝ} {L : List Paper.Entry}
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) {x : ℤ} {I J : Finset ℤ} (hJ : J ∈ dyadicGrid P) :
    destK p' L x I J ∈ dyadicGrid P := by
  have _ := hP
  rcases destK_cases p' L x I J with h | ⟨e, he, -, -, h⟩
  · rw [h]; exact hJ
  · rw [← h]; exact host_mem_grid hL he

/-- A dense host `D` at the center, containing `I`, contains the destination. -/
theorem destK_sub_of_dense (hP : Paper.IsDyadicRoot P) {p' : ℝ} {L : List Paper.Entry}
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) {x : ℤ} {I J D : Finset ℤ} (hI : I.Nonempty)
    (hJ : J ∈ dyadicGrid P) (hIJ : I ⊆ J) (hID : I ⊆ D)
    (hD : ∃ e ∈ L, e.center = x ∧ Real.exp (-p') ≤ density L e.host ∧ e.host = D) :
    destK p' L x I J ⊆ D := by
  have hDg : D ∈ dyadicGrid P := by
    obtain ⟨e, he, -, -, rfl⟩ := hD
    exact host_mem_grid hL he
  by_cases hDJ : D ⊆ J
  · have hmem : D ∈ candK p' L x I J := mem_candK.2 ⟨hD, hID, hDJ⟩
    have hne : (candK p' L x I J).Nonempty := ⟨D, hmem⟩
    unfold destK
    simp only [hne, ↓reduceIte]
    refine argminCard_subset hP hI (fun D' hD' => ?_) hmem
    obtain ⟨⟨e, he, -, -, rfl⟩, h2, -⟩ := mem_candK.1 hD'
    exact ⟨host_mem_grid hL he, h2⟩
  · refine (destK_sub p' L x I J).trans ?_
    rcases dyadic_nested_or_disjoint P hP hJ hDg with h | h | h
    · exact h
    · exact absurd h hDJ
    · exfalso
      obtain ⟨y, hy⟩ := hI
      exact Finset.disjoint_left.1 h (hIJ hy) (hID hy)

end OneIncPlanBuild

end MultilinearJumps

end

