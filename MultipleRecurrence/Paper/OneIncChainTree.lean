module

public import MultipleRecurrence.Paper.OneIncChainVisit

/-! # Lemma 4.1, Step 2: the tree of dyadic intervals

The tree structure of `dyadicGrid P` used to run the visiting procedure: the covering relation
(`K` is the parent of `J`), uniqueness and existence of the parent, the set of ancestors, and
induction from the root. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

namespace OneIncChain

/-- `K` is the parent of `J` in the tree of dyadic intervals of `P`. -/
def Covers (P J K : Finset ℤ) : Prop :=
  J ∈ dyadicGrid P ∧ K ∈ dyadicGrid P ∧ J ⊂ K ∧ ∀ D ∈ dyadicGrid P, J ⊂ D → ¬ D ⊂ K

/-- The ancestors of `J` (including `J`) in the grid. -/
noncomputable def anc (P J : Finset ℤ) : Finset (Finset ℤ) :=
  open Classical in (dyadicGrid P).filter fun A => J ⊆ A

theorem mem_anc {P J A : Finset ℤ} : A ∈ anc P J ↔ A ∈ dyadicGrid P ∧ J ⊆ A := by
  classical
  simp [anc]

theorem grid_nonempty {P J : Finset ℤ} (hJ : J ∈ dyadicGrid P) : J.Nonempty :=
  Finset.card_pos.1 (card_pos_of_grid hJ)

theorem grid_subset {P J : Finset ℤ} (hJ : J ∈ dyadicGrid P) : J ⊆ P :=
  (Subdivision.mem_dyadicGrid.1 hJ).1

theorem Covers.unique {P J K₁ K₂ : Finset ℤ} (hP : Paper.IsDyadicRoot P) (h₁ : Covers P J K₁)
    (h₂ : Covers P J K₂) : K₁ = K₂ := by
  obtain ⟨hJ, hK1, hs1, hc1⟩ := h₁
  obtain ⟨-, hK2, hs2, hc2⟩ := h₂
  rcases dyadic_nested_or_disjoint P hP hK1 hK2 with h | h | h
  · rcases h.eq_or_ssubset with h | h
    · exact h
    · exact absurd h (hc2 K₁ hK1 hs1)
  · rcases h.eq_or_ssubset with h | h
    · exact h.symm
    · exact absurd h (hc1 K₂ hK2 hs2)
  · exfalso
    obtain ⟨x, hx⟩ := grid_nonempty hJ
    exact Finset.disjoint_left.1 h (hs1.subset hx) (hs2.subset hx)

theorem exists_covers {P J : Finset ℤ} (hP : Paper.IsDyadicRoot P) (hJ : J ∈ dyadicGrid P)
    (hne : J ≠ P) : ∃ K, Covers P J K := by
  classical
  have hPg := Subdivision.root_mem_dyadicGrid hP
  have hJP : J ⊂ P := Finset.ssubset_iff_subset_ne.2 ⟨grid_subset hJ, hne⟩
  obtain ⟨K, hK, hmin⟩ := ((dyadicGrid P).filter (J ⊂ ·)).exists_min_image Finset.card
    ⟨P, Finset.mem_filter.2 ⟨hPg, hJP⟩⟩
  rw [Finset.mem_filter] at hK
  refine ⟨K, hJ, hK.1, hK.2, fun D hD hJD hDK => ?_⟩
  have := hmin D (Finset.mem_filter.2 ⟨hD, hJD⟩)
  exact absurd (Finset.card_lt_card hDK) (not_lt.2 this)

theorem Covers.ne_root {P J K : Finset ℤ} (h : Covers P J K) : J ≠ P := by
  rintro rfl
  exact h.2.2.1.ne' (Finset.Subset.antisymm (grid_subset h.2.1) h.2.2.1.subset)

theorem Covers.card_lt {P J K : Finset ℤ} (h : Covers P J K) : J.card < K.card :=
  Finset.card_lt_card h.2.2.1

theorem Covers.card_le {P J K : Finset ℤ} (h : Covers P J K) : K.card ≤ P.card :=
  Finset.card_le_card (grid_subset h.2.1)

theorem Covers.anc_eq {P J K A : Finset ℤ} (hP : Paper.IsDyadicRoot P) (h : Covers P J K)
    (hA : A ∈ dyadicGrid P) (hJA : J ⊆ A) : A = J ∨ K ⊆ A := by
  obtain ⟨hJ, hK, hs, hc⟩ := h
  rcases dyadic_nested_or_disjoint P hP hK hA with h | h | h
  · exact Or.inr h
  · rcases hJA.eq_or_ssubset with h1 | h1
    · exact Or.inl h1.symm
    · rcases h.eq_or_ssubset with h2 | h2
      · exact Or.inr h2.symm.subset
      · exact absurd h2 (hc A hA h1)
  · exfalso
    obtain ⟨x, hx⟩ := grid_nonempty hJ
    exact Finset.disjoint_left.1 h (hs.subset hx) (hJA hx)

/-- Induction from the root along the tree. -/
theorem tree_ind {P : Finset ℤ} (hP : Paper.IsDyadicRoot P) (Q : Finset ℤ → Prop) (hroot : Q P)
    (hstep : ∀ J K, Covers P J K → Q K → Q J) : ∀ J ∈ dyadicGrid P, Q J := by
  suffices H : ∀ n : ℕ, ∀ J ∈ dyadicGrid P, P.card - J.card = n → Q J from
    fun J hJ => H _ J hJ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J hJ hn
    by_cases hJP : J = P
    · subst hJP; exact hroot
    · obtain ⟨K, hK⟩ := exists_covers hP hJ hJP
      have h1 := hK.card_le
      have h2 := hK.card_lt
      exact hstep J K hK (ih (P.card - K.card) (by omega) K hK.2.1 rfl)

theorem anc_root {P : Finset ℤ} (hP : Paper.IsDyadicRoot P) : anc P P = {P} := by
  ext A
  rw [mem_anc, Finset.mem_singleton]
  constructor
  · rintro ⟨hA, h⟩
    exact Finset.Subset.antisymm (grid_subset hA) h
  · rintro rfl
    exact ⟨Subdivision.root_mem_dyadicGrid hP, subset_rfl⟩

theorem anc_cov {P J K : Finset ℤ} (hP : Paper.IsDyadicRoot P) (h : Covers P J K) :
    anc P J = insert J (anc P K) := by
  ext A
  rw [mem_anc, Finset.mem_insert, mem_anc]
  constructor
  · rintro ⟨hA, hJA⟩
    rcases h.anc_eq hP hA hJA with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨hA, h1⟩
  · rintro (rfl | ⟨hA, hKA⟩)
    · exact ⟨h.1, subset_rfl⟩
    · exact ⟨hA, h.2.2.1.subset.trans hKA⟩

theorem Covers.not_mem_anc {P J K : Finset ℤ} (h : Covers P J K) : J ∉ anc P K := by
  intro hm
  exact h.2.2.1.2 (mem_anc.1 hm).2

end OneIncChain

end MultilinearJumps

end
