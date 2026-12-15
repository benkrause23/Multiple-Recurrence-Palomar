module

public import MultipleRecurrence.Paper.OneIncChainEnergy

/-! # Lemma 4.1, Step 2: grouping intervals and the list of all updates

The smallest ancestor `grpOf` satisfying a predicate, the list of all updates, and list-sum
identities used to read off `size` and `stopped_cover`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncChain

open Classical in
/-- The smallest dyadic interval containing `I` that satisfies `cand` (the root by default). -/
noncomputable def grpOf (P : Finset ℤ) (cand : Finset ℤ → Prop) (I : Finset ℤ) : Finset ℤ :=
  if h : ((dyadicGrid P).filter fun A => I ⊆ A ∧ cand A).Nonempty then
    (Finset.exists_min_image _ Finset.card h).choose
  else P

theorem grpOf_spec {P : Finset ℤ} (hP : Paper.IsDyadicRoot P) (cand : Finset ℤ → Prop)
    (hPc : cand P) {I : Finset ℤ} (hI : I ∈ dyadicGrid P) :
    grpOf P cand I ∈ dyadicGrid P ∧ I ⊆ grpOf P cand I ∧ cand (grpOf P cand I) ∧
      ∀ B ∈ dyadicGrid P, I ⊆ B → cand B → grpOf P cand I ⊆ B := by
  classical
  have hne : ((dyadicGrid P).filter fun A => I ⊆ A ∧ cand A).Nonempty :=
    ⟨P, Finset.mem_filter.2 ⟨Subdivision.root_mem_dyadicGrid hP, grid_subset hI, hPc⟩⟩
  have hdef : grpOf P cand I = (Finset.exists_min_image _ Finset.card hne).choose := by
    unfold grpOf; rw [dite_eq_left_of_eq_true (eq_true hne)]
  obtain ⟨hmem, hmin⟩ := (Finset.exists_min_image _ Finset.card hne).choose_spec
  rw [← hdef] at hmem hmin
  rw [Finset.mem_filter] at hmem
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun B hB hIB hcB => ?_⟩
  have hle := hmin B (Finset.mem_filter.2 ⟨hB, hIB, hcB⟩)
  rcases dyadic_nested_or_disjoint P hP hmem.1 hB with h | h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hle).symm.subset
  · exfalso
    obtain ⟨x, hx⟩ := grid_nonempty hI
    exact Finset.disjoint_left.1 h (hmem.2.1 hx) (hIB hx)

theorem sum_cnt (U : List (Update m)) : ∑ i, cnt U i = U.length := by
  induction U with
  | nil => simp [cnt]
  | cons up U ih =>
    have : ∀ i, cnt (up :: U) i = cnt U i + if up.slot = i then 1 else 0 := by
      intro i
      unfold cnt
      by_cases hi : up.slot = i <;> simp [hi]
    simp only [this, Finset.sum_add_distrib, ih]
    simp

theorem flatMap_sum_map {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

theorem flatMap_filter_length {α β : Type*} (L : List α) (f : α → List β) (p : β → Bool) :
    ((L.flatMap f).filter p).length = (L.map fun x => ((f x).filter p).length).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, List.filter_append, ih]

theorem sum_card_of_eq {D : Finset ℤ} (l : List (Update m)) (hl : ∀ up ∈ l, up.J = D) :
    (l.map fun up => (up.J.card : ℝ)).sum = l.length * D.card := by
  induction l with
  | nil => simp
  | cons up l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)),
      hl up (List.mem_cons_self ..)]
    simp
    ring

/-- The list of all updates of slot `i`, over all intervals of the grid. -/
noncomputable def Cfg.allUps (c : Cfg m) (i : Fin m) : List (Update m) :=
  (dyadicGrid c.P).toList.flatMap fun D => (c.V D).filter fun up => decide (up.slot = i)

theorem Cfg.mem_allUps {c : Cfg m} {i : Fin m} {up : Update m} {D : Finset ℤ}
    (hD : D ∈ dyadicGrid c.P) (hup : up ∈ c.V D) (hi : up.slot = i) : up ∈ c.allUps i := by
  unfold Cfg.allUps
  rw [List.mem_flatMap]
  exact ⟨D, Finset.mem_toList.2 hD, List.mem_filter.2 ⟨hup, by simpa using hi⟩⟩

theorem Cfg.size_allUps {c : Cfg m} (hs : c.Spec) (hv : ∀ i, ∀ y ∈ c.P, |c.v i y| ≤ 1)
    (i : Fin m) :
    ((c.allUps i).map fun up => (up.J.card : ℝ)).sum ≤ c.C₀ ^ 2 / c.a i ^ 2 * c.P.card := by
  unfold Cfg.allUps
  rw [flatMap_sum_map, Finset.sum_map_toList (dyadicGrid c.P)
    (fun D => (((c.V D).filter fun up => decide (up.slot = i)).map
      fun up => (up.J.card : ℝ)).sum)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun D hD => ?_)) (c.size_sum hs hv i)
  rw [sum_card_of_eq (D := D)]
  · rfl
  · intro up hup
    exact (c.V_mem hs hD (List.mem_filter.1 hup).1).1

theorem Cfg.cover_allUps {c : Cfg m} (hs : c.Spec) (i : Fin m) {y : ℤ} {D : Finset ℤ}
    (hD : D ∈ dyadicGrid c.P) (hy : y ∈ D) :
    cnt (c.U D) i ≤ ((c.allUps i).filter fun up => decide (y ∈ up.J)).length := by
  unfold Cfg.allUps
  rw [flatMap_filter_length, Finset.sum_map_toList]
  have h1 : cnt (c.U D) i = ∑ D' ∈ anc c.P D, cnt (c.V D') i := by
    refine c.U_add hs (fun l => cnt l i) ?_ hD
    intro l₁ l₂
    simp [cnt, List.filter_append]
  rw [h1]
  refine (Finset.sum_le_sum fun D' hD' => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun D' hD' => (mem_anc.1 hD').1)
      (fun _ _ _ => Nat.zero_le _))
  have hD'g := mem_anc.1 hD'
  have : ((c.V D').filter fun up => decide (up.slot = i)).filter
      (fun up => decide (y ∈ up.J)) = (c.V D').filter fun up => decide (up.slot = i) := by
    rw [List.filter_eq_self]
    intro up hup
    have := (c.V_mem hs hD'g.1 (List.mem_filter.1 hup).1).1
    simpa [this] using hD'g.2 hy
  rw [this]
  rfl

end OneIncChain

end MultilinearJumps

end
