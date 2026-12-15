module

public import MultipleRecurrence.Paper.OneIncChainGroups

/-! # Lemma 4.1, Step 2: the outcome of the procedure

The fields of `ChainOutcome` for the procedure with the tolerances of Step 1, and the proof of
`chain_exists` (the whole of Step 2). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncChain

/-- The configuration of the procedure with the tolerances `a_i`, `λ_i`, `T_i` of Step 1. -/
noncomputable def tolCfg (b : Fin m → ℤ) (C₀ a₀ pstar : ℝ) (P : Finset ℤ) (v : Fin m → ℤ → ℝ)
    (vis : Finset ℤ → (Fin m → ℤ → ℝ) → List (Update m)) : Cfg m :=
  ⟨b, fun i => tolLam m C₀ a₀ ((i : ℕ) + 1), fun i => tolT m C₀ a₀ ((i : ℕ) + 1), vis, P, C₀,
    pstar, fun i => tolA m C₀ a₀ ((i : ℕ) + 1), v⟩

/-- A node is a grouping candidate if it is the root or has an update. -/
def Cfg.cand (c : Cfg m) (A : Finset ℤ) : Prop := A = c.P ∨ c.V A ≠ []

/-- The grouping interval of a host: its smallest candidate ancestor. -/
noncomputable def Cfg.grp (c : Cfg m) (I : Finset ℤ) : Finset ℤ := grpOf c.P c.cand I

open Classical in
/-- The set of the stopped hosts. -/
noncomputable def Cfg.stoppedSet (c : Cfg m) (Hs : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  Hs.filter fun I => c.stp I

open Classical in
/-- The grouping intervals of the surviving hosts. -/
noncomputable def Cfg.groupSet (c : Cfg m) (Hs : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  (Hs.filter fun I => ¬ c.stp I).image c.grp

theorem Cfg.grp_spec {c : Cfg m} (hs : c.Spec) {I : Finset ℤ} (hI : I ∈ dyadicGrid c.P) :
    c.grp I ∈ dyadicGrid c.P ∧ I ⊆ c.grp I ∧ c.cand (c.grp I) ∧
      ∀ B ∈ dyadicGrid c.P, I ⊆ B → c.cand B → c.grp I ⊆ B :=
  grpOf_spec hs.root c.cand (Or.inl rfl) hI

theorem Cfg.mem_groupSet {c : Cfg m} {Hs : Finset (Finset ℤ)} {A : Finset ℤ} :
    A ∈ c.groupSet Hs ↔ ∃ I ∈ Hs, ¬ c.stp I ∧ c.grp I = A := by
  classical
  unfold Cfg.groupSet
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨I, ⟨h1, h2⟩, h3⟩; exact ⟨I, h1, h2, h3⟩
  · rintro ⟨I, h1, h2, h3⟩; exact ⟨I, ⟨h1, h2⟩, h3⟩

theorem Cfg.mem_stoppedSet {c : Cfg m} {Hs : Finset (Finset ℤ)} {I : Finset ℤ} :
    I ∈ c.stoppedSet Hs ↔ I ∈ Hs ∧ c.stp I := by
  classical
  unfold Cfg.stoppedSet
  simp

/-- Properties of the grouping intervals. -/
theorem Cfg.groupSet_props {c : Cfg m} (hs : c.Spec) {Hs : Finset (Finset ℤ)}
    (hHs : Hs ⊆ dyadicGrid c.P) {A : Finset ℤ} (hA : A ∈ c.groupSet Hs) :
    ¬ c.stp A ∧ A ∈ dyadicGrid c.P ∧ c.cand A := by
  obtain ⟨I, hI, hns, rfl⟩ := Cfg.mem_groupSet.1 hA
  obtain ⟨h1, h2, h3, -⟩ := c.grp_spec hs (hHs hI)
  exact ⟨fun h => hns (c.stp_mono hs (hHs hI) h1 h2 h), h1, h3⟩

theorem Cfg.cnt_le {c : Cfg m} {J : Finset ℤ} (h : ¬ c.stp J) (i : Fin m) :
    cnt (c.U J) i ≤ c.T i := by
  rw [c.stp_iff] at h
  push Not at h
  exact h.2 i

theorem Cfg.mass_le {c : Cfg m} (hs : c.Spec) {Hs : Finset (Finset ℤ)}
    (hHs : Hs ⊆ dyadicGrid c.P) (y : ℤ) :
    ((c.groupSet Hs).filter fun A => y ∈ A).card ≤ ∑ i, c.T i + 1 := by
  classical
  set G := (c.groupSet Hs).filter fun A => y ∈ A with hG
  rcases G.eq_empty_or_nonempty with h | hne
  · rw [h]; simp
  obtain ⟨A₀, hA₀, hmin⟩ := G.exists_min_image Finset.card hne
  have hA₀' := Finset.mem_filter.1 hA₀
  obtain ⟨hns0, hg0, -⟩ := c.groupSet_props hs hHs hA₀'.1
  have hsub : ∀ A ∈ G, A₀ ⊆ A := by
    intro A hA
    have hA' := Finset.mem_filter.1 hA
    obtain ⟨-, hgA, -⟩ := c.groupSet_props hs hHs hA'.1
    rcases dyadic_nested_or_disjoint c.P hs.root hg0 hgA with h | h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmin A hA)).symm.subset
    · exact absurd hA'.2 (Finset.disjoint_left.1 h hA₀'.2)
  have hGsub : G ⊆ insert c.P ((anc c.P A₀).filter fun D => c.V D ≠ []) := by
    intro A hA
    have hA' := Finset.mem_filter.1 hA
    obtain ⟨-, hgA, hcA⟩ := c.groupSet_props hs hHs hA'.1
    rcases hcA with rfl | hV
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨mem_anc.2 ⟨hgA, hsub A hA⟩, hV⟩)
  have h1 : ((anc c.P A₀).filter fun D => c.V D ≠ []).card ≤ ∑ D ∈ anc c.P A₀, (c.V D).length := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun D _ => ?_
    split_ifs with hD
    · exact List.length_pos_iff.2 hD
    · exact Nat.zero_le _
  have h2 : ∑ D ∈ anc c.P A₀, (c.V D).length = (c.U A₀).length :=
    (c.U_add hs List.length (fun _ _ => List.length_append) hg0).symm
  have h3 : (c.U A₀).length ≤ ∑ i, c.T i := by
    rw [← sum_cnt]
    exact Finset.sum_le_sum fun i _ => c.cnt_le hns0 i
  calc G.card ≤ (insert c.P ((anc c.P A₀).filter fun D => c.V D ≠ [])).card :=
        Finset.card_le_card hGsub
    _ ≤ ((anc c.P A₀).filter fun D => c.V D ≠ []).card + 1 := Finset.card_insert_le _ _
    _ ≤ ∑ i, c.T i + 1 := by omega

theorem Cfg.test_field {c : Cfg m} (hs : c.Spec) {I J : Finset ℤ} (hI : I ∈ dyadicGrid c.P)
    (hns : ¬ c.stp I) (hJ : J ∈ dyadicGrid c.P) (hIJ : I ⊆ J) (hJA : J ⊆ c.grp I) :
    TestHolds c.b c.C₀ c.pstar c.a c.v (model c.b c.lam (c.U (c.grp I))) J := by
  obtain ⟨hA, -, -, hmin⟩ := c.grp_spec hs hI
  have hUeq : c.U J = c.U (c.grp I) := by
    refine c.U_eq_of_empty hs hJ hA hJA fun D hD hJD hDA => ?_
    by_contra hV
    exact hDA.2 (hmin D hD (hIJ.trans hJD) (Or.inr hV))
  have hnsJ : ¬ c.stp J := fun h => hns (c.stp_mono hs hI hJ hIJ h)
  have hnsin : ¬ c.stpin J := fun h => hnsJ ((c.stp_iff J).2 (Or.inl h))
  obtain ⟨-, ⟨-, -, hT, -⟩, hmod⟩ := c.V_visit hs hJ hnsin
  rw [← hUeq, hmod]
  exact hT

theorem Cfg.ups_field {c : Cfg m} (hs : c.Spec) {A : Finset ℤ} (hA : A ∈ dyadicGrid c.P)
    {i : Fin m} {up : Update m}
    (hup : up ∈ (c.U A).filter fun up => decide (up.slot = i)) :
    up.Valid c.b c.C₀ c.pstar c.P ∧ up.slot = i ∧ A ⊆ up.J ∧ up ∈ c.allUps i := by
  have hup' := List.mem_filter.1 hup
  obtain ⟨D, hD, hAD, hmem⟩ := c.U_mem hs hA hup'.1
  obtain ⟨hJ, hval⟩ := c.V_mem hs hD hmem
  have hslot : up.slot = i := of_decide_eq_true hup'.2
  exact ⟨hval, hslot, hJ ▸ hAD, c.mem_allUps hD hmem hslot⟩

end OneIncChain

/-- Step 2 exists (the whole procedure; see the decomposition). -/
theorem chain_exists (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) {C₀ a₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) (pstar : ℝ) (P : Finset ℤ) (hP : Paper.IsDyadicRoot P)
    (v : Fin m → ℤ → ℝ) (hv : ∀ i, ∀ y ∈ P, |v i y| ≤ 1)
    (Hs : Finset (Finset ℤ)) (hHs : Hs ⊆ dyadicGrid P) :
    Nonempty (ChainOutcome b C₀ a₀ pstar P v Hs) := by
  classical
  have hC : 0 < C₀ := by linarith
  have hApos : ∀ i : Fin m, 0 < tolA m C₀ a₀ ((i : ℕ) + 1) := fun i =>
    ((tolerances_spec hm hC₀ ha₀ ha₀1).2.1 _ (by omega)).1
  have hex : ∀ (J : Finset ℤ) (g : Fin m → ℤ → ℝ), ∃ ups : List (Update m),
      J ∈ dyadicGrid P → OneIncChain.VisOK b C₀ pstar P (fun i => tolA m C₀ a₀ ((i : ℕ) + 1))
        (fun i => tolLam m C₀ a₀ ((i : ℕ) + 1)) v J g ups := by
    intro J g
    by_cases hJ : J ∈ dyadicGrid P
    · obtain ⟨ups, h1, h2, h3, h4⟩ := visit_exists hm b hb0 hC₀ pstar P hP v
        (fun i => tolA m C₀ a₀ ((i : ℕ) + 1)) (fun i => tolLam m C₀ a₀ ((i : ℕ) + 1)) hApos
        (fun i => rfl) J hJ g
      exact ⟨ups, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨[], fun h => absurd h hJ⟩
  choose vis hvis using hex
  set c := OneIncChain.tolCfg b C₀ a₀ pstar P v vis with hc
  have hs : c.Spec := ⟨hP, hb0, hC, hApos, fun i => rfl, fun J hJ g => hvis J g hJ⟩
  have hTstar : oiTstar m C₀ a₀ = ∑ i, c.T i := by
    unfold oiTstar
    rw [Finset.sum_range]
    rfl
  refine ⟨{
    groups := c.groupSet Hs
    grp := c.grp
    stopped := c.stoppedSet Hs
    g := fun A => OneIncChain.model b c.lam (c.U A)
    ups := fun A i => (c.U A).filter fun up => decide (up.slot = i)
    allUps := c.allUps
    groups_sub := fun A hA => (c.groupSet_props hs hHs hA).2.1
    grp_mem := ?_
    grp_min := ?_
    groups_used := ?_
    mass := ?_
    bound := ?_
    test := ?_
    ups_valid := ?_
    ups_len := ?_
    g_eq := ?_
    size := ?_
    stopped_cover := ?_ }⟩
  · intro I hI hnst
    have hns : ¬ c.stp I := fun h => hnst (OneIncChain.Cfg.mem_stoppedSet.2 ⟨hI, h⟩)
    exact ⟨OneIncChain.Cfg.mem_groupSet.2 ⟨I, hI, hns, rfl⟩, (c.grp_spec hs (hHs hI)).2.1⟩
  · intro I hI _ A hA hIA
    obtain ⟨-, hgA, hcA⟩ := c.groupSet_props hs hHs hA
    exact (c.grp_spec hs (hHs hI)).2.2.2 A hgA hIA hcA
  · intro A hA
    obtain ⟨I, hI, hns, rfl⟩ := OneIncChain.Cfg.mem_groupSet.1 hA
    exact ⟨I, hI, fun h => hns (OneIncChain.Cfg.mem_stoppedSet.1 h).2, rfl⟩
  · intro y
    have := c.mass_le hs hHs y
    rw [hTstar]
    exact_mod_cast this
  · intro A hA i y hy
    obtain ⟨hns, hgA, -⟩ := c.groupSet_props hs hHs hA
    have h1 := c.abs_model_le hs hgA i y
    have h2 : (OneIncChain.cnt (c.U A) i : ℝ) ≤ (c.T i : ℝ) := Nat.cast_le.2 (c.cnt_le hns i)
    have h3 : 0 ≤ c.lam i * c.C₀ := by
      have := hApos i
      change 0 ≤ tolLam m C₀ a₀ ((i : ℕ) + 1) * C₀
      unfold tolLam
      positivity
    have h4 : (c.T i : ℝ) * (c.lam i * c.C₀) ≤ (c.T i : ℝ) * c.lam i * c.C₀ := by ring_nf; rfl
    have h5 : tolB m C₀ a₀ ((i : ℕ) + 1) = 1 + (c.T i : ℝ) * c.lam i * c.C₀ := rfl
    change |OneIncChain.model b c.lam (c.U A) i y| ≤ tolB m C₀ a₀ ((i : ℕ) + 1)
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_right h2 h3
    change |OneIncChain.model c.b c.lam (c.U A) i y| ≤ _ at *
    linarith
  · intro I hI hnst J hJ hIJ hJA
    have hns : ¬ c.stp I := fun h => hnst (OneIncChain.Cfg.mem_stoppedSet.2 ⟨hI, h⟩)
    exact c.test_field hs (hHs hI) hns hJ hIJ hJA
  · intro A hA i up hup
    exact c.ups_field hs (c.groupSet_props hs hHs hA).2.1 hup
  · intro A hA i
    exact c.cnt_le (c.groupSet_props hs hHs hA).1 i
  · intro A hA i y hy
    exact c.model_eq hs (c.groupSet_props hs hHs hA).2.1 i hy
  · intro i
    exact c.size_allUps hs hv i
  · intro I hI y hy
    obtain ⟨hIHs, hstp⟩ := OneIncChain.Cfg.mem_stoppedSet.1 hI
    obtain ⟨D, hD, hID, i, hi⟩ := c.stp_exists hs (hHs hIHs) hstp
    exact ⟨i, le_trans (Nat.succ_le_of_lt hi) (c.cover_allUps hs i hD (hID hy))⟩

end MultilinearJumps

end
