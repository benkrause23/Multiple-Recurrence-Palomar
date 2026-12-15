module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildDefs
public import MultipleRecurrence.Paper.OneIncPlanBuildGrid
public import MultipleRecurrence.Paper.OneIncCostMove
public import MultipleRecurrence.Paper.OneIncCostWindow

/-! # Lemma 4.1, Steps 4-5: the destination of an entry and the ordering of the destinations

`Movable` entries, their proposal `propJ` (smallest chain interval whose middle half contains the
host) and destination `dest` (truncated at the first dense host at the center); the destinations
are ordered at a fixed center. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

/-- An entry that survives to be moved: grouped, small `t`, host not on a chain of `B`. -/
def Movable (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (R₀ : ℕ) (e : Paper.Entry) : Prop :=
  S3.Grouped e ∧ ¬ ((R₀ : ℝ) ≤ S3.tOf e) ∧ ¬ OnChain (S3.Bof e) e.host

/-- The proposal `J`: the smallest chain interval of `B(e)` whose middle half contains the host. -/
noncomputable def propJ (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (e : Paper.Entry) : Finset ℤ :=
  argminCard (candJ (S3.co.grp e.host) (S3.Bof e) e.host)

/-- The destination: the proposal truncated at the first dense host at the center. -/
noncomputable def dest (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p' : ℝ) (e : Paper.Entry) :
    Finset ℤ :=
  destK p' L e.center e.host (propJ S3 e)

theorem grouped_grp (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) {e : Paper.Entry}
    (hG : S3.Grouped e) : S3.co.grp e.host ∈ S3.co.groups ∧ e.host ⊆ S3.co.grp e.host :=
  S3.co.grp_mem e.host hG.1 hG.2.1

theorem host_nonempty (hL : ∀ a ∈ L, a.IsValid b C₀ P) {e : Paper.Entry} (he : e ∈ L) :
    e.host.Nonempty :=
  ⟨e.center, (hL e he).2.2.1.2.1⟩

theorem host_mem_grid_grp (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) {e : Paper.Entry} (he : e ∈ L) (hG : S3.Grouped e) :
    e.host ∈ dyadicGrid (S3.co.grp e.host) := by
  obtain ⟨hAg, hsub⟩ := grouped_grp S3 hG
  have hAP := (Subdivision.mem_dyadicGrid.1 (S3.co.groups_sub _ hAg)).2
  exact Subdivision.mem_dyadicGrid.2 ⟨hsub, OneIncCost.isDyadicIn_of_subset hAP (hL e he).2.1 hsub
    (host_nonempty hL he)⟩

theorem propJ_spec (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L) (hmv : Movable S3 R₀ e) :
    propJ S3 e ∈ candJ (S3.co.grp e.host) (S3.Bof e) e.host ∧
      ∀ J' ∈ candJ (S3.co.grp e.host) (S3.Bof e) e.host, propJ S3 e ⊆ J' := by
  have hAg := (grouped_grp S3 hmv.1).1
  obtain ⟨hB, hBh⟩ := OneIncCost.bof_facts S3 hL he hmv.1
  exact argminJ_spec (OneIncCost.group_isDyadicRoot S3 hAg) hB (host_mem_grid_grp S3 hL he hmv.1)
    hBh hmv.2.2 (host_nonempty hL he)

theorem propJ_facts (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L) (hmv : Movable S3 R₀ e) :
    propJ S3 e ∈ dyadicGrid (S3.co.grp e.host) ∧ e.host ⊆ propJ S3 e ∧
      propJ S3 e ⊆ S3.Bof e ∧ OnChain (S3.Bof e) (propJ S3 e) ∧
      InMiddleHalf (propJ S3 e) e.host :=
  mem_candJ.1 (propJ_spec S3 hL he hmv).1

theorem propJ_mem_grid (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L) (hmv : Movable S3 R₀ e) :
    propJ S3 e ∈ dyadicGrid P :=
  mem_grid_trans (S3.co.groups_sub _ (grouped_grp S3 hmv.1).1) (propJ_facts S3 hL he hmv).1

theorem Bof_sub_grp (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    {e : Paper.Entry} (he : e ∈ L) (hG : S3.Grouped e) : S3.Bof e ⊆ S3.co.grp e.host :=
  (Subdivision.mem_dyadicGrid.1 (OneIncCost.bof_facts S3 hL he hG).1).1

theorem dest_sub_propJ (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p' : ℝ) (e : Paper.Entry) :
    dest S3 p' e ⊆ propJ S3 e :=
  destK_sub _ _ _ _ _

theorem host_sub_dest (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    (p' : ℝ) {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L) (hmv : Movable S3 R₀ e) :
    e.host ⊆ dest S3 p' e :=
  sub_destK _ _ _ _ _ (propJ_facts S3 hL he hmv).2.1

theorem dest_sub_Bof (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    (p' : ℝ) {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L) (hmv : Movable S3 R₀ e) :
    dest S3 p' e ⊆ S3.Bof e :=
  (dest_sub_propJ S3 p' e).trans (propJ_facts S3 hL he hmv).2.2.1

theorem dest_sub_grp (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    (p' : ℝ) {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L) (hmv : Movable S3 R₀ e) :
    dest S3 p' e ⊆ S3.co.grp e.host :=
  (dest_sub_Bof S3 hL p' he hmv).trans (Bof_sub_grp S3 hL he hmv.1)

theorem dest_mem_grid (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p' : ℝ) {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L)
    (hmv : Movable S3 R₀ e) : dest S3 p' e ∈ dyadicGrid P :=
  destK_mem_grid hP hL (propJ_mem_grid S3 hL he hmv)

/-- A dense host at the center containing the host of a movable entry contains its destination. -/
theorem dest_sub_of_dense (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p' : ℝ) {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L)
    (hmv : Movable S3 R₀ e) {D : Finset ℤ} (hID : e.host ⊆ D)
    (hD : ∃ e'' ∈ L, e''.center = e.center ∧ Real.exp (-p') ≤ density L e''.host ∧
      e''.host = D) : dest S3 p' e ⊆ D :=
  destK_sub_of_dense hP hL (host_nonempty hL he) (propJ_mem_grid S3 hL he hmv)
    (propJ_facts S3 hL he hmv).2.1 hID hD

theorem inMiddleHalf_mono {J I I' : Finset ℤ} (h : InMiddleHalf J I) (hI : I' ⊆ I) :
    InMiddleHalf J I' := by
  obtain ⟨l, k, hJ, hy⟩ := h
  exact ⟨l, k, hJ, fun y hy' => hy y (hI hy')⟩

/-- Ordering of the destinations of two movable entries at one center. -/
theorem dest_sub_dest (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p' : ℝ) {R₀ : ℕ} {e e' : Paper.Entry} (he : e ∈ L)
    (he' : e' ∈ L) (hm : Movable S3 R₀ e) (hm' : Movable S3 R₀ e') (hc : e.center = e'.center)
    (hh : e.host ⊆ e'.host) : dest S3 p' e ⊆ dest S3 p' e' := by
  obtain ⟨hAg, hAh⟩ := grouped_grp S3 hm.1
  obtain ⟨hAg', hAh'⟩ := grouped_grp S3 hm'.1
  have hne : e.host.Nonempty := host_nonempty hL he
  have hhost' : e'.host ⊆ dest S3 p' e' := host_sub_dest S3 hL p' he' hm'
  by_cases hAA : S3.co.grp e.host = S3.co.grp e'.host
  swap
  · -- different groups
    have h1 : S3.co.grp e.host ⊆ S3.co.grp e'.host :=
      S3.co.grp_min e.host hm.1.1 hm.1.2.1 _ hAg' (hh.trans hAh')
    have hAgrid := S3.co.groups_sub _ hAg
    have hgrid' := host_mem_grid hL he'
    have h2 : S3.co.grp e.host ⊆ e'.host := by
      rcases dyadic_nested_or_disjoint P hP hAgrid hgrid' with h | h | h
      · exact h
      · exfalso
        exact hAA (h1.antisymm (S3.co.grp_min e'.host hm'.1.1 hm'.1.2.1 _ hAg h))
      · exfalso
        obtain ⟨y, hy⟩ := hne
        exact Finset.disjoint_left.1 h (hAh hy) (hh hy)
    exact (dest_sub_grp S3 hL p' he hm).trans (h2.trans hhost')
  · -- same group
    set A := S3.co.grp e.host with hA
    have hroot := OneIncCost.group_isDyadicRoot S3 hAg
    have hvalid := OneIncCost.group_valid S3 hL hAg
    have hAA' : S3.co.grp e'.host = A := hAA.symm
    set L' := groupEntries S3.Hs S3.co.stopped S3.co.grp L A with hL'
    have hmem : e ∈ L' := OneIncCost.mem_groupEntries.2 ⟨he, hm.1.1, hm.1.2.1, rfl⟩
    have hmem' : e' ∈ L' := OneIncCost.mem_groupEntries.2 ⟨he', hm'.1.1, hm'.1.2.1, hAA'⟩
    set M := S3.Mf A with hM
    have hBof : S3.Bof e = subdivisionHost A L' M e := rfl
    have hBof' : S3.Bof e' = subdivisionHost A L' M e' := by
      simp only [Stage3.Bof, hAA']
      rfl
    have htO : S3.tOf e = pathSum A L' e.host := rfl
    have htO' : S3.tOf e' = pathSum A L' e'.host := by
      simp only [Stage3.tOf, hAA']
      rfl
    by_cases hfl : ⌊(M : ℝ) * pathSum A L' e.host⌋ = ⌊(M : ℝ) * pathSum A L' e'.host⌋
    swap
    · have hlt := subdivisionHost_sub_of_index_ne b C₀ A hroot L' hvalid M e e' hmem hmem' hh hfl
      rw [← hBof] at hlt
      exact (dest_sub_Bof S3 hL p' he hm).trans (hlt.subset.trans hhost')
    · obtain ⟨hBg, hBsub, hBocc, hBfl, hBmax⟩ :=
        subdivisionHost_spec b C₀ A hroot L' hvalid M e hmem
      obtain ⟨hBg', hBsub', hBocc', hBfl', hBmax'⟩ :=
        subdivisionHost_spec b C₀ A hroot L' hvalid M e' hmem'
      have he'g : e'.host ∈ dyadicGrid A :=
        Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn (hvalid e' hmem').2.1,
          (hvalid e' hmem').2.1⟩
      have h1 : subdivisionHost A L' M e' ⊆ subdivisionHost A L' M e :=
        hBmax _ hBg' (hh.trans hBsub') hBocc' (hBfl'.trans hfl.symm)
      have h2 : subdivisionHost A L' M e ⊆ subdivisionHost A L' M e' := by
        rcases dyadic_nested_or_disjoint A hroot hBg he'g with h | h | h
        · exact h.trans hBsub'
        · exact hBmax' _ hBg h hBocc (hBfl.trans hfl)
        · exfalso
          obtain ⟨y, hy⟩ := hne
          exact Finset.disjoint_left.1 h (hBsub hy) (hh hy)
      have hBB : subdivisionHost A L' M e = subdivisionHost A L' M e' := h1.antisymm h2 |>.symm
      -- the proposals
      obtain ⟨hJ'g, hJ'h, hJ'B, hJ'c, hJ'm⟩ := propJ_facts S3 hL he' hm'
      rw [hAA'] at hJ'g
      rw [hBof'] at hJ'B hJ'c
      rw [← hBB] at hJ'B hJ'c
      have hJmem : propJ S3 e' ∈ candJ A (S3.Bof e) e.host := by
        rw [hBof]
        exact mem_candJ.2 ⟨hJ'g, hh.trans hJ'h, hJ'B, hJ'c, inMiddleHalf_mono hJ'm hh⟩
      have hJJ : propJ S3 e ⊆ propJ S3 e' := (propJ_spec S3 hL he hm).2 _ hJmem
      rcases destK_cases p' L e'.center e'.host (propJ S3 e') with h | ⟨e'', he'', hc'', hd'', hh''⟩
      · exact (dest_sub_propJ S3 p' e).trans (hJJ.trans (by
          unfold dest; rw [h]))
      · refine dest_sub_of_dense S3 hP hL p' he hm (D := dest S3 p' e') (hh.trans hhost') ?_
        exact ⟨e'', he'', hc''.trans hc.symm, hd'', hh''⟩

end OneIncPlanBuild

end MultilinearJumps

end

