module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import MultipleRecurrence.Paper.OneIncreaseDefs
public import MultipleRecurrence.Paper.OneIncCostBasic
public import MultipleRecurrence.Paper.OneIncCostWindow

/-! # Lemma 4.1, Step 5: the movement cost
(C13) The movement cost of a plan is compared in the order
`A_N(v), A_N(g), A_N(W), A_L(W), A_L(g), A_L(v)` by `(twoends)`, `(model)`, `(trans)`, `(model)`,
`(twoends)`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncCost

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

/-- The total weight of a list satisfying the site condition is at most `|P|`. -/
theorem total_weight_le (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) :
    ∑ a : Fin L.length, L[a].weight ≤ P.card := by
  rw [fin_sum_eq_list_sum L Paper.Entry.weight]
  have e := Subdivision.sum_filter_eq P Paper.Entry.center Paper.Entry.weight L
  have e2 : (L.map fun a => if a.center ∈ P then a.weight else 0).sum =
      (L.map Paper.Entry.weight).sum := by
    congr 1
    refine List.map_congr_left fun a ha => ?_
    simp [(hL a ha).1]
  rw [e2] at e
  rw [← e]
  calc _ ≤ ∑ _x ∈ P, (1 : ℝ) := Finset.sum_le_sum fun x hx => hsite x hx
    _ = P.card := by simp

/-- Subtype sums are sums over the filter. -/
theorem sum_sub_eq (q : Fin L.length → Prop) [DecidablePred q] (f : Fin L.length → ℝ) :
    ∑ c : {a : Fin L.length // q a}, f c.1 = ∑ a ∈ Finset.univ.filter q, f a :=
  (Finset.sum_subtype (Finset.univ.filter q) (fun x => by simp) f).symm

theorem site_sub (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L)
    (q : Fin L.length → Prop) [DecidablePred q] {y : ℤ} (hy : y ∈ P) :
    ∑ c ∈ (Finset.univ : Finset {a : Fin L.length // q a}).filter
      (fun c => L[c.1].center = y), L[c.1].weight ≤ 1 := by
  have hw : ∀ a : Fin L.length, 0 ≤ L[a].weight := fun a =>
    (hL _ (List.getElem_mem a.2)).2.2.2.le
  rw [Finset.sum_filter]
  rw [sum_sub_eq q (fun a => if L[a].center = y then L[a].weight else 0)]
  calc _ ≤ ∑ a : Fin L.length, (if L[a].center = y then L[a].weight else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ => by
          split_ifs
          · exact hw a
          · exact le_rfl
    _ = (L.map fun e => if e.center = y then e.weight else 0).sum :=
        fin_sum_eq_list_sum L (fun e => if e.center = y then e.weight else 0)
    _ = ((L.filter fun e => decide (e.center = y)).map Paper.Entry.weight).sum := by
        rw [SparseDiscard.filter_sum_eq]
        simp
    _ ≤ 1 := hsite y hy

/-- `(twoends)` for a class of entries admissible in the window `J`, in a group `A`. -/
theorem class_bound (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀)
    (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) (hv : ∀ i, ∀ y ∈ P, |v i y| ≤ 1)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) (p : ℝ)
    (hpstar : pstar = oiPstar m C₀ a₀ p)
    (q : Fin L.length → Prop) [DecidablePred q] {A J : Finset ℤ} (hA : A ∈ S3.co.groups)
    (hJA : J ⊆ A) (hJd : Paper.IsDyadicIn P J)
    (htest : TestHolds b C₀ pstar (fun i => tolA m C₀ a₀ ((i : ℕ) + 1)) v (S3.co.g A) J)
    (Nf : Fin L.length → ℕ) (hadm : ∀ a, q a → Paper.Admissible b C₀ J L[a].center (Nf a))
    (hW : Real.exp (-p) * J.card ≤ ∑ a ∈ Finset.univ.filter q, L[a].weight) :
    ∑ a ∈ Finset.univ.filter q, L[a].weight *
        |Paper.intAverage b v (Nf a) L[a].center -
          Paper.intAverage b (S3.co.g A) (Nf a) L[a].center| ≤
      2 * a₀ * ∑ a ∈ Finset.univ.filter q, L[a].weight := by
  have hJgrid : J ∈ dyadicGrid P :=
    Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn hJd, hJd⟩
  obtain ⟨l, t, hlt⟩ := OneIncDyadic.exists_Icc_of_mem_dyadicGrid hJgrid
  have hJint : ∃ l h : ℤ, J = Finset.Icc l h := ⟨l, l + 2 ^ t - 1, hlt⟩
  have hJP : J ⊆ P := Subdivision.subset_of_isDyadicIn hJd
  have hw : ∀ a : Fin L.length, 0 ≤ L[a].weight := fun a =>
    (hL _ (List.getElem_mem a.2)).2.2.2.le
  have key := twoends_window hm hC₀ ha₀ ha₀1 b hpstar v (S3.co.g A) J hJint
    (fun i y hy => hv i y (hJP hy)) (fun i y hy => S3.co.bound A hA i y (hJA hy)) htest
    (ι := {a : Fin L.length // q a}) (fun c => L[c.1].center) (fun c => L[c.1].weight)
    (fun c => Nf c.1) (fun c => hw c.1) (fun c => hadm c.1 c.2)
    (fun y hy => site_sub hL hsite q (hJP hy))
    (by rw [sum_sub_eq q (fun a => L[a].weight)]; exact hW)
  rw [sum_sub_eq q (fun a => L[a].weight)] at key
  have e := sum_sub_eq q (fun a => L[a].weight *
    |Paper.intAverage b v (Nf a) L[a].center - Paper.intAverage b (S3.co.g A) (Nf a) L[a].center|)
  rw [e] at key
  exact key

open Classical in
/-- First comparison: `(twoends)` on the full original population of each surviving old host. -/
theorem old_hosts_bound (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀)
    (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) (hv : ∀ i, ∀ y ∈ P, |v i y| ≤ 1)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) (p : ℝ)
    (hpstar : pstar = oiPstar m C₀ a₀ p)
    (hdens : ∀ I ∈ Paper.occupiedHosts L, Real.exp (-p) ≤ density L I) :
    ∑ a : Fin L.length, (if S3.Grouped L[a] then L[a].weight *
        |Paper.intAverage b v L[a].len L[a].center -
          Paper.intAverage b (S3.co.g (S3.co.grp L[a].host)) L[a].len L[a].center| else 0) ≤
      2 * a₀ * P.card := by
  have hmem : ∀ a : Fin L.length, L[a] ∈ L := fun a => List.getElem_mem a.2
  have hw : ∀ a : Fin L.length, 0 ≤ L[a].weight := fun a => (hL _ (hmem a)).2.2.2.le
  have hocc : ∀ a : Fin L.length, L[a].host ∈ Paper.occupiedHosts L := fun a =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨L[a], hmem a, rfl⟩)
  set F : Fin L.length → ℝ := fun a => (if S3.Grouped L[a] then L[a].weight *
        |Paper.intAverage b v L[a].len L[a].center -
          Paper.intAverage b (S3.co.g (S3.co.grp L[a].host)) L[a].len L[a].center| else 0)
    with hF
  have hper : ∀ I ∈ Paper.occupiedHosts L,
      ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].host = I), F a ≤
        2 * a₀ * ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].host = I),
          L[a].weight := by
    intro I hI
    have hnn : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].host = I), L[a].weight :=
      Finset.sum_nonneg fun a _ => hw a
    by_cases hG : I ∈ S3.Hs ∧ I ∉ S3.co.stopped ∧ S3.co.grp I ∈ S3.mo.good
    · obtain ⟨hHs, hst, hgood⟩ := hG
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hI)
      have hv0 := hL a0 ha0
      have hIgrid : a0.host ∈ dyadicGrid P :=
        Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn hv0.2.1, hv0.2.1⟩
      obtain ⟨hgr, hsub⟩ := S3.co.grp_mem _ hHs hst
      have hcongr : ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].host = a0.host), F a =
          ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].host = a0.host), L[a].weight *
            |Paper.intAverage b v L[a].len L[a].center -
              Paper.intAverage b (S3.co.g (S3.co.grp a0.host)) L[a].len L[a].center| := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have h := (Finset.mem_filter.1 ha).2
        simp only [hF, Stage3.Grouped, h, hHs, hst, hgood, not_false_eq_true, and_self, ite_true]
      rw [hcongr]
      refine class_bound S3 hm hC₀ ha₀ ha₀1 hv hL hsite p hpstar
        (fun a : Fin L.length => L[a].host = a0.host) hgr hsub hv0.2.1
        (S3.co.test _ hHs hst _ hIgrid subset_rfl hsub) (fun a => L[a].len) ?_ ?_
      · intro a ha
        have := (hL _ (hmem a)).2.2.1
        rw [ha] at this
        exact this
      · have h1 := hdens _ hI
        have h2 : ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].host = a0.host),
            L[a].weight =
            density L a0.host * a0.host.card := by
          rw [Subdivision.density_mul_card hIgrid, Finset.sum_filter,
            fin_sum_eq_list_sum L (fun e => if e.host = a0.host then e.weight else 0),
            SparseDiscard.filter_sum_eq]
          simp
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    · have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].host = I), F a = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have h := (Finset.mem_filter.1 ha).2
        have hng : ¬ S3.Grouped L[a] := by
          intro hg
          apply hG
          unfold Stage3.Grouped at hg
          rwa [h] at hg
        simp only [hF]
        exact (ite_eq_right_iff.2 fun hg => absurd hg hng)
      rw [h0]
      positivity
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Paper.occupiedHosts L)
    (g := fun a : Fin L.length => L[a].host) (fun a _ => hocc a)]
  calc _ ≤ ∑ I ∈ Paper.occupiedHosts L, 2 * a₀ *
        ∑ a ∈ Finset.univ.filter (fun a : Fin L.length => L[a].host = I), L[a].weight :=
        Finset.sum_le_sum hper
    _ = 2 * a₀ * ∑ a : Fin L.length, L[a].weight := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Paper.occupiedHosts L) (g := fun a : Fin L.length => L[a].host)
          (fun a _ => hocc a)]
    _ ≤ 2 * a₀ * P.card := by
        have := total_weight_le hL hsite
        have h2 : (0 : ℝ) ≤ 2 * a₀ := by linarith
        exact mul_le_mul_of_nonneg_left this h2

/-- The length of an entry after its fate (the length `n(J, x_a)` after a move). -/
def finalLen (b : Fin m → ℤ) (e : Paper.Entry) : Paper.Fate → ℕ
  | .moved J => Paper.maxLen b J e.center
  | _ => e.len

theorem bof_facts (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    {e : Paper.Entry} (he : e ∈ L) (hG : S3.Grouped e) :
    S3.Bof e ∈ dyadicGrid (S3.co.grp e.host) ∧ e.host ⊆ S3.Bof e := by
  have hAgr : S3.co.grp e.host ∈ S3.co.groups := S3.mo.good_sub hG.2.2
  obtain ⟨h1, h2, -⟩ := subdivisionHost_spec b C₀ _ (group_isDyadicRoot S3 hAgr) _
    (group_valid S3 hL hAgr) (S3.Mf (S3.co.grp e.host)) e
    (mem_groupEntries.2 ⟨he, hG.1, hG.2.1, rfl⟩)
  exact ⟨h1, h2⟩

open Classical in
/-- Last comparison: `(twoends)` on the retained destination collections. -/
theorem dest_cost (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀)
    (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) (hv : ∀ i, ∀ y ∈ P, |v i y| ≤ 1)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) (p p' : ℝ)
    (hpstar : pstar = oiPstar m C₀ a₀ p) (pl : Plan S3 p p') :
    ∑ a : Fin L.length, (if ∃ J, pl.fate a = Paper.Fate.moved J then L[a].weight *
        |Paper.intAverage b v (finalLen b L[a] (pl.fate a)) L[a].center -
          Paper.intAverage b (S3.co.g (S3.co.grp L[a].host)) (finalLen b L[a] (pl.fate a))
            L[a].center| else 0) ≤ 2 * a₀ * P.card := by
  have hmem : ∀ a : Fin L.length, L[a] ∈ L := fun a => List.getElem_mem a.2
  have hw : ∀ a : Fin L.length, 0 ≤ L[a].weight := fun a => (hL _ (hmem a)).2.2.2.le
  set Mv : Finset (Fin L.length) :=
    Finset.univ.filter (fun a => ∃ J, pl.fate a = Paper.Fate.moved J) with hMv
  set F : Fin L.length → ℝ := fun a => L[a].weight *
        |Paper.intAverage b v (finalLen b L[a] (pl.fate a)) L[a].center -
          Paper.intAverage b (S3.co.g (S3.co.grp L[a].host)) (finalLen b L[a] (pl.fate a))
            L[a].center| with hF
  let Jc : Fin L.length → Finset ℤ := fun a =>
    if h : ∃ J, pl.fate a = Paper.Fate.moved J then h.choose else ∅
  have hJc : ∀ a, (∃ J, pl.fate a = Paper.Fate.moved J) → pl.fate a = Paper.Fate.moved (Jc a) := by
    intro a h
    simp only [Jc, h, dite_true]
    exact h.choose_spec
  set key : Fin L.length → Finset ℤ × Finset ℤ := fun a => (Jc a, S3.co.grp L[a].host) with hkey
  have hgoal : ∑ a : Fin L.length, (if ∃ J, pl.fate a = Paper.Fate.moved J then F a else 0) =
      ∑ a ∈ Mv, F a := (Finset.sum_filter _ _).symm
  change ∑ a : Fin L.length, (if ∃ J, pl.fate a = Paper.Fate.moved J then F a else 0) ≤ _
  rw [hgoal, ← Finset.sum_fiberwise_of_maps_to (s := Mv) (t := Mv.image key) (g := key)
    (fun a ha => Finset.mem_image_of_mem key ha)]
  have hclass : ∀ k ∈ Mv.image key, ∑ a ∈ Mv.filter (fun a => key a = k), F a ≤
      2 * a₀ * ∑ a ∈ Mv.filter (fun a => key a = k), L[a].weight := by
    intro k hk
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 hk
    have hmv0 := (Finset.mem_filter.1 ha0).2
    have hfate0 := hJc a0 hmv0
    set J0 := Jc a0 with hJ0
    set A0 := S3.co.grp L[a0].host with hA0
    obtain ⟨hG0, hsub0, hJB0⟩ := pl.moved_between a0 J0 hfate0
    obtain ⟨hBg, hBh⟩ := bof_facts S3 hL (hmem a0) hG0
    have hBsub : S3.Bof L[a0] ⊆ A0 := (Subdivision.mem_dyadicGrid.1 hBg).1
    have hJA : J0 ⊆ A0 := hJB0.trans hBsub
    have hallowed : ∀ a : Fin L.length, pl.fate a = Paper.Fate.moved J0 →
        Paper.IsDyadicIn P J0 ∧ L[a].host ⊆ J0 ∧
          Paper.Admissible b C₀ J0 L[a].center (Paper.maxLen b J0 L[a].center) := by
      intro a h
      have := pl.allowed a
      rw [h] at this
      exact this
    have hJd : Paper.IsDyadicIn P J0 := (hallowed a0 hfate0).1
    have hJgrid : J0 ∈ dyadicGrid P :=
      Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn hJd, hJd⟩
    have hclassEq : Mv.filter (fun a => key a = key a0) = Finset.univ.filter
        (fun a => pl.fate a = Paper.Fate.moved J0 ∧ S3.co.grp L[a].host = A0) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMv, hkey, Prod.mk.injEq]
      constructor
      · rintro ⟨hm1, hj1, hg1⟩
        refine ⟨?_, hg1⟩
        rw [hJc a hm1, hj1]
      · rintro ⟨hf, hg1⟩
        have hm1 : ∃ J, pl.fate a = Paper.Fate.moved J := ⟨J0, hf⟩
        refine ⟨hm1, ?_, hg1⟩
        have := (hJc a hm1).symm.trans hf
        exact Paper.Fate.moved.inj this
    rw [hclassEq]
    have hkey2 := class_bound S3 hm hC₀ ha₀ ha₀1 hv hL hsite p hpstar
      (fun a => pl.fate a = Paper.Fate.moved J0 ∧ S3.co.grp L[a].host = A0)
      (S3.mo.good_sub hG0.2.2) hJA hJd
      (S3.co.test _ hG0.1 hG0.2.1 J0 hJgrid hsub0 hJA)
      (fun a => Paper.maxLen b J0 L[a].center) (fun a ha => (hallowed a ha.1).2.2) (by
        have := pl.moved_collection a0 J0 hfate0
        rw [← Finset.sum_filter] at this
        exact this)
    refine le_trans (le_of_eq ?_) hkey2
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hf, hg⟩ := (Finset.mem_filter.1 ha).2
    simp only [hF, finalLen, hf, hg]
    rfl
  calc _ ≤ ∑ k ∈ Mv.image key, 2 * a₀ * ∑ a ∈ Mv.filter (fun a => key a = k), L[a].weight :=
        Finset.sum_le_sum hclass
    _ = 2 * a₀ * ∑ a ∈ Mv, L[a].weight := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (s := Mv) (t := Mv.image key)
          (g := key) (fun a ha => Finset.mem_image_of_mem key ha)]
    _ ≤ 2 * a₀ * ∑ a : Fin L.length, L[a].weight := by
        have h2 : (0 : ℝ) ≤ 2 * a₀ := by linarith
        refine mul_le_mul_of_nonneg_left ?_ h2
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun a _ _ => hw a
    _ ≤ 2 * a₀ * P.card := by
        have h2 : (0 : ℝ) ≤ 2 * a₀ := by linarith
        exact mul_le_mul_of_nonneg_left (total_weight_le hL hsite) h2

theorem interval_of_dyadicIn {I : Finset ℤ} (hd : Paper.IsDyadicIn P I) :
    ∃ l h : ℤ, I = Finset.Icc l h := by
  obtain ⟨l, t, h⟩ := OneIncDyadic.exists_Icc_of_mem_dyadicGrid
    (Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn hd, hd⟩)
  exact ⟨l, l + 2 ^ t - 1, h⟩

theorem intAverage_zero {b : Fin m → ℤ} (hb : ∀ i, b i = 0) (v : Fin m → ℤ → ℝ) {N : ℕ}
    (hN : 0 < N) (x : ℤ) : Paper.intAverage b v N x = ∏ i, v i x := by
  unfold Paper.intAverage
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp [hb]
  field_simp

theorem pointwise_moved {x : ℝ} {c : Prop} [Decidable c] {d : Prop} [Decidable d] (h : c → d)
    (hx : 0 ≤ x) : (if c then x else 0) ≤ (if d then x else 0) := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · exact hx
  · exact le_rfl

open Classical in
/-- Second and fourth comparisons: `(model)` at lengths `lens`. -/
theorem moved_model (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    (p p' : ℝ) (pl : Plan S3 p p') (lens : Fin L.length → ℕ)
    (hlens : ∀ a : Fin L.length, (L[a].host ∈ S3.Hs ∧ L[a].host ∉ S3.co.stopped) →
      ∀ i, L[a].center + b i * lens a ∈ S3.co.grp L[a].host) :
    ∑ a : Fin L.length, (if ∃ J, pl.fate a = Paper.Fate.moved J then L[a].weight *
        |Paper.intAverage b (S3.co.g (S3.co.grp L[a].host)) (lens a) L[a].center -
          Paper.intAverage b (S3.mo.W (S3.co.grp L[a].host)).W (lens a) L[a].center| else 0) ≤
      a₀ * P.card := by
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (S3.mo.model lens hlens)
  have hw : 0 ≤ L[a].weight := (hL _ (List.getElem_mem a.2)).2.2.2.le
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (pl.moved_between a h1.choose h1.choose_spec).1 h2
  · exact mul_nonneg hw (abs_nonneg _)
  · exact le_rfl

open Classical in
/-- Third comparison: `(trans)`. -/
theorem moved_trans (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    (p p' : ℝ) (pl : Plan S3 p p') (lens : Fin L.length → ℕ)
    (hlens : ∀ a : Fin L.length, S3.Grouped L[a] → L[a].len ≤ lens a ∧
      lens a ≤ (S3.Bof L[a]).card ∧ ∀ i, L[a].center + b i * lens a ∈ S3.co.grp L[a].host) :
    ∑ a : Fin L.length, (if ∃ J, pl.fate a = Paper.Fate.moved J then L[a].weight *
        |Paper.intAverage b (S3.mo.W (S3.co.grp L[a].host)).W L[a].len L[a].center -
          Paper.intAverage b (S3.mo.W (S3.co.grp L[a].host)).W (lens a) L[a].center| else 0) ≤
      a₀ * P.card := by
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (S3.trans lens hlens)
  have hw : 0 ≤ L[a].weight := (hL _ (List.getElem_mem a.2)).2.2.2.le
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (pl.moved_between a h1.choose h1.choose_spec).1 h2
  · exact mul_nonneg hw (abs_nonneg _)
  · exact le_rfl

open Classical in
theorem moved_old_hosts (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀)
    (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) (hv : ∀ i, ∀ y ∈ P, |v i y| ≤ 1)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) (p p' : ℝ)
    (hpstar : pstar = oiPstar m C₀ a₀ p)
    (hdens : ∀ I ∈ Paper.occupiedHosts L, Real.exp (-p) ≤ density L I) (pl : Plan S3 p p') :
    ∑ a : Fin L.length, (if ∃ J, pl.fate a = Paper.Fate.moved J then L[a].weight *
        |Paper.intAverage b v L[a].len L[a].center -
          Paper.intAverage b (S3.co.g (S3.co.grp L[a].host)) L[a].len L[a].center| else 0) ≤
      2 * a₀ * P.card := by
  refine le_trans (Finset.sum_le_sum fun a _ => ?_)
    (old_hosts_bound S3 hm hC₀ ha₀ ha₀1 hv hL hsite p hpstar hdens)
  have hw : 0 ≤ L[a].weight := (hL _ (List.getElem_mem a.2)).2.2.2.le
  exact pointwise_moved (fun h => (pl.moved_between a h.choose h.choose_spec).1)
    (mul_nonneg hw (abs_nonneg _))

theorem five_chain (X0 X1 X2 X3 X4 X5 w : ℝ) (hw : 0 ≤ w) :
    w * |X0 - X5| ≤ w * |X0 - X1| + w * |X1 - X2| + w * |X2 - X3| + w * |X4 - X3| +
      w * |X5 - X4| := by
  have h : |X0 - X5| ≤ |X0 - X1| + |X1 - X2| + |X2 - X3| + |X4 - X3| + |X5 - X4| := by
    have e1 := abs_sub_le X0 X1 X5
    have e2 := abs_sub_le X1 X2 X5
    have e3 := abs_sub_le X2 X3 X5
    have e4 := abs_sub_le X3 X4 X5
    rw [abs_sub_comm X3 X4] at e4
    rw [abs_sub_comm X4 X5] at e4
    linarith
  calc w * |X0 - X5| ≤ w * (|X0 - X1| + |X1 - X2| + |X2 - X3| + |X4 - X3| + |X5 - X4|) :=
        mul_le_mul_of_nonneg_left h hw
    _ = _ := by ring

open Classical in
theorem pointwise_cost (b : Fin m → ℤ) (v g W : Fin m → ℤ → ℝ) (e : Paper.Entry) (f : Paper.Fate)
    (hw : 0 ≤ e.weight) :
    (if ∃ J, f = Paper.Fate.moved J then f.cost b v e else 0) ≤
      (if ∃ J, f = Paper.Fate.moved J then e.weight *
        |Paper.intAverage b v e.len e.center - Paper.intAverage b g e.len e.center| else 0) +
      (if ∃ J, f = Paper.Fate.moved J then e.weight *
        |Paper.intAverage b g e.len e.center - Paper.intAverage b W e.len e.center| else 0) +
      (if ∃ J, f = Paper.Fate.moved J then e.weight *
        |Paper.intAverage b W e.len e.center -
          Paper.intAverage b W (finalLen b e f) e.center| else 0) +
      (if ∃ J, f = Paper.Fate.moved J then e.weight *
        |Paper.intAverage b g (finalLen b e f) e.center -
          Paper.intAverage b W (finalLen b e f) e.center| else 0) +
      (if ∃ J, f = Paper.Fate.moved J then e.weight *
        |Paper.intAverage b v (finalLen b e f) e.center -
          Paper.intAverage b g (finalLen b e f) e.center| else 0) := by
  by_cases h : ∃ J, f = Paper.Fate.moved J
  · obtain ⟨J, rfl⟩ := h
    have hmv : ∃ J', Paper.Fate.moved J = Paper.Fate.moved J' := ⟨J, rfl⟩
    simp only [hmv, ite_true]
    change e.weight * |Paper.intAverage b v e.len e.center -
        Paper.intAverage b v (Paper.maxLen b J e.center) e.center| ≤ _
    exact five_chain (Paper.intAverage b v e.len e.center) (Paper.intAverage b g e.len e.center)
      (Paper.intAverage b W e.len e.center)
      (Paper.intAverage b W (finalLen b e (Paper.Fate.moved J)) e.center)
      (Paper.intAverage b g (finalLen b e (Paper.Fate.moved J)) e.center)
      (Paper.intAverage b v (finalLen b e (Paper.Fate.moved J)) e.center) e.weight hw
  · simp only [h, ite_false]
    linarith

end OneIncCost

open OneIncCost

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

open Classical in
/-- (C13) the movement cost, by the five comparisons `(twoends)`, `(model)`, `(trans)`, `(model)`,
`(twoends)`. -/
theorem movement_cost (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀) (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1)
    (hv : ∀ i, ∀ y ∈ P, |v i y| ≤ 1) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    (hsite : Paper.SiteCondition P L) (p p' : ℝ) (hp' : p' ≤ p)
    (hpstar : pstar = oiPstar m C₀ a₀ p)
    (hdens : ∀ I ∈ Paper.occupiedHosts L, Real.exp (-p) ≤ density L I)
    (pl : Plan S3 p p') :
    ∑ a, (if ∃ J, pl.fate a = Paper.Fate.moved J then (pl.fate a).cost b v L[a] else 0) ≤
      7 * a₀ * P.card := by
  have _ := hP
  have _ := hp'
  have hmem : ∀ a : Fin L.length, L[a] ∈ L := fun a => List.getElem_mem a.2
  have hw : ∀ a : Fin L.length, 0 ≤ L[a].weight := fun a => (hL _ (hmem a)).2.2.2.le
  have hPc : 0 ≤ 7 * a₀ * P.card := by positivity
  have hallowed : ∀ (a : Fin L.length) (J : Finset ℤ), pl.fate a = Paper.Fate.moved J →
      Paper.IsDyadicIn P J ∧ L[a].host ⊆ J ∧
        Paper.Admissible b C₀ J L[a].center (Paper.maxLen b J L[a].center) := by
    intro a J h
    have := pl.allowed a
    rw [h] at this
    exact this
  by_cases hb : ∃ i, b i ≠ 0
  swap
  · push Not at hb
    have h0 : ∀ a : Fin L.length, (if ∃ J, pl.fate a = Paper.Fate.moved J then
        (pl.fate a).cost b v L[a] else 0) = 0 := by
      intro a
      by_cases h : ∃ J, pl.fate a = Paper.Fate.moved J
      · obtain ⟨J, hJ⟩ := h
        have h1 := (hL _ (hmem a)).2.2.1.1
        have h2 := (hallowed a J hJ).2.2.1
        have hmv : ∃ J, pl.fate a = Paper.Fate.moved J := ⟨J, hJ⟩
        simp only [hmv, ite_true]
        rw [hJ]
        simp only [Paper.Fate.cost, intAverage_zero hb v h1, intAverage_zero hb v h2, sub_self,
          abs_zero, mul_zero]
      · simp only [h, ite_false]
    simp only [h0, Finset.sum_const_zero]
    exact hPc
  obtain ⟨i0, hi0⟩ := hb
  have hadmL : ∀ a : Fin L.length,
      Paper.Admissible b C₀ L[a].host L[a].center L[a].len := fun a => (hL _ (hmem a)).2.2.1
  have hlen_host : ∀ a : Fin L.length, L[a].len ≤ L[a].host.card := fun a =>
    admissible_le_card (interval_of_dyadicIn (hL _ (hmem a)).2.1) (hadmL a) i0 hi0
  have hmoved : ∀ (a : Fin L.length) (J : Finset ℤ), pl.fate a = Paper.Fate.moved J →
      S3.Grouped L[a] ∧ L[a].host ⊆ J ∧ J ⊆ S3.Bof L[a] ∧ S3.Bof L[a] ⊆ S3.co.grp L[a].host ∧
        L[a].host ⊆ S3.Bof L[a] := by
    intro a J h
    obtain ⟨hG, hsub, hJB⟩ := pl.moved_between a J h
    obtain ⟨hBg, hBh⟩ := bof_facts S3 hL (hmem a) hG
    exact ⟨hG, hsub, hJB, (Subdivision.mem_dyadicGrid.1 hBg).1, hBh⟩
  have hgrp : ∀ a : Fin L.length, (L[a].host ∈ S3.Hs ∧ L[a].host ∉ S3.co.stopped) →
      L[a].host ⊆ S3.co.grp L[a].host := fun a h => (S3.co.grp_mem _ h.1 h.2).2
  -- membership of the sampled points in the group
  have hmemLf : ∀ a : Fin L.length, (L[a].host ∈ S3.Hs ∧ L[a].host ∉ S3.co.stopped) →
      ∀ i, L[a].center + b i * (finalLen b L[a] (pl.fate a) : ℕ) ∈ S3.co.grp L[a].host := by
    intro a h i
    rcases hfa : pl.fate a with _ | _ | J
    · exact hgrp a h ((hadmL a).2.2.1 i)
    · exact hgrp a h ((hadmL a).2.2.1 i)
    · obtain ⟨-, -, hJB, hBsub, -⟩ := hmoved a J hfa
      exact hBsub (hJB ((hallowed a J hfa).2.2.2.2.1 i))
  have h2 := moved_model S3 hL p p' pl (fun a => L[a].len) (fun a h i => hgrp a h
    ((hadmL a).2.2.1 i))
  have h4 := moved_model S3 hL p p' pl (fun a => finalLen b L[a] (pl.fate a)) hmemLf
  have h3 := moved_trans S3 hL p p' pl (fun a => finalLen b L[a] (pl.fate a)) (by
    intro a hG
    have hh : L[a].host ∈ S3.Hs ∧ L[a].host ∉ S3.co.stopped := ⟨hG.1, hG.2.1⟩
    refine ⟨?_, ?_, hmemLf a hh⟩
    · rcases hfa : pl.fate a with _ | _ | J
      · exact le_rfl
      · exact le_rfl
      · obtain ⟨-, hsub, -⟩ := hmoved a J hfa
        exact Nat.le_findGreatest ((hlen_host a).trans (Finset.card_le_card hsub))
          (fun i => hsub ((hadmL a).2.2.1 i))
    · obtain ⟨-, hBh⟩ := bof_facts S3 hL (hmem a) hG
      rcases hfa : pl.fate a with _ | _ | J
      · exact (hlen_host a).trans (Finset.card_le_card hBh)
      · exact (hlen_host a).trans (Finset.card_le_card hBh)
      · obtain ⟨-, -, hJB, -⟩ := hmoved a J hfa
        exact (Nat.findGreatest_le _).trans (Finset.card_le_card hJB))
  have h1 := moved_old_hosts S3 hm hC₀ ha₀ ha₀1 hv hL hsite p p' hpstar hdens pl
  have h5 := dest_cost S3 hm hC₀ ha₀ ha₀1 hv hL hsite p p' hpstar pl
  beta_reduce at h2 h3 h4
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
    pointwise_cost b v (S3.co.g (S3.co.grp L[a].host)) (S3.mo.W (S3.co.grp L[a].host)).W L[a]
      (pl.fate a) (hw a))
  simp only [Finset.sum_add_distrib] at hsum
  linarith

end MultilinearJumps

end
