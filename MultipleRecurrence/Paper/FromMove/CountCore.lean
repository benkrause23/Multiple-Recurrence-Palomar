module

public import MultipleRecurrence.Paper.FromMove.CountRetained
public import MultipleRecurrence.Paper.FromMove.CountLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Counting retained pairs: the pointwise counting argument
Items (retained pairs with the fates of their endpoints) and the counting argument of source
lines 171–180: lost pairs, crossings of boundaries, and unchanged endpoints. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps.FromMove

open MultilinearJumps.Paper

variable {m : ℕ}

/-- A retained pair at a site, with the fates of its two endpoints. -/
structure Itm where
  /-- the site -/
  x : ℤ
  /-- the shorter length -/
  u : ℕ
  /-- the longer length -/
  v : ℕ
  /-- the fate of the entry of `u` -/
  fu : Fate
  /-- the fate of the entry of `v` -/
  fv : Fate

/-- The entry of the first endpoint. -/
def Itm.entU (b : Fin m → ℤ) (w : ℝ) (it : Itm) : Entry :=
  ⟨it.x, assignedInterval (bStar b) it.u it.x, it.u, w⟩

/-- The entry of the second endpoint. -/
def Itm.entV (b : Fin m → ℤ) (w : ℝ) (it : Itm) : Entry :=
  ⟨it.x, assignedInterval (bStar b) it.v it.x, it.v, w⟩

/-- The entry after a non-deleting fate. -/
def finE (b : Fin m → ℤ) (e : Entry) : Fate → Entry
  | .deleted => e
  | .kept => e
  | .moved J => { e with host := J, len := maxLen b J e.center }

lemma finE_center (b : Fin m → ℤ) (e : Entry) (f : Fate) : (finE b e f).center = e.center := by
  cases f <;> rfl

lemma result_of_ne (b : Fin m → ℤ) (e : Entry) {f : Fate} (h : f ≠ .deleted) :
    f.result b e = some (finE b e f) := by
  cases f <;> simp_all [Fate.result, finE]

/-- The first final entry of an item. -/
def Itm.finU (b : Fin m → ℤ) (w : ℝ) (it : Itm) : Entry := finE b (it.entU b w) it.fu

/-- The second final entry of an item. -/
def Itm.finV (b : Fin m → ℤ) (w : ℝ) (it : Itm) : Entry := finE b (it.entV b w) it.fv

/-- The entries of an item surviving its fates. -/
def Itm.blk (b : Fin m → ℤ) (w : ℝ) (it : Itm) : List Entry :=
  (it.fu.result b (it.entU b w)).toList ++ (it.fv.result b (it.entV b w)).toList

/-- The list of entries after applying the fates. -/
def finalList (b : Fin m → ℤ) (w : ℝ) (Pl : List Itm) : List Entry :=
  Pl.flatMap (Itm.blk b w)

/-- The cost of an item. -/
noncomputable def Itm.cost (b : Fin m → ℤ) (vf : Fin m → ℤ → ℝ) (w : ℝ) (it : Itm) : ℝ :=
  it.fu.cost b vf (it.entU b w) + it.fv.cost b vf (it.entV b w)

lemma Fate.cost_nonneg' (b : Fin m → ℤ) (vf : Fin m → ℤ → ℝ) (e : Entry) (f : Fate)
    (hw : 0 < e.weight) : 0 ≤ f.cost b vf e := by
  cases f
  · exact hw.le
  · exact le_refl _
  · exact mul_nonneg hw.le (abs_nonneg _)

lemma Itm.cost_nonneg (b : Fin m → ℤ) (vf : Fin m → ℤ → ℝ) {w : ℝ} (hw : 0 < w) (it : Itm) :
    0 ≤ it.cost b vf w :=
  add_nonneg (Fate.cost_nonneg' b vf _ _ hw) (Fate.cost_nonneg' b vf _ _ hw)

lemma endpoint_of_cost_lt (b : Fin m → ℤ) (vf : Fin m → ℤ → ℝ) (e : Entry) (f : Fate) {k : ℕ}
    (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ≤ 4)
    (hw : e.weight = 1 / (2 * k)) (h : f.cost b vf e < lam / (8 * k)) :
    f ≠ .deleted ∧
      |intAverage b vf (finE b e f).len e.center - intAverage b vf e.len e.center| < lam / 4 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hw8 : e.weight * (8 * k) = 4 := by rw [hw]; field_simp; norm_num
  cases f with
  | deleted =>
      exfalso
      simp only [Fate.cost] at h
      rw [lt_div_iff₀ (by positivity)] at h
      linarith
  | kept =>
      refine ⟨by simp, ?_⟩
      simp only [finE, sub_self, abs_zero]
      by_contra hc
      simp only [Fate.cost] at h
      have : 0 < lam / (8 * k) := by
        exact lt_of_le_of_lt le_rfl h
      have : 0 < lam := by
        have := mul_pos this (by positivity : (0 : ℝ) < 8 * k)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      linarith
  | moved J =>
      refine ⟨by simp, ?_⟩
      simp only [Fate.cost] at h
      rw [lt_div_iff₀ (by positivity)] at h
      simp only [finE]
      rw [abs_sub_comm]
      have h2 : e.weight * |intAverage b vf e.len e.center -
          intAverage b vf (maxLen b J e.center) e.center| * (8 * k) < lam := h
      have h3 : 4 * |intAverage b vf e.len e.center -
          intAverage b vf (maxLen b J e.center) e.center| < lam := by
        nlinarith
      linarith

lemma length_split {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    l.length = (l.filter p).length + (l.filter fun a ↦ ¬ p a).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases h : p a <;> simp [h, decide_not] at ih ⊢ <;> omega

lemma fibre_bound_pairs (l : List (ℕ × ℕ)) {lam C0 N : ℝ} (hlam : 0 < lam) (hC0 : 1 < C0)
    (hN : 0 < N) (hchain : l.Pairwise fun a b ↦ a.2 ≤ b.1)
    (hpos : ∀ a ∈ l, 0 < a.1 ∧ a.1 < a.2)
    (hlog : ∀ a ∈ l, lam / 2 < Real.log ((a.2 : ℝ) / a.1))
    (hend : ∀ a ∈ l, (N ≤ C0 * a.1 ∧ (a.1 : ℝ) ≤ N) ∨ (N ≤ C0 * a.2 ∧ (a.2 : ℝ) ≤ N)) :
    (l.length : ℝ) ≤ 2 + 2 * lam⁻¹ * Real.log C0 := by
  classical
  set inR : ℕ → Prop := fun n ↦ N ≤ C0 * n ∧ (n : ℝ) ≤ N with hinR
  set p : ℕ × ℕ → Prop := fun a ↦ inR a.1 ∧ inR a.2 with hp
  set q : ℕ × ℕ → Prop := fun a ↦ ¬ inR a.1 ∧ inR a.2 with hq
  set r : ℕ × ℕ → Prop := fun a ↦ inR a.1 ∧ ¬ inR a.2 with hr
  have h3 := length_le_three l p q r (by
    intro a ha
    have := hend a ha
    by_cases h1 : inR a.1 <;> by_cases h2 : inR a.2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact absurd this (by simp only [hinR] at h1 h2 ⊢; tauto))
  have hq1 : (l.filter q).length ≤ 1 := by
    apply length_le_one_of_pairwise
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.sublist List.filter_sublist hchain)
    intro a b ha hb hab
    simp only [List.mem_filter, decide_eq_true_eq, hq, hinR] at ha hb
    have hbpos := hpos b hb.1
    have hapos := hpos a ha.1
    have hab' : (a.2 : ℝ) ≤ b.1 := by exact_mod_cast hab
    have h1 : (b.1 : ℝ) < b.2 := by exact_mod_cast hbpos.2
    have hC : 0 < C0 := by linarith
    have : C0 * b.1 < N := by
      by_contra hcon
      exact hb.2.1 ⟨not_lt.1 hcon, by linarith [hb.2.2.2]⟩
    nlinarith [ha.2.2.1, mul_le_mul_of_nonneg_left hab' hC.le]
  have hr1 : (l.filter r).length ≤ 1 := by
    apply length_le_one_of_pairwise
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.sublist List.filter_sublist hchain)
    intro a b ha hb hab
    simp only [List.mem_filter, decide_eq_true_eq, hr, hinR] at ha hb
    have hapos := hpos a ha.1
    have hab' : (a.2 : ℝ) ≤ b.1 := by exact_mod_cast hab
    have h1 : (a.1 : ℝ) < a.2 := by exact_mod_cast hapos.2
    have hC : 0 < C0 := by linarith
    have hNa : N < a.2 := by
      by_contra hcon
      exact ha.2.2 ⟨by nlinarith [ha.2.1.1, mul_le_mul_of_nonneg_left h1.le hC.le], not_lt.1 hcon⟩
    linarith [hb.2.1.2]
  have hp1 : ((l.filter p).length : ℝ) ≤ 2 * lam⁻¹ * Real.log C0 := by
    set F := l.filter p with hF
    have hFl : F.Pairwise fun a b ↦ a.2 ≤ b.1 :=
      List.Pairwise.sublist List.filter_sublist hchain
    have hmem : ∀ a ∈ F, a ∈ l ∧ p a := by
      intro a ha
      simpa [hF, List.mem_filter] using ha
    have hC : 0 < C0 := by linarith
    have hNC : 0 < N / C0 := div_pos hN hC
    have hsum := chain_log_sum F hFl (fun a ha ↦ ⟨(hpos a (hmem a ha).1).1,
        (hpos a (hmem a ha).1).2.le⟩) (N / C0) N hNC (by
          rw [div_le_iff₀ hC]; nlinarith) (fun a ha ↦ by
          have := (hmem a ha).2.1.1
          rw [div_le_iff₀ hC]; linarith) (fun a ha ↦ (hmem a ha).2.2.2)
    have hlen := length_mul_le_sum (F.map fun a ↦ Real.log ((a.2 : ℝ) / a.1)) (lam / 2) (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact (hlog a (hmem a ha).1).le)
    rw [List.length_map] at hlen
    have hlogC : Real.log N - Real.log (N / C0) = Real.log C0 := by
      rw [Real.log_div hN.ne' hC.ne']; ring
    have h4 : (F.length : ℝ) * lam ≤ 2 * Real.log C0 := by linarith
    calc (F.length : ℝ) = F.length * lam * lam⁻¹ := by field_simp
      _ ≤ 2 * Real.log C0 * lam⁻¹ := by gcongr
      _ = 2 * lam⁻¹ * Real.log C0 := by ring
  have h3' : (l.length : ℝ) ≤ (l.filter p).length + (l.filter q).length + (l.filter r).length := by
    exact_mod_cast h3
  have hq1' : ((l.filter q).length : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hr1' : ((l.filter r).length : ℝ) ≤ 1 := by exact_mod_cast hr1
  linarith

lemma good_item (b : Fin m → ℤ) (vf : Fin m → ℤ → ℝ) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam4 : lam ≤ 4) (it : Itm) (hnb : ¬ (lam / (8 * k) ≤ it.cost b vf (1 / (2 * k)))) :
    it.fu ≠ .deleted ∧ it.fv ≠ .deleted ∧
      |intAverage b vf (it.finU b (1 / (2 * k))).len it.x - intAverage b vf it.u it.x| < lam / 4 ∧
      |intAverage b vf (it.finV b (1 / (2 * k))).len it.x - intAverage b vf it.v it.x| <
        lam / 4 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hwpos : (0 : ℝ) < 1 / (2 * k) := by positivity
  have h0 := Fate.cost_nonneg' b vf (it.entU b (1 / (2 * k))) it.fu hwpos
  have h1 := Fate.cost_nonneg' b vf (it.entV b (1 / (2 * k))) it.fv hwpos
  have hsum : it.fu.cost b vf (it.entU b (1 / (2 * k))) +
      it.fv.cost b vf (it.entV b (1 / (2 * k))) < lam / (8 * k) := not_le.1 hnb
  have a1 := endpoint_of_cost_lt b vf (it.entU b (1 / (2 * k))) it.fu hk hlam4 rfl (by linarith)
  have a2 := endpoint_of_cost_lt b vf (it.entV b (1 / (2 * k))) it.fv hk hlam4 rfl (by linarith)
  exact ⟨a1.1, a2.1, a1.2, a2.2⟩

lemma blk_good (b : Fin m → ℤ) (w : ℝ) (it : Itm) (h1 : it.fu ≠ .deleted)
    (h2 : it.fv ≠ .deleted) : it.blk b w = [it.finU b w, it.finV b w] := by
  simp [Itm.blk, result_of_ne b _ h1, result_of_ne b _ h2, Itm.finU, Itm.finV]

lemma same_host_kept (b : Fin m → ℤ) (vf : Fin m → ℤ → ℝ) (e e' : Entry) (f g : Fate) (x : ℤ)
    (hx : e.center = x) (hx' : e'.center = x) (hf : f ≠ .deleted) (hg : g ≠ .deleted)
    {lam : ℝ} (hlam : 0 < lam) (hhost : (finE b e f).host = (finE b e' g).host)
    (hdiff : lam / 2 < |intAverage b vf (finE b e' g).len x - intAverage b vf (finE b e f).len x|) :
    f = .kept ∨ g = .kept := by
  cases f with
  | deleted => exact absurd rfl hf
  | kept => exact Or.inl rfl
  | moved J =>
    cases g with
    | deleted => exact absurd rfl hg
    | kept => exact Or.inr rfl
    | moved J' =>
      exfalso
      simp only [finE] at hhost hdiff
      subst hhost
      rw [hx, hx', sub_self, abs_zero] at hdiff
      linarith

open Classical in
theorem core_count (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) (vf : Fin m → ℤ → ℝ)
    {K k : ℕ} (hk : 1 ≤ k) {lam η C : ℝ} (hlam : 0 < lam) (hlam2 : lam ≤ 2) (hη : 0 < η)
    (Pl : List Itm)
    (hret : ∀ it ∈ Pl, Retained b it.x (it.u, it.v))
    (hpos : ∀ it ∈ Pl, 1 ≤ it.u ∧ it.u < it.v)
    (hchain : Pl.Pairwise fun a a' ↦ a.x = a'.x → a.v ≤ a'.u)
    (hjump : ∀ it ∈ Pl, lam < |intAverage b vf it.v it.x - intAverage b vf it.u it.x|)
    (hlog : ∀ it ∈ Pl, |intAverage b vf it.v it.x - intAverage b vf it.u it.x| ≤
        2 * Real.log ((it.v : ℝ) / it.u))
    (hmovU : ∀ it ∈ Pl, ∀ J, it.fu = Fate.moved J → it.x ∈ J)
    (hmovV : ∀ it ∈ Pl, ∀ J, it.fv = Fate.moved J → it.x ∈ J)
    (hcost : (Pl.map (Itm.cost b vf (1 / (2 * k)))).sum ≤ η * 2 ^ K)
    (hord : (finalList b (1 / (2 * k)) Pl).Pairwise fun a a' ↦
      a.center = a'.center → a.host ⊆ a'.host)
    (hpack : ∑ I ∈ occupiedHosts (finalList b (1 / (2 * k)) Pl), (I.card : ℝ) ≤
      (2 + η⁻¹) ^ C * 2 ^ K) :
    (Pl.length : ℝ) ≤ 8 * k * η * 2 ^ K / lam +
      (3 + 4 * lam⁻¹ * Real.log (32 * bStar b)) * (2 + η⁻¹) ^ C * 2 ^ K := by
  set w : ℝ := 1 / (2 * k) with hw
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hwpos : 0 < w := by positivity
  have hbs := one_le_bStar hm b hb0
  have hbsR : (1 : ℝ) ≤ bStar b := by exact_mod_cast hbs
  set C0 : ℝ := 32 * bStar b with hC0
  have hC0' : 1 < C0 := by rw [hC0]; linarith
  have hlogC0 : 0 ≤ Real.log C0 := Real.log_nonneg hC0'.le
  set X : ℝ := (2 + η⁻¹) ^ C * 2 ^ K with hX
  have hXpos : 0 ≤ X := by positivity
  set ft := finalList b w Pl with hft
  -- centers
  have hcU : ∀ it : Itm, (it.finU b w).center = it.x := fun it ↦ by
    simp only [Itm.finU, finE_center]; rfl
  have hcV : ∀ it : Itm, (it.finV b w).center = it.x := fun it ↦ by
    simp only [Itm.finV, finE_center]; rfl
  -- final entries in the list
  have hmemU : ∀ it ∈ Pl, it.fu ≠ .deleted → it.finU b w ∈ ft := by
    intro it hit hfu
    simp only [hft, finalList, List.mem_flatMap]
    exact ⟨it, hit, by simp [Itm.blk, result_of_ne b _ hfu, Itm.finU]⟩
  have hmemV : ∀ it ∈ Pl, it.fv ≠ .deleted → it.finV b w ∈ ft := by
    intro it hit hfv
    simp only [hft, finalList, List.mem_flatMap]
    exact ⟨it, hit, by simp [Itm.blk, result_of_ne b _ hfv, Itm.finV]⟩
  have hxU : ∀ it ∈ Pl, it.x ∈ (it.finU b w).host := by
    intro it hit
    unfold Itm.finU
    cases hf : it.fu with
    | deleted => exact mem_assigned_self _ _ _
    | kept => exact mem_assigned_self _ _ _
    | moved J => exact hmovU it hit J hf
  have hxV : ∀ it ∈ Pl, it.x ∈ (it.finV b w).host := by
    intro it hit
    unfold Itm.finV
    cases hf : it.fv with
    | deleted => exact mem_assigned_self _ _ _
    | kept => exact mem_assigned_self _ _ _
    | moved J => exact hmovV it hit J hf
  -- host order
  have hP := List.pairwise_flatMap.1 hord
  have hpair : ∀ it ∈ Pl, it.fu ≠ .deleted → it.fv ≠ .deleted →
      (it.finU b w).host ⊆ (it.finV b w).host := by
    intro it hit h1 h2
    have := hP.1 it hit
    rw [blk_good b w it h1 h2, List.pairwise_pair] at this
    exact this (by rw [hcU, hcV])
  have hcross : Pl.Pairwise (fun it it' ↦ it.fu ≠ .deleted → it.fv ≠ .deleted →
      it'.fu ≠ .deleted → it'.fv ≠ .deleted → it.x = it'.x →
      (it.finV b w).host ⊆ (it'.finU b w).host) := by
    refine List.Pairwise.imp_of_mem ?_ hP.2
    intro a a' ha ha' h h1 h2 h3 h4 hx
    rw [blk_good b w a h1 h2, blk_good b w a' h3 h4] at h
    exact h _ (by simp) _ (by simp) (by rw [hcV, hcU]; exact hx)
  -- the incidence set
  set Inc : Finset (ℤ × Finset ℤ) :=
    (occupiedHosts ft).biUnion (fun I ↦ I.image (fun y ↦ (y, I))) with hInc
  have hIncCard : (Inc.card : ℝ) ≤ X := by
    have h1 : Inc.card ≤ ∑ I ∈ occupiedHosts ft, (I.image (fun y ↦ (y, I))).card :=
      Finset.card_biUnion_le
    have h2 : ∑ I ∈ occupiedHosts ft, (I.image (fun y ↦ (y, I))).card ≤
        ∑ I ∈ occupiedHosts ft, I.card :=
      Finset.sum_le_sum fun I _ ↦ Finset.card_image_le
    have h3 : (Inc.card : ℝ) ≤ ∑ I ∈ occupiedHosts ft, (I.card : ℝ) := by
      exact_mod_cast h1.trans h2
    exact h3.trans hpack
  have hkeyU : ∀ it ∈ Pl, it.fu ≠ .deleted → (it.x, (it.finU b w).host) ∈ Inc := by
    intro it hit hfu
    simp only [hInc, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨(it.finU b w).host, ?_, it.x, hxU it hit, rfl⟩
    simp only [occupiedHosts, List.mem_toFinset, List.mem_map]
    exact ⟨_, hmemU it hit hfu, rfl⟩
  have hkeyV : ∀ it ∈ Pl, it.fv ≠ .deleted → (it.x, (it.finV b w).host) ∈ Inc := by
    intro it hit hfv
    simp only [hInc, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨(it.finV b w).host, ?_, it.x, hxV it hit, rfl⟩
    simp only [occupiedHosts, List.mem_toFinset, List.mem_map]
    exact ⟨_, hmemV it hit hfv, rfl⟩
  -- bad items
  set bad : Itm → Prop := fun it ↦ lam / (8 * k) ≤ it.cost b vf w with hbad_def
  set Gd := Pl.filter (fun it ↦ ¬ bad it) with hGd
  have hGdmem : ∀ it ∈ Gd, it ∈ Pl ∧ ¬ bad it := by
    intro it h
    simpa [hGd, List.mem_filter] using h
  have hbadlen : ((Pl.filter bad).length : ℝ) ≤ 8 * k * η * 2 ^ K / lam := by
    have h1 := length_filter_mul_le_sum Pl (Itm.cost b vf w) (lam / (8 * k)) bad
      (fun it _ ↦ it.cost_nonneg b vf hwpos) (fun it _ h ↦ h)
    have h2 := h1.trans hcost
    rw [le_div_iff₀ hlam]
    calc ((Pl.filter bad).length : ℝ) * lam
        = ((Pl.filter bad).length * (lam / (8 * k))) * (8 * k) := by field_simp
      _ ≤ (η * 2 ^ K) * (8 * k) := by gcongr
      _ = 8 * k * η * 2 ^ K := by ring
  have hgood : ∀ it ∈ Gd, it.fu ≠ .deleted ∧ it.fv ≠ .deleted ∧ lam / 2 <
      |intAverage b vf (it.finV b w).len it.x - intAverage b vf (it.finU b w).len it.x| := by
    intro it hit
    obtain ⟨hitPl, hnb⟩ := hGdmem it hit
    obtain ⟨h1, h2, h3, h4⟩ := good_item b vf hk (by linarith) it hnb
    refine ⟨h1, h2, ?_⟩
    have hj := hjump it hitPl
    set A1 := intAverage b vf (it.finU b w).len it.x
    set A2 := intAverage b vf (it.finV b w).len it.x
    set Au := intAverage b vf it.u it.x
    set Av := intAverage b vf it.v it.x
    have e1 : (Av - Au) = (A2 - A1) + ((A1 - Au) - (A2 - Av)) := by ring
    have e2 := abs_add_le (A2 - A1) ((A1 - Au) - (A2 - Av))
    have e3 := abs_sub (A1 - Au) (A2 - Av)
    rw [← e1] at e2
    linarith
  -- crossing items
  set Cr := Gd.filter (fun it ↦ (it.finU b w).host ≠ (it.finV b w).host) with hCr
  set Sm := Gd.filter (fun it ↦ ¬ ((it.finU b w).host ≠ (it.finV b w).host)) with hSm
  have hsplit : Gd.length = Cr.length + Sm.length := length_split Gd _
  have hCrle : (Cr.length : ℝ) ≤ 1 * Inc.card := by
    refine length_le_of_fibres Cr (fun it ↦ (it.x, (it.finV b w).host)) Inc ?_ 1 ?_
    · intro it hit
      have hg : it ∈ Gd := (List.mem_filter.1 hit).1
      exact hkeyV it (hGdmem it hg).1 (hgood it hg).2.1
    · intro y hy
      have hone : (Cr.filter fun a ↦ (a.x, (a.finV b w).host) = y).length ≤ 1 := by
        apply length_le_one_of_pairwise
        have hsub : (Cr.filter fun a ↦ (a.x, (a.finV b w).host) = y).Sublist Pl :=
          (List.filter_sublist.trans List.filter_sublist).trans List.filter_sublist
        refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.sublist hsub (hchain.and hcross))
        intro a a' ha ha' hr
        simp only [List.mem_filter, decide_eq_true_eq, hCr] at ha ha'
        obtain ⟨⟨hGa, _⟩, hya⟩ := ha
        obtain ⟨⟨hGa', hcr'⟩, hya'⟩ := ha'
        obtain ⟨hPa, _⟩ := hGdmem a hGa
        obtain ⟨hPa', _⟩ := hGdmem a' hGa'
        obtain ⟨d1, d2, _⟩ := hgood a hGa
        obtain ⟨d1', d2', _⟩ := hgood a' hGa'
        have hxx : a.x = a'.x := by
          have := hya.trans hya'.symm
          exact (Prod.mk.inj this).1
        have hh : (a.finV b w).host = (a'.finV b w).host := by
          have := hya.trans hya'.symm
          exact (Prod.mk.inj this).2
        have h5 := hr.2 d1 d2 d1' d2' hxx
        have h6 := hpair a' hPa' d1' d2'
        exact hcr' (Finset.Subset.antisymm h6 (hh ▸ h5))
      exact_mod_cast hone
  have hSmle : (Sm.length : ℝ) ≤ (2 + 2 * lam⁻¹ * Real.log C0) * Inc.card := by
    refine length_le_of_fibres Sm (fun it ↦ (it.x, (it.finU b w).host)) Inc ?_ _ ?_
    · intro it hit
      have hg : it ∈ Gd := (List.mem_filter.1 hit).1
      exact hkeyU it (hGdmem it hg).1 (hgood it hg).1
    · intro y hy
      set Fib := Sm.filter (fun a ↦ (a.x, (a.finU b w).host) = y) with hFib
      have hFmem : ∀ it ∈ Fib, it ∈ Pl ∧ ¬ bad it ∧
          (it.finU b w).host = (it.finV b w).host ∧ it.x = y.1 ∧ (it.finU b w).host = y.2 := by
        intro it hit
        simp only [hFib, hSm, List.mem_filter, decide_eq_true_eq, not_not] at hit
        obtain ⟨⟨hG, hh⟩, hy⟩ := hit
        obtain ⟨hP, hnb⟩ := hGdmem it hG
        exact ⟨hP, hnb, hh, (Prod.mk.inj hy).1, (Prod.mk.inj hy).2⟩
      have hnn : 0 ≤ 2 + 2 * lam⁻¹ * Real.log C0 := by positivity
      by_cases hFe : Fib = []
      · rw [hFe]; simpa using hnn
      · obtain ⟨it0, hit0⟩ := List.exists_mem_of_ne_nil _ hFe
        obtain ⟨hP0, _, _, hx0, hI0⟩ := hFmem it0 hit0
        have hcardpos : 0 < y.2.card := by
          rw [← hI0]
          exact Finset.card_pos.2 ⟨it0.x, hxU it0 hP0⟩
        have hNpos : (0 : ℝ) < (y.2.card : ℝ) := by exact_mod_cast hcardpos
        have hsubF : Fib.Sublist Pl :=
          (List.filter_sublist.trans List.filter_sublist).trans List.filter_sublist
        have hchainF : Fib.Pairwise fun a a' ↦ a.v ≤ a'.u := by
          refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.sublist hsubF hchain)
          intro a a' ha ha' h
          exact h ((hFmem a ha).2.2.2.1.trans (hFmem a' ha').2.2.2.1.symm)
        have key := fibre_bound_pairs (Fib.map fun it ↦ (it.u, it.v)) (lam := lam) (C0 := C0)
          (N := (y.2.card : ℝ)) hlam hC0' hNpos
          (by rw [List.pairwise_map]; exact hchainF)
          (by
            intro a ha
            obtain ⟨it, hit, rfl⟩ := List.mem_map.1 ha
            have := hpos it (hFmem it hit).1
            exact ⟨this.1, this.2⟩)
          (by
            intro a ha
            obtain ⟨it, hit, rfl⟩ := List.mem_map.1 ha
            have hP := (hFmem it hit).1
            have h1 := hjump it hP
            have h2 := hlog it hP
            simp only
            linarith)
          (by
            intro a ha
            obtain ⟨it, hit, rfl⟩ := List.mem_map.1 ha
            obtain ⟨hP, hnb, hh, hx, hI⟩ := hFmem it hit
            have hG : it ∈ Gd := by simp [hGd, List.mem_filter, hP, hnb]
            obtain ⟨d1, d2, d3⟩ := hgood it hG
            have hk3 := same_host_kept b vf (it.entU b w) (it.entV b w) it.fu it.fv it.x rfl rfl
              d1 d2 hlam hh d3
            obtain ⟨hr1, hr2⟩ := hret it hP
            rcases hk3 with hk3 | hk3
            · left
              have hhost : y.2 = assignedInterval (bStar b) it.u it.x := by
                rw [← hI]; simp only [Itm.finU, hk3, finE]; rfl
              have := len_le_card_of_admissible hm b hb0 hr1
              have h2 := hr1.2.2.2
              rw [← hhost] at this h2
              exact ⟨h2, by exact_mod_cast this⟩
            · right
              have hhost : y.2 = assignedInterval (bStar b) it.v it.x := by
                rw [← hI, hh]; simp only [Itm.finV, hk3, finE]; rfl
              have := len_le_card_of_admissible hm b hb0 hr2
              have h2 := hr2.2.2.2
              rw [← hhost] at this h2
              exact ⟨h2, by exact_mod_cast this⟩)
        rw [List.length_map] at key
        exact key
  -- conclusion
  have hlen : Pl.length = (Pl.filter bad).length + (Cr.length + Sm.length) := by
    rw [← hsplit]; exact length_split Pl bad |>.trans (by simp [hGd])
  have hlen' : (Pl.length : ℝ) = (Pl.filter bad).length + (Cr.length + Sm.length) := by
    exact_mod_cast hlen
  have hcoef : 0 ≤ 2 * lam⁻¹ * Real.log C0 := by positivity
  have hfin : (1 * (Inc.card : ℝ) + (2 + 2 * lam⁻¹ * Real.log C0) * Inc.card) ≤
      (3 + 4 * lam⁻¹ * Real.log C0) * X := by
    have h1 : (Inc.card : ℝ) ≤ X := hIncCard
    have h0 : (0 : ℝ) ≤ Inc.card := Nat.cast_nonneg _
    have : 1 * (Inc.card : ℝ) + (2 + 2 * lam⁻¹ * Real.log C0) * Inc.card =
        (3 + 2 * lam⁻¹ * Real.log C0) * Inc.card := by ring
    rw [this]
    calc (3 + 2 * lam⁻¹ * Real.log C0) * (Inc.card : ℝ)
        ≤ (3 + 2 * lam⁻¹ * Real.log C0) * X := by gcongr
      _ ≤ (3 + 4 * lam⁻¹ * Real.log C0) * X := by
          have : 0 ≤ lam⁻¹ * Real.log C0 := by positivity
          nlinarith
  calc (Pl.length : ℝ) = (Pl.filter bad).length + (Cr.length + Sm.length) := hlen'
    _ ≤ 8 * k * η * 2 ^ K / lam + (1 * Inc.card + (2 + 2 * lam⁻¹ * Real.log C0) * Inc.card) := by
        linarith
    _ ≤ 8 * k * η * 2 ^ K / lam + (3 + 4 * lam⁻¹ * Real.log C0) * X := by linarith
    _ = _ := by rw [hX]; ring

end MultilinearJumps.FromMove

end
