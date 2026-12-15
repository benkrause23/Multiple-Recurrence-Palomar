module

public import MultipleRecurrence.Paper.FromMove.CountCore

/-! # Counting retained pairs: building the entry list
Lists of entries built from lists of retained pairs, and the bookkeeping that turns the fates
produced for them into lists of items. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps.FromMove

open MultilinearJumps.Paper

variable {m : ℕ} {α : Type*}

/-- The entry of length `n` at the site `x`, hosted by its assigned interval. -/
def entryOf (bs : ℕ) (w : ℝ) (x : ℤ) (n : ℕ) : Entry :=
  ⟨x, assignedInterval bs n x, n, w⟩

/-- Two entries per pair, in the order of the list of pairs. -/
def baseList (bs : ℕ) (w : ℝ) (ba : α → ℤ × ℕ × ℕ) (Tl : List α) : List Entry :=
  Tl.flatMap fun a ↦ [entryOf bs w (ba a).1 (ba a).2.1, entryOf bs w (ba a).1 (ba a).2.2]

/-- The item of a pair together with the fates of its endpoints. -/
def mkItm (ba : α → ℤ × ℕ × ℕ) (a : α) (pr : Fate × Fate) : Itm :=
  ⟨(ba a).1, (ba a).2.1, (ba a).2.2, pr.1, pr.2⟩

/-- The flat list of fates of a list of pairs of fates. -/
def fatesList (G : List (Fate × Fate)) : List Fate := G.flatMap fun pr ↦ [pr.1, pr.2]

lemma regroup : ∀ (n : ℕ) (F : List Fate), F.length = 2 * n →
    ∃ G : List (Fate × Fate), G.length = n ∧ F = fatesList G
  | 0, F, h => ⟨[], rfl, by
      have : F = [] := List.length_eq_zero_iff.1 (by omega)
      simp [this, fatesList]⟩
  | n + 1, F, h => by
      match F, h with
      | f :: g :: F', h =>
          obtain ⟨G, hG, hF⟩ := regroup n F' (by simp at h; omega)
          exact ⟨(f, g) :: G, by simp [hG], by subst hF; simp [fatesList]⟩

lemma baseList_length (bs : ℕ) (w : ℝ) (ba : α → ℤ × ℕ × ℕ) (Tl : List α) :
    (baseList bs w ba Tl).length = 2 * Tl.length := by
  induction Tl with
  | nil => simp [baseList]
  | cons a Tl ih =>
      simp only [baseList, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

lemma zip_eq (b : Fin m → ℤ) (w : ℝ) (ba : α → ℤ × ℕ × ℕ) :
    ∀ (Tl : List α) (G : List (Fate × Fate)), G.length = Tl.length →
    (baseList (bStar b) w ba Tl).zip (fatesList G) =
      (List.zipWith (mkItm ba) Tl G).flatMap fun it ↦
        [(it.entU b w, it.fu), (it.entV b w, it.fv)]
  | [], G, h => by
      have : G = [] := List.length_eq_zero_iff.1 (by simpa using h)
      simp [this, baseList, fatesList]
  | a :: Tl, [], h => by simp at h
  | a :: Tl, pr :: G, h => by
      have ih := zip_eq b w ba Tl G (by simpa using h)
      simp only [baseList, fatesList, List.flatMap_cons, List.zipWith_cons_cons] at ih ⊢
      rw [List.zip_append (by simp)]
      rw [ih]
      rfl

lemma cost_flat (b : Fin m → ℤ) (vf : Fin m → ℤ → ℝ) (w : ℝ) (Pl : List Itm) :
    ((Pl.flatMap fun it ↦ [(it.entU b w, it.fu), (it.entV b w, it.fv)]).map
      fun p ↦ p.2.cost b vf p.1).sum = (Pl.map (Itm.cost b vf w)).sum := by
  induction Pl with
  | nil => simp
  | cons it Pl ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih, Itm.cost]
      simp [add_assoc]

lemma applyFates_flat (b : Fin m → ℤ) (w : ℝ) (Pl : List Itm) :
    (Pl.flatMap fun it ↦ [(it.entU b w, it.fu), (it.entV b w, it.fv)]).filterMap
      (fun p ↦ p.2.result b p.1) = finalList b w Pl := by
  induction Pl with
  | nil => simp [finalList]
  | cons it Pl ih =>
      simp only [finalList, List.flatMap_cons, List.filterMap_append] at ih ⊢
      rw [ih]
      congr 1
      simp only [Itm.blk, List.filterMap_cons, List.filterMap_nil]
      cases it.fu.result b (it.entU b w) <;> cases it.fv.result b (it.entV b w) <;> simp

lemma hostsOrdered_iff (L : List Entry) :
    HostsOrdered L ↔ L.Pairwise fun a a' ↦ a.center = a'.center → a.host ⊆ a'.host := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    exact h i j hij hj
  · intro h i j hij hj
    exact h i j (hij.trans hj) hj hij

lemma site_sum (bs : ℕ) (w : ℝ) (ba : α → ℤ × ℕ × ℕ) (x : ℤ) (Tl : List α) :
    (((baseList bs w ba Tl).filter fun e ↦ decide (e.center = x)).map Entry.weight).sum =
      2 * w * ((Tl.filter fun a ↦ (ba a).1 = x).length : ℝ) := by
  induction Tl with
  | nil => simp [baseList]
  | cons a Tl ih =>
      simp only [baseList, List.flatMap_cons] at ih ⊢
      rw [List.filter_append, List.map_append, List.sum_append, ih]
      by_cases h : (ba a).1 = x
      · simp [entryOf, h]
        ring
      · simp [entryOf, h]

lemma mem_baseList {bs : ℕ} {w : ℝ} {ba : α → ℤ × ℕ × ℕ} {Tl : List α} {e : Entry}
    (h : e ∈ baseList bs w ba Tl) :
    ∃ a ∈ Tl, e = entryOf bs w (ba a).1 (ba a).2.1 ∨ e = entryOf bs w (ba a).1 (ba a).2.2 := by
  simp only [baseList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, h⟩

lemma assigned_mono {bs N N' : ℕ} (h : N ≤ N') (x : ℤ) :
    assignedInterval bs N x ⊆ assignedInterval bs N' x := by
  have hc : Nat.clog 2 (16 * bs * N) ≤ Nat.clog 2 (16 * bs * N') :=
    Nat.clog_mono_right 2 (by gcongr)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
  intro y hy
  rw [mem_assignedInterval] at hy ⊢
  rw [hd, pow_add]
  set s : ℤ := (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) with hs
  set t : ℤ := (2 : ℤ) ^ d with ht
  have hspos : 0 < s := by positivity
  have htpos : 0 < t := by positivity
  have hst : 0 < s * t := mul_pos hspos htpos
  have e1 := Int.mul_ediv_self_le (x := x - 1) hst.ne'
  have e2 := Int.lt_mul_ediv_self_add (x := x - 1) hst
  set q := (x - 1) / s with hq
  set q' := (x - 1) / (s * t) with hq'
  have h1 : t * q' ≤ q := by
    rw [hq, Int.le_ediv_iff_mul_le hspos]
    nlinarith
  have h2 : q < t * (q' + 1) := by
    rw [hq]
    apply Int.ediv_lt_of_lt_mul hspos
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hspos.le
  have h4 : s * (q + 1) ≤ s * (t * (q' + 1)) := mul_le_mul_of_nonneg_left (by omega) hspos.le
  constructor <;> nlinarith [hy.1, hy.2]

lemma sampled_mem {b : Fin m → ℤ} {bs N K : ℕ} (hR : 16 * bs * N ≤ 2 ^ K) {x : ℤ}
    (hx : x ∈ Finset.Icc 1 (2 ^ K : ℤ)) {C0 : ℝ}
    (hadm : Admissible b C0 (assignedInterval bs N x) x N) {n : ℕ} (hn : n ∈ Finset.Icc 1 N)
    (i : Fin m) : x + b i * (n : ℤ) ∈ Finset.Icc 1 (2 ^ K : ℤ) := by
  apply assigned_subset hR hx
  have h1 := hadm.2.2.1 i
  have h0 := hadm.2.1
  rw [mem_assignedInterval] at h1 h0 ⊢
  rw [Finset.mem_Icc] at hn
  have hn1 : (n : ℤ) ≤ N := by exact_mod_cast hn.2
  have hn0 : (0 : ℤ) ≤ n := by positivity
  rcases le_total 0 (b i) with hb | hb
  · have := mul_le_mul_of_nonneg_left hn1 hb
    have := mul_nonneg hb hn0
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · have := mul_le_mul_of_nonpos_left hn1 hb
    have := mul_nonpos_of_nonpos_of_nonneg hb hn0
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma exists_enum {k : ℕ} (S : Finset ℤ) (P : ℤ → Fin k → Prop) :
    ∃ Tl : List (ℤ × Fin k), Tl.Nodup ∧ (∀ q, q ∈ Tl ↔ q.1 ∈ S ∧ P q.1 q.2) ∧
      Tl.Pairwise (fun q q' ↦ q.1 = q'.1 → q.2 < q'.2) := by
  classical
  refine ⟨S.toList.flatMap fun x ↦ ((List.finRange k).filter fun j ↦ decide (P x j)).map
    fun j ↦ (x, j), ?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun x _ ↦ ?_, ?_⟩
    · apply List.Nodup.map (fun j j' h ↦ (Prod.mk.inj h).2)
      exact (List.nodup_finRange k).filter _
    · refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList S)
      intro x x' _ _ hne q hq hq'
      simp only [List.mem_map] at hq hq'
      obtain ⟨j, _, rfl⟩ := hq
      obtain ⟨j', _, h⟩ := hq'
      exact hne (Prod.mk.inj h).1.symm
  · intro q
    simp only [List.mem_flatMap, Finset.mem_toList, List.mem_map, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq, true_and]
    constructor
    · rintro ⟨x, hx, j, hj, rfl⟩
      exact ⟨hx, hj⟩
    · rintro ⟨hx, hq⟩
      exact ⟨q.1, hx, q.2, hq, rfl⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun x _ ↦ ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_
        (List.Pairwise.sublist List.filter_sublist (List.pairwise_lt_finRange k))
      intro j j' _ _ h _
      exact h
    · refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList S)
      intro x x' _ _ hne q hq q' hq' hqq
      simp only [List.mem_map] at hq hq'
      obtain ⟨j, _, rfl⟩ := hq
      obtain ⟨j', _, rfl⟩ := hq'
      exact absurd hqq hne

lemma zipWith_length (ba : α → ℤ × ℕ × ℕ) (Tl : List α) (G : List (Fate × Fate))
    (h : G.length = Tl.length) : (List.zipWith (mkItm ba) Tl G).length = Tl.length := by
  rw [List.length_zipWith, h, min_self]

lemma zipWith_proj (ba : α → ℤ × ℕ × ℕ) : ∀ (Tl : List α) (G : List (Fate × Fate)),
    G.length = Tl.length →
    (List.zipWith (mkItm ba) Tl G).map (fun it ↦ (it.x, it.u, it.v)) = Tl.map ba
  | [], G, h => by
      have : G = [] := List.length_eq_zero_iff.1 (by simpa using h)
      simp [this]
  | a :: Tl, [], h => by simp at h
  | a :: Tl, pr :: G, h => by
      have ih := zipWith_proj ba Tl G (by simpa using h)
      simp only [List.zipWith_cons_cons, List.map_cons, ih]
      rfl

end MultilinearJumps.FromMove

end
