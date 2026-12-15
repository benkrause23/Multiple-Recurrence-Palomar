module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildProps

/-! # Lemma 4.1, Steps 4-5: the new density

Every occupied host after the fates has density at least `e^{-p'}`: dense hosts keep all their
entries, and a destination that is not a dense host receives a heavy collection. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

theorem applyFates_cons_deleted {b : Fin m → ℤ} (e : Paper.Entry) (L : List Paper.Entry)
    (fs : List Paper.Fate) :
    Paper.applyFates b (e :: L) (Paper.Fate.deleted :: fs) = Paper.applyFates b L fs := rfl

theorem applyFates_cons_kept (b : Fin m → ℤ) (e : Paper.Entry) (L : List Paper.Entry)
    (fs : List Paper.Fate) :
    Paper.applyFates b (e :: L) (Paper.Fate.kept :: fs) = e :: Paper.applyFates b L fs := rfl

theorem applyFates_cons_moved (b : Fin m → ℤ) (e : Paper.Entry) (L : List Paper.Entry)
    (fs : List Paper.Fate) (J : Finset ℤ) :
    Paper.applyFates b (e :: L) (Paper.Fate.moved J :: fs) =
      { e with host := J, len := Paper.maxLen b J e.center } :: Paper.applyFates b L fs := rfl

open Classical in
/-- The weight at a host after the fates. -/
theorem applyFates_weight (b : Fin m → ℤ) (J : Finset ℤ) :
    ∀ (L : List Paper.Entry) (fs : List Paper.Fate),
    (((Paper.applyFates b L fs).filter fun e => decide (e.host = J)).map
        Paper.Entry.weight).sum =
      ((L.zip fs).map fun p => if (p.2 = Paper.Fate.kept ∧ p.1.host = J) ∨
        p.2 = Paper.Fate.moved J then p.1.weight else 0).sum := by
  intro L
  induction L with
  | nil => intro fs; simp [Paper.applyFates]
  | cons e L ih =>
    intro fs
    cases fs with
    | nil => simp [Paper.applyFates]
    | cons f fs =>
      have h := ih fs
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons]
      cases f with
      | deleted =>
        rw [applyFates_cons_deleted, h]
        simp
      | kept =>
        rw [applyFates_cons_kept]
        by_cases hh : e.host = J
        · simp [hh, h]
        · simp [hh, h]
      | moved J' =>
        rw [applyFates_cons_moved]
        by_cases hh : J' = J
        · subst hh
          simp [h]
        · simp [hh, h]

theorem zip_sum_eq (L : List Paper.Entry) (fate : Fin L.length → Paper.Fate)
    (F : Paper.Entry × Paper.Fate → ℝ) :
    ((L.zip (List.ofFn fate)).map F).sum = ∑ a : Fin L.length, F (L[a], fate a) := by
  have h : (L.zip (List.ofFn fate)).map F = List.ofFn fun a : Fin L.length => F (L[a], fate a) :=
    List.ext_getElem (by simp) fun n h1 h2 => by simp
  rw [h, List.sum_ofFn]

theorem mem_applyFates_ofFn (b : Fin m → ℤ) (L : List Paper.Entry)
    (fate : Fin L.length → Paper.Fate) {e : Paper.Entry}
    (he : e ∈ Paper.applyFates b L (List.ofFn fate)) :
    ∃ a : Fin L.length, e ∈ (fate a).result b L[a] := by
  unfold Paper.applyFates at he
  obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.1 he
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
  have hn' : n < L.length := by simpa using hn
  refine ⟨⟨n, hn'⟩, ?_⟩
  simpa [List.getElem_zip, List.getElem_ofFn] using hpe

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

theorem inv_mul_ge {x c w : ℝ} (hc : 0 < c) (h : x * c ≤ w) : x ≤ c⁻¹ * w := by
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  exact h

open Classical in
theorem planFate_dense (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p p' : ℝ)
    (hHs : ∀ I ∈ S3.Hs, density L I < Real.exp (-p')) (R₀ : ℕ) :
    ∀ I ∈ Paper.occupiedHosts (Paper.applyFates b L (List.ofFn (planFate S3 p p' R₀))),
      Real.exp (-p') ≤
        density (Paper.applyFates b L (List.ofFn (planFate S3 p p' R₀))) I := by
  intro I hI
  have hI' := List.mem_toFinset.1 hI
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hI'
  obtain ⟨a, hea⟩ := mem_applyFates_ofFn b L _ he
  have hmem : L[a] ∈ L := List.getElem_mem a.2
  -- the weight at `e.host` after the fates
  have hW := applyFates_weight b e.host L (List.ofFn (planFate S3 p p' R₀))
  rw [zip_sum_eq L (planFate S3 p p' R₀)] at hW
  unfold density
  set I := e.host with hIdef
  rw [hW]
  -- nonempty host
  have hne : I.Nonempty := by
    rcases planFate_cases S3 p p' R₀ a with ⟨-, h⟩ | ⟨-, hmv, -, h⟩ | ⟨-, -, h⟩
    · rw [h] at hea
      rw [hIdef, result_kept hea]
      exact host_nonempty hL hmem
    · rw [h] at hea
      rw [hIdef, result_moved hea]
      exact (host_nonempty hL hmem).mono (host_sub_dest S3 hL p' hmem hmv)
    · rw [h] at hea
      exact (result_deleted hea).elim
  have hc : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.2 hne
  by_cases hd : Real.exp (-p') ≤ density L I
  · -- a dense host: all its entries are kept
    refine inv_mul_ge hc ?_
    have h1 : density L I * I.card = ((L.filter fun a => decide (a.host = I)).map
        Paper.Entry.weight).sum := by
      unfold density
      field_simp
    have h2 : ((L.filter fun a => decide (a.host = I)).map Paper.Entry.weight).sum =
        ∑ a' : Fin L.length, (if L[a'].host = I then L[a'].weight else 0) := by
      rw [OneIncCost.fin_sum_eq_list_sum L (fun e => if e.host = I then e.weight else 0),
        SparseDiscard.filter_sum_eq]
      simp
    have h3 : Real.exp (-p') * I.card ≤ density L I * I.card :=
      mul_le_mul_of_nonneg_right hd hc.le
    refine h3.trans ?_
    rw [h1, h2]
    refine Finset.sum_le_sum fun a' _ => ?_
    refine OneIncCost.pointwise_moved ?_ (hL _ (List.getElem_mem a'.2)).2.2.2.le
    intro hh
    left
    refine ⟨planFate_dense_kept S3 p p' R₀ a' ?_, hh⟩
    rw [hh]; exact hd
  · -- a destination that is not a dense host
    have hmv : planFate S3 p p' R₀ a = Paper.Fate.moved I := by
      rcases planFate_cases S3 p p' R₀ a with ⟨hd', h⟩ | ⟨-, hmv, -, h⟩ | ⟨-, -, h⟩
      · rw [h] at hea
        exfalso
        apply hd
        rw [hIdef, result_kept hea]
        exact hd'
      · rw [h]
        rw [h] at hea
        rw [hIdef, result_moved hea]
      · rw [h] at hea
        exact (result_deleted hea).elim
    refine inv_mul_ge hc ?_
    have h1 := planFate_thr_le S3 hL p p' hHs R₀ a I hmv
    have h2 : thr p p' L I = Real.exp (-p') * I.card := by
      unfold thr
      simp only [hd, ↓reduceIte]
    rw [h2] at h1
    refine h1.trans (Finset.sum_le_sum fun a' _ => ?_)
    refine OneIncCost.pointwise_moved ?_ (hL _ (List.getElem_mem a'.2)).2.2.2.le
    intro hh
    right
    exact hh.1

end OneIncPlanBuild

end MultilinearJumps

end

