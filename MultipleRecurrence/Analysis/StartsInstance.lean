module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import MultipleRecurrence.Analysis.ProgressionSetting
public import MultipleRecurrence.Analysis.ProgressionStage
public import MultipleRecurrence.Analysis.ProgressionSites
public import MultipleRecurrence.Analysis.ProgressionLemmas
public import MultipleRecurrence.Analysis.SpanningStarts
public import MultipleRecurrence.Analysis.LabelEscape
public import MultipleRecurrence.Analysis.MarkedSiteMass

/-! # The starts: formal sites, marks and spanning trial vectors (Theorem 8.1)

Instantiation of `exists_spanning_starts` with per-site randomness `(marks, basis indices)`: the
trial vector of a requested label is zero unless the mark is that label, and otherwise a uniformly
chosen basis vector of the site span (source lines 800–806). -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps
namespace Progression
namespace Starts

theorem marg_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (k : ∀ i, β i → ℝ) (hk : ∀ i, ∑ a, k i a = 1) (j₀ : ι) (f : β j₀ → ℝ) :
    ∑ x : ∀ i, β i, (∏ i, k i (x i)) * f (x j₀) = ∑ a, k j₀ a * f a := by
  set g : ∀ i, β i → ℝ := Function.update k j₀ (fun a => k j₀ a * f a) with hg
  have h1 : ∀ x : ∀ i, β i, (∏ i, k i (x i)) * f (x j₀) = ∏ i, g i (x i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => g i (x i)) (Finset.mem_univ j₀)]
    have h2 : ∏ i ∈ Finset.univ.erase j₀, g i (x i) = ∏ i ∈ Finset.univ.erase j₀, k i (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hg, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h2]
    simp only [hg, Function.update_self]
    ring
  simp_rw [h1]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have h3 : ∏ i ∈ Finset.univ.erase j₀, ∑ a, g i a = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [hg, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact hk i
  rw [h3, mul_one]
  simp [hg]

theorem exists_small_sup {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : ι → Submodule ℝ V) (C : Finset ι) :
    ∃ st ⊆ C, st.card ≤ Module.finrank ℝ (⨆ c ∈ C, S c : Submodule ℝ V) ∧
      (⨆ c ∈ st, S c : Submodule ℝ V) = ⨆ c ∈ C, S c := by
  induction C using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, rfl⟩
  | insert a C haC ih =>
    obtain ⟨st, hst, hcard, heq⟩ := ih
    by_cases hle : S a ≤ ⨆ c ∈ C, S c
    · refine ⟨st, hst.trans (Finset.subset_insert _ _), ?_, ?_⟩
      · refine hcard.trans (Submodule.finrank_mono ?_)
        exact iSup₂_le fun c hc => le_iSup₂_of_le c (Finset.mem_insert_of_mem hc) le_rfl
      · rw [heq, Finset.iSup_insert, sup_eq_right.2 hle]
    · refine ⟨insert a st, Finset.insert_subset_insert _ hst, ?_, ?_⟩
      · have hlt : (⨆ c ∈ C, S c : Submodule ℝ V) < ⨆ c ∈ insert a C, S c := by
          refine lt_of_le_of_ne ?_ ?_
          · exact iSup₂_le fun c hc => le_iSup₂_of_le c (Finset.mem_insert_of_mem hc) le_rfl
          · intro h
            apply hle
            rw [h]
            exact le_iSup₂_of_le a (Finset.mem_insert_self _ _) le_rfl
        have := Submodule.finrank_lt_finrank_of_lt hlt
        exact (Finset.card_insert_le _ _).trans (by omega)
      · rw [Finset.iSup_insert, Finset.iSup_insert, heq]


section Concrete

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] {d : ℕ} {q : ℕ} {R : Type}
  [∀ i, Fintype (Ω i)]

variable (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d))
  (Q : Finset (R × ZMod q × ZMod q))

open Classical in
/-- The dimension of the span at the marked site `(ℓ, y)`. -/
noncomputable def nS (ℓ : Σ i, Ω i) (y : ZMod q) : ℕ :=
  Module.finrank ℝ (siteSpan b T L Q ℓ.1 y ℓ.2)

open Classical in
/-- The `k`-th basis vector of the site span, or zero past its dimension. -/
noncomputable def bas (ℓ : Σ i, Ω i) (y : ZMod q) (k : Fin d) : Amb Ω d :=
  if hk : k.1 < Module.finrank ℝ (siteSpan b T L Q ℓ.1 y ℓ.2) then
    ((Module.finBasis ℝ (siteSpan b T L Q ℓ.1 y ℓ.2) ⟨k.1, hk⟩ :
      siteSpan b T L Q ℓ.1 y ℓ.2) : Amb Ω d)
  else 0

open Classical in
/-- The law of the basis index at a site. -/
noncomputable def wt (ℓ : Σ i, Ω i) (y : ZMod q) (k : Fin d) : ℝ :=
  if nS b T L Q ℓ y = 0 then 1 / d else if k.1 < nS b T L Q ℓ y then 1 / nS b T L Q ℓ y else 0

open Classical in
/-- The per-site randomness: marks and basis indices. -/
abbrev Xi (Ω : Fin m → Type) (d : ℕ) : Type := ((a : Fin m) → Ω a) × ((ℓ : Σ i, Ω i) → Fin d)

open Classical in
/-- The kernel of the per-site randomness. -/
noncomputable def kap (h : (i : Fin m) → Ω i → ZMod q → ℝ) (y : ZMod q) (s : Xi Ω d) : ℝ :=
  (∏ a, h a (s.1 a) y) * ∏ ℓ : Σ i, Ω i, wt b T L Q ℓ y (s.2 ℓ)

open Classical in
/-- The trial vector of a requested label. -/
noncomputable def vec (ℓ : Σ i, Ω i) (y : ZMod q) (s : Xi Ω d) : Amb Ω d :=
  if s.1 ℓ.1 = ℓ.2 then bas b T L Q ℓ y (s.2 ℓ) else 0

open Classical in
theorem siteSpan_le_blockE (i : Fin m) (y : ZMod q) (u : Ω i) :
    siteSpan b T L Q i y u ≤ blockE i u :=
  iSup₂_le fun en _ => dir_le_vblock L en (Sum.inr ⟨i, (y, u)⟩)

open Classical in
theorem labelSpan_le_blockE (i : Fin m) (u : Ω i) :
    labelSpan b T L Q i u ≤ blockE i u :=
  iSup₂_le fun en _ => dir_le_vblock L en (Sum.inl ⟨i, u⟩)

open Classical in
theorem siteSpan_le_labelSpan (i : Fin m) (y : ZMod q) (u : Ω i) :
    siteSpan b T L Q i y u ≤ labelSpan b T L Q i u := by
  refine iSup₂_le fun en hen => ?_
  rw [Finset.mem_filter, mem_meets_inr] at hen
  refine le_iSup₂_of_le en ?_ ?_
  · rw [Finset.mem_filter, mem_meets_inl]
    exact ⟨hen.1, hen.2.1⟩
  · exact le_rfl

open Classical in
theorem finrank_siteSpan_le (i : Fin m) (y : ZMod q) (u : Ω i) :
    Module.finrank ℝ (siteSpan b T L Q i y u) ≤ d := by
  have := Submodule.finrank_mono (siteSpan_le_blockE b T L Q i y u)
  rwa [finrank_blockE] at this

open Classical in
theorem finrank_labelSpan_le (i : Fin m) (u : Ω i) :
    Module.finrank ℝ (labelSpan b T L Q i u) ≤ d := by
  have := Submodule.finrank_mono (labelSpan_le_blockE b T L Q i u)
  rwa [finrank_blockE] at this

open Classical in
theorem nS_le (ℓ : Σ i, Ω i) (y : ZMod q) : nS b T L Q ℓ y ≤ d :=
  finrank_siteSpan_le b T L Q ℓ.1 y ℓ.2

open Classical in
theorem wt_nonneg (ℓ : Σ i, Ω i) (y : ZMod q) (k : Fin d) : 0 ≤ wt b T L Q ℓ y k := by
  unfold wt
  split_ifs <;> positivity

open Classical in
theorem wt_sum (hd : 1 ≤ d) (ℓ : Σ i, Ω i) (y : ZMod q) : ∑ k : Fin d, wt b T L Q ℓ y k = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold wt
  by_cases hn : nS b T L Q ℓ y = 0
  · simp only [hn, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [hn, ite_false]
    have hn' : (nS b T L Q ℓ y : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter (fun k : Fin d => k.1 < nS b T L Q ℓ y)).card = nS b T L Q ℓ y := by
      have := Fin.card_filter_val_lt (n := d) (m := nS b T L Q ℓ y)
      rw [this]
      exact min_eq_right (nS_le b T L Q ℓ y)
    rw [this]
    field_simp

open Classical in
theorem kap_nonneg {h : (i : Fin m) → Ω i → ZMod q → ℝ} (hh0 : ∀ i u y, 0 ≤ h i u y)
    (y : ZMod q) (s : Xi Ω d) : 0 ≤ kap b T L Q h y s :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hh0 _ _ _)
    (Finset.prod_nonneg fun _ _ => wt_nonneg b T L Q _ _ _)

open Classical in
theorem kap_marg (hd : 1 ≤ d) {h : (i : Fin m) → Ω i → ZMod q → ℝ}
    (hh1 : ∀ i y, ∑ u, h i u y = 1) (ℓ : Σ i, Ω i) (y : ZMod q) (f1 : Ω ℓ.1 → ℝ)
    (f2 : Fin d → ℝ) :
    ∑ s : Xi Ω d, kap b T L Q h y s * (f1 (s.1 ℓ.1) * f2 (s.2 ℓ)) =
      (∑ a, h ℓ.1 a y * f1 a) * ∑ k, wt b T L Q ℓ y k * f2 k := by
  rw [Fintype.sum_prod_type]
  have : ∀ (a : (i : Fin m) → Ω i) (k : (ℓ : Σ i, Ω i) → Fin d),
      kap b T L Q h y (a, k) * (f1 (a ℓ.1) * f2 (k ℓ)) =
        ((∏ i, h i (a i) y) * f1 (a ℓ.1)) *
          ((∏ ℓ' : Σ i, Ω i, wt b T L Q ℓ' y (k ℓ')) * f2 (k ℓ)) := by
    intro a k; simp only [kap]; ring
  simp_rw [this]
  rw [← Finset.sum_mul_sum]
  congr 1
  · exact marg_pi (fun i u => h i u y) (fun i => hh1 i y) ℓ.1 f1
  · exact marg_pi (β := fun _ : Σ i, Ω i => Fin d) (fun ℓ' k => wt b T L Q ℓ' y k)
      (fun ℓ' => wt_sum b T L Q hd ℓ' y) ℓ f2

open Classical in
theorem kap_sum (hd : 1 ≤ d) {h : (i : Fin m) → Ω i → ZMod q → ℝ}
    (hh1 : ∀ i y, ∑ u, h i u y = 1) (y : ZMod q) :
    ∑ s : Xi Ω d, kap b T L Q h y s = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [kap]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun i u => h i u y),
    ← Fintype.prod_sum (κ := fun _ : Σ i, Ω i => Fin d) (fun ℓ k => wt b T L Q ℓ y k)]
  simp [hh1, wt_sum b T L Q hd]

open Classical in
/-- The indices carrying a basis vector. -/
noncomputable def Sset (ℓ : Σ i, Ω i) (y : ZMod q) : Finset (Fin d) :=
  Finset.univ.filter (fun k : Fin d => k.1 < nS b T L Q ℓ y)

open Classical in
/-- The basis of the site span, as a finset. -/
noncomputable def Bset (ℓ : Σ i, Ω i) (y : ZMod q) : Finset (Amb Ω d) :=
  (Sset b T L Q ℓ y).image (bas b T L Q ℓ y)

open Classical in
theorem card_Sset (ℓ : Σ i, Ω i) (y : ZMod q) : (Sset b T L Q ℓ y).card = nS b T L Q ℓ y := by
  have := Fin.card_filter_val_lt (n := d) (m := nS b T L Q ℓ y)
  unfold Sset
  rw [this]
  exact min_eq_right (nS_le b T L Q ℓ y)

open Classical in
theorem bas_of_ge (ℓ : Σ i, Ω i) (y : ZMod q) (k : Fin d) (hk : ¬ k.1 < nS b T L Q ℓ y) :
    bas b T L Q ℓ y k = 0 := by
  have hk' : ¬ k.1 < Module.finrank ℝ (siteSpan b T L Q ℓ.1 y ℓ.2) := hk
  simp only [bas, hk', dite_false]

open Classical in
theorem bas_mem (ℓ : Σ i, Ω i) (y : ZMod q) (k : Fin d) :
    bas b T L Q ℓ y k ∈ siteSpan b T L Q ℓ.1 y ℓ.2 := by
  unfold bas
  split_ifs with hk
  · exact Subtype.coe_prop _
  · exact Submodule.zero_mem _

open Classical in
theorem bas_injOn (ℓ : Σ i, Ω i) (y : ZMod q) :
    Set.InjOn (bas b T L Q ℓ y) (Sset b T L Q ℓ y : Set (Fin d)) := by
  intro k hk k' hk' hkk
  have h1 : k.1 < Module.finrank ℝ (siteSpan b T L Q ℓ.1 y ℓ.2) :=
    (Finset.mem_filter.1 hk).2
  have h2 : k'.1 < Module.finrank ℝ (siteSpan b T L Q ℓ.1 y ℓ.2) :=
    (Finset.mem_filter.1 hk').2
  unfold bas at hkk
  simp only [h1, h2, dite_true] at hkk
  have := (Module.finBasis ℝ (siteSpan b T L Q ℓ.1 y ℓ.2)).injective (Subtype.ext hkk)
  exact Fin.ext (Fin.mk.inj_iff.1 this)

open Classical in
theorem card_Bset (ℓ : Σ i, Ω i) (y : ZMod q) : (Bset b T L Q ℓ y).card = nS b T L Q ℓ y := by
  rw [Bset, Finset.card_image_of_injOn (bas_injOn b T L Q ℓ y), card_Sset]

open Classical in
theorem card_Bset_le (ℓ : Σ i, Ω i) (y : ZMod q) : (Bset b T L Q ℓ y).card ≤ d := by
  rw [card_Bset]; exact nS_le b T L Q ℓ y

open Classical in
theorem span_range_finBasis (V : Submodule ℝ (Amb Ω d)) :
    Submodule.span ℝ (Set.range fun k : Fin (Module.finrank ℝ V) =>
      ((Module.finBasis ℝ V k : V) : Amb Ω d)) = V := by
  have h2 := (Module.finBasis ℝ V).span_eq
  have h3 := congrArg (Submodule.map V.subtype) h2
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h3
  exact h3

open Classical in
theorem span_Bset (ℓ : Σ i, Ω i) (y : ZMod q) :
    Submodule.span ℝ (Bset b T L Q ℓ y : Set (Amb Ω d)) = siteSpan b T L Q ℓ.1 y ℓ.2 := by
  have hset : (Bset b T L Q ℓ y : Set (Amb Ω d)) =
      Set.range (fun k : Fin (Module.finrank ℝ (siteSpan b T L Q ℓ.1 y ℓ.2)) =>
        ((Module.finBasis ℝ (siteSpan b T L Q ℓ.1 y ℓ.2) k : siteSpan b T L Q ℓ.1 y ℓ.2) :
          Amb Ω d)) := by
    ext x
    simp only [Bset, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have h1 : k.1 < Module.finrank ℝ (siteSpan b T L Q ℓ.1 y ℓ.2) := (Finset.mem_filter.1 hk).2
      refine ⟨⟨k.1, h1⟩, ?_⟩
      simp only [bas, h1, dite_true]
    · rintro ⟨k, rfl⟩
      have h1 : k.1 < d := lt_of_lt_of_le k.2 (nS_le b T L Q ℓ y)
      refine ⟨⟨k.1, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2⟩, ?_⟩
      simp only [bas, k.2, dite_true]
  rw [hset]
  exact span_range_finBasis _

open Classical in
theorem vec_mem_site (ℓ : Σ i, Ω i) (y : ZMod q) (s : Xi Ω d) :
    vec b T L Q ℓ y s ∈ siteSpan b T L Q ℓ.1 y ℓ.2 := by
  unfold vec
  split_ifs
  · exact bas_mem b T L Q ℓ y _
  · exact Submodule.zero_mem _

open Classical in
theorem vec_mem_label (ℓ : Σ i, Ω i) (y : ZMod q) (s : Xi Ω d) :
    vec b T L Q ℓ y s ∈ labelSpan b T L Q ℓ.1 ℓ.2 :=
  siteSpan_le_labelSpan b T L Q ℓ.1 y ℓ.2 (vec_mem_site b T L Q ℓ y s)

open Classical in
theorem vec_of_ne (ℓ : Σ i, Ω i) (y : ZMod q) (s : Xi Ω d) (hs : s.1 ℓ.1 ≠ ℓ.2) :
    vec b T L Q ℓ y s = 0 := by
  unfold vec; simp [hs]

open Classical in
theorem wt_escape (ℓ : Σ i, Ω i) (y : ZMod q) (W' : Submodule ℝ (Amb Ω d)) :
    ∑ k, wt b T L Q ℓ y k * (if bas b T L Q ℓ y k ∈ W' then 0 else 1) =
      (((Bset b T L Q ℓ y).filter (fun x => x ∉ W')).card : ℝ) / (Bset b T L Q ℓ y).card := by
  by_cases hn : nS b T L Q ℓ y = 0
  · have h0 : ∀ k, bas b T L Q ℓ y k ∈ W' := by
      intro k
      rw [bas_of_ge b T L Q ℓ y k (by omega)]
      exact W'.zero_mem
    simp only [h0, ite_true, mul_zero, Finset.sum_const_zero]
    rw [card_Bset, hn]
    simp
  · have hn' : (nS b T L Q ℓ y : ℝ) ≠ 0 := by exact_mod_cast hn
    have hcard : ((Bset b T L Q ℓ y).filter (fun x => x ∉ W')).card =
        ((Sset b T L Q ℓ y).filter (fun k => bas b T L Q ℓ y k ∉ W')).card := by
      rw [Bset, Finset.filter_image, Finset.card_image_of_injOn]
      exact (bas_injOn b T L Q ℓ y).mono (by
        intro k hk; exact (Finset.mem_filter.1 hk).1)
    rw [hcard, card_Bset]
    calc ∑ k, wt b T L Q ℓ y k * (if bas b T L Q ℓ y k ∈ W' then 0 else 1)
        = ∑ k ∈ Sset b T L Q ℓ y, (1 / (nS b T L Q ℓ y : ℝ)) *
            (if bas b T L Q ℓ y k ∈ W' then 0 else 1) := by
          rw [Sset, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold wt
          simp only [hn, ite_false]
          split_ifs <;> simp
      _ = (1 / (nS b T L Q ℓ y : ℝ)) *
            (((Sset b T L Q ℓ y).filter (fun k => bas b T L Q ℓ y k ∉ W')).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.card_filter]
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : bas b T L Q ℓ y k ∈ W' <;> simp [hk]
      _ = _ := by ring

open Classical in
theorem escape_sum (hd : 1 ≤ d) {h : (i : Fin m) → Ω i → ZMod q → ℝ}
    (hh1 : ∀ i y, ∑ u, h i u y = 1) (ℓ : Σ i, Ω i) (y : ZMod q)
    (W' : Submodule ℝ (Amb Ω d)) :
    ∑ s : Xi Ω d, kap b T L Q h y s * (if vec b T L Q ℓ y s ∈ W' then 0 else 1) =
      h ℓ.1 ℓ.2 y * ((((Bset b T L Q ℓ y).filter (fun x => x ∉ W')).card : ℝ) /
        (Bset b T L Q ℓ y).card) := by
  have e1 : ∀ s : Xi Ω d, (if vec b T L Q ℓ y s ∈ W' then (0 : ℝ) else 1) =
      (fun a : Ω ℓ.1 => if a = ℓ.2 then (1 : ℝ) else 0) (s.1 ℓ.1) *
        (fun k : Fin d => if bas b T L Q ℓ y k ∈ W' then (0 : ℝ) else 1) (s.2 ℓ) := by
    intro s
    by_cases hs : s.1 ℓ.1 = ℓ.2
    · simp only [vec, hs, ite_true, one_mul]
    · have := vec_of_ne b T L Q ℓ y s hs
      simp only [this, W'.zero_mem, ite_true, hs, ite_false, zero_mul]
  have hm := kap_marg b T L Q hd hh1 ℓ y (fun a : Ω ℓ.1 => if a = ℓ.2 then (1 : ℝ) else 0)
    (fun k : Fin d => if bas b T L Q ℓ y k ∈ W' then (0 : ℝ) else 1)
  calc _ = ∑ s : Xi Ω d, kap b T L Q h y s *
        ((fun a : Ω ℓ.1 => if a = ℓ.2 then (1 : ℝ) else 0) (s.1 ℓ.1) *
          (fun k : Fin d => if bas b T L Q ℓ y k ∈ W' then (0 : ℝ) else 1) (s.2 ℓ)) :=
        Finset.sum_congr rfl fun s _ => by rw [e1 s]
    _ = _ := by
        rw [hm, wt_escape]
        simp

open Classical in
theorem edgeMass_nonneg [NeZero q] {h : (i : Fin m) → Ω i → ZMod q → ℝ}
    (hh0 : ∀ i u y, 0 ≤ h i u y) {π : R → ℝ} (hπ0 : ∀ e, 0 ≤ π e)
    (en : R × ZMod q × ZMod q) : 0 ≤ edgeMass b h π T en := by
  unfold edgeMass
  refine div_nonneg (mul_nonneg (hπ0 _) (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => hh0 _ _ _))) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
      fun _ _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hh0 _ _ _))

open Classical in
theorem edges_inc [NeZero q] [Fintype R] {h : (i : Fin m) → Ω i → ZMod q → ℝ}
    (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1) {π : R → ℝ}
    (hπ0 : ∀ e, 0 ≤ π e) {D : ℝ} (hD : 0 < D)
    (hb1 : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (i : Fin m) (u : Ω i) (y : ZMod q) :
    ∑ en ∈ (Q.filter (fun en ↦ (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en)).filter
        (fun en ↦ en.2.1 + (b i : ZMod q) * en.2.2 = y), edgeMass b h π T en ≤
      D * ((q : ℝ)⁻¹ * h i u y) := by
  have hinc := marked_site_incident_mass b Ω q h hh0 hh1 R π hπ0 T hD.le hb1 i y u
  refine le_trans ?_ hinc
  have hsub : ∑ en ∈ (Q.filter (fun en ↦ (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en)).filter
        (fun en ↦ en.2.1 + (b i : ZMod q) * en.2.2 = y), edgeMass b h π T en ≤
      ∑ en ∈ Finset.univ.filter (fun en : R × ZMod q × ZMod q ↦
        T en.1 i = u ∧ en.2.1 + (b i : ZMod q) * en.2.2 = y), edgeMass b h π T en := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun en _ _ => edgeMass_nonneg b T hh0 hπ0 en)
    intro en hen
    simp only [Finset.mem_filter, mem_meets_inl] at hen ⊢
    exact ⟨Finset.mem_univ _, hen.1.2, hen.2⟩
  refine hsub.trans (le_of_eq ?_)
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases he : T e i = u
  · simp [he, Finset.sum_filter, edgeMass]
  · simp [he]

open Classical in
theorem hesc_label [NeZero q] [Fintype R] (hd : 1 ≤ d) {h : (i : Fin m) → Ω i → ZMod q → ℝ}
    (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1) {π : R → ℝ}
    (hπ0 : ∀ e, 0 ≤ π e) {D : ℝ} (hD : 0 < D)
    (hb1 : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    {γ τ : ℝ} (hγ : 0 < γ)
    (hpruned : ∀ (i : Fin m) (u : Ω i) (W : Submodule ℝ (Amb Ω d)), W < labelSpan b T L Q i u →
      γ * ((q : ℝ)⁻¹ * ∑ y, h i u y) ≤
        ∑ en ∈ Q.filter (fun en ↦ (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en ∧
          ¬ dir L en (Sum.inl ⟨i, u⟩) ≤ W), edgeMass b h π T en)
    (i : Fin m) (u : Ω i) (hρ : τ ≤ (q : ℝ)⁻¹ * ∑ y, h i u y) (W' : Submodule ℝ (Amb Ω d))
    (hW : W' < labelSpan b T L Q i u) :
    γ * τ / (d * D) ≤ ∑ y : ZMod q, ∑ s : Xi Ω d, (Fintype.card (ZMod q) : ℝ)⁻¹ *
      kap b T L Q h y s * (if vec b T L Q ⟨i, u⟩ y s ∈ W' then 0 else 1) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hdir : ∀ en ∈ Q.filter (fun en ↦ (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en),
      dir L en (Sum.inl ⟨i, u⟩) ≤ siteSpan b T L Q i (en.2.1 + (b i : ZMod q) * en.2.2) u := by
    intro en hen
    rw [Finset.mem_filter, mem_meets_inl] at hen
    refine le_iSup₂_of_le en ?_ le_rfl
    rw [Finset.mem_filter, mem_meets_inr]
    exact ⟨hen.1, hen.2, rfl⟩
  have hprune : γ * ((q : ℝ)⁻¹ * ∑ y, h i u y) ≤
      ∑ en ∈ (Q.filter (fun en ↦ (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en)).filter
        (fun en ↦ ¬ dir L en (Sum.inl ⟨i, u⟩) ≤ W'), edgeMass b h π T en := by
    refine (hpruned i u W' hW).trans (le_of_eq ?_)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext en
    simp only [Finset.mem_filter]
    tauto
  have key := label_escape_probability (V := Amb Ω d) (Y := ZMod q)
    (fun y => siteSpan b T L Q i y u) (fun y => Bset b T L Q ⟨i, u⟩ y)
    (fun y => span_Bset b T L Q ⟨i, u⟩ y) hd (fun y => card_Bset_le b T L Q ⟨i, u⟩ y)
    (fun y => (q : ℝ)⁻¹ * h i u y) (fun y => mul_nonneg (by positivity) (hh0 i u y))
    (Q.filter (fun en ↦ (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en)) (edgeMass b h π T)
    (fun en _ => edgeMass_nonneg b T hh0 hπ0 en) (fun en => en.2.1 + (b i : ZMod q) * en.2.2)
    (fun en => dir L en (Sum.inl ⟨i, u⟩)) hdir hD hγ.le hρ
    (fun y => by convert edges_inc b T Q hh0 hh1 hπ0 hD hb1 i u y) W' hprune
  refine key.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun y _ => ?_
  have := escape_sum b T L Q hd hh1 ⟨i, u⟩ y W'
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [this, ZMod.card]

end Concrete

end Starts

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] {d : ℕ}

open Classical in
theorem exists_starts [∀ i, Fintype (Ω i)] (b : Fin m → ℤ) (hd : 1 ≤ d) {q : ℕ} [Fact q.Prime]
    (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y)
    (hh1 : ∀ i y, ∑ u, h i u y = 1) {R : Type} [Fintype R] (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) {D : ℝ} (hD : 0 < D)
    (hb1 : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (Q : Finset (R × ZMod q × ZMod q))
    (hpruned : ∀ (i : Fin m) (u : Ω i) (W : Submodule ℝ (Amb Ω d)), W < labelSpan b T L Q i u →
      γ * ((q : ℝ)⁻¹ * ∑ y, h i u y) ≤
        ∑ en ∈ Q.filter (fun en ↦ (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en ∧
          ¬ dir L en (Sum.inl ⟨i, u⟩) ≤ W), edgeMass b h π T en)
    {t : ℕ} (ht : 4 * ((∑ i, Fintype.card (Ω i) : ℕ) : ℝ) * d ^ 2 /
      (2 ^ t * (γ * τ / (d * D)) ^ 2) < 1) :
    ∃ (Y : ZMod q) (Z : Fin t → ZMod q) (mk : (Fin t → Fin 2) → (a : Fin m) → Ω a),
      ∀ (i : Fin m) (u : Ω i), τ ≤ (q : ℝ)⁻¹ * ∑ y, h i u y →
        ∃ st : Finset (Fin t → Fin 2), st.card ≤ d ∧ (∀ c ∈ st, mk c i = u) ∧
          labelSpan b T L Q i u ≤
            ⨆ c ∈ st, siteSpan b T L Q i (Y + ∑ l, ((c l : ℕ) • Z l)) u := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ' : 0 < γ * τ / (d * D) := by positivity
  set req : Finset (Σ i, Ω i) := Finset.univ.filter
    (fun ℓ : Σ i, Ω i => τ ≤ (q : ℝ)⁻¹ * ∑ y, h ℓ.1 ℓ.2 y) with hreq
  have hfail : 4 * (req.card : ℝ) * d ^ 2 / (2 ^ t * (γ * τ / (d * D)) ^ 2) < 1 := by
    refine lt_of_le_of_lt ?_ ht
    have hcard : (req.card : ℝ) ≤ ((∑ i, Fintype.card (Ω i) : ℕ) : ℝ) := by
      have : req.card ≤ Fintype.card (Σ i, Ω i) := by
        rw [hreq]; exact (Finset.card_filter_le _ _).trans (by simp)
      rw [Fintype.card_sigma] at this
      exact_mod_cast this
    gcongr
  obtain ⟨⟨Y, Z⟩, ξ, hspan⟩ := exists_spanning_starts (G := ZMod q) (t := t) (Ξ := Starts.Xi Ω d)
    (fun y s => Starts.kap b T L Q h y s) (fun y s => Starts.kap_nonneg b T L Q hh0 y s)
    (fun y => Starts.kap_sum b T L Q hd hh1 y) (H := Amb Ω d) req
    (fun ℓ => labelSpan b T L Q ℓ.1 ℓ.2) (fun ℓ => inferInstance)
    (fun ℓ => Starts.finrank_labelSpan_le b T L Q ℓ.1 ℓ.2) (Starts.vec b T L Q)
    (fun ℓ y s => Starts.vec_mem_label b T L Q ℓ y s) hκ'
    (by
      intro ℓ hℓ W' h1 h2
      obtain ⟨i, u⟩ := ℓ
      exact Starts.hesc_label b T L Q hd hh0 hh1 hπ0 hD hb1 hγ hpruned i u
        (Finset.mem_filter.1 hℓ).2 W' (lt_of_le_of_ne h1 h2)) hfail
  refine ⟨Y, Z, fun c => (ξ c).1, fun i u hρ => ?_⟩
  have hℓ : (⟨i, u⟩ : Σ i, Ω i) ∈ req := Finset.mem_filter.2 ⟨Finset.mem_univ _, hρ⟩
  have hs := hspan ⟨i, u⟩ hℓ
  set C : Finset (Fin t → Fin 2) := Finset.univ.filter (fun c => (ξ c).1 i = u) with hC
  obtain ⟨st, hstC, hcard, heq⟩ := Starts.exists_small_sup
    (fun c : Fin t → Fin 2 => siteSpan b T L Q i (Y + ∑ l, ((c l : ℕ) • Z l)) u) C
  have hfr : Module.finrank ℝ (⨆ c ∈ C, siteSpan b T L Q i (Y + ∑ l, ((c l : ℕ) • Z l)) u :
      Submodule ℝ (Amb Ω d)) ≤ d := by
    have hle : (⨆ c ∈ C, siteSpan b T L Q i (Y + ∑ l, ((c l : ℕ) • Z l)) u :
        Submodule ℝ (Amb Ω d)) ≤ blockE i u :=
      iSup₂_le fun c _ => Starts.siteSpan_le_blockE b T L Q i (Y + ∑ l, ((c l : ℕ) • Z l)) u
    have := Submodule.finrank_mono hle
    rwa [finrank_blockE] at this
  refine ⟨st, hcard.trans hfr, fun c hc => (Finset.mem_filter.1 (hstC hc)).2, ?_⟩
  rw [heq]
  calc labelSpan b T L Q i u
      = Submodule.span ℝ (Set.range fun c : Fin t → Fin 2 =>
          Starts.vec b T L Q ⟨i, u⟩ (Y + ∑ l, ((c l : ℕ) • Z l)) (ξ c)) := hs.symm
    _ ≤ _ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, rfl⟩
      change Starts.vec b T L Q ⟨i, u⟩ (Y + ∑ l, ((c l : ℕ) • Z l)) (ξ c) ∈
        (⨆ c ∈ C, siteSpan b T L Q i (Y + ∑ l, ((c l : ℕ) • Z l)) u : Submodule ℝ (Amb Ω d))
      by_cases hc : (ξ c).1 i = u
      · have hle : siteSpan b T L Q i (Y + ∑ l, ((c l : ℕ) • Z l)) u ≤
            ⨆ c ∈ C, siteSpan b T L Q i (Y + ∑ l, ((c l : ℕ) • Z l)) u :=
          le_iSup₂ (f := fun c (_ : c ∈ C) => siteSpan b T L Q i (Y + ∑ l, ((c l : ℕ) • Z l)) u) c
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
        exact hle (Starts.vec_mem_site b T L Q ⟨i, u⟩ _ (ξ c))
      · rw [Starts.vec_of_ne b T L Q ⟨i, u⟩ _ (ξ c) hc]
        exact Submodule.zero_mem _

end Progression
end MultilinearJumps

end
