module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import MultipleRecurrence.Analysis.QuotientContradiction
public import MultipleRecurrence.Analysis.DescentArithmetic

/-! # Retained ranks (proof of Theorem 8.1, part 3)

In each interval there are at most `(r + 2) G₀` retained ranks: the bad ranks near the ends
number at most `2 G₀`, and `r G₀ <` the number of good ranks would produce `r + 1` separated
records contradicting the quotient argument. Summing masses gives the retained-mass bound. -/

@[expose] public section

universe u v w

namespace MultilinearJumps

namespace RetainedRanks

open Classical in
theorem card_ranks_le {V : Type u} [AddCommGroup V] [Module ℝ V] {R : Type v}
    {ι : Type w} (K : R → ℕ) (L : R → Submodule ℝ V)
    (items : Finset ι) (rec : ι → R)
    {Jn : ℕ} (ends : ℕ → ℕ) (jdx : ι → ℕ)
    (hjdx : ∀ i ∈ items, jdx i < Jn ∧ ends (jdx i) ≤ K (rec i) ∧ K (rec i) < ends (jdx i + 1))
    (S : ℕ → Submodule ℝ V) (hSfin : ∀ j, FiniteDimensional ℝ (S j)) {r P₁ G₀ : ℕ}
    (hS : ∀ j, Module.finrank ℝ (S j) ≤ r)
    (A : ι → Finset R) (hA : ∀ i ∈ items, (A i).card ≤ P₁)
    (hAlater : ∀ i ∈ items, ∀ x ∈ A i, ends (jdx i + 1) ≤ K x)
    (hspan : ∀ i ∈ items, L (rec i) ≤ S (jdx i) ⊔ ⨆ x ∈ A i, L x)
    (hsep : ∀ (x : R) (M : ℕ) (es : Fin M → R), M ≤ r + (r + 1) * P₁ →
      G₀ ≤ K x → (∀ j, K x + G₀ ≤ K (es j)) → ¬ L x ≤ ⨆ j, L (es j))
    (hG₀ : 1 ≤ G₀) (j : ℕ) :
    ((items.filter (fun i ↦ jdx i = j)).image (fun i ↦ K (rec i))).card ≤ (r + 2) * G₀ := by
  set Kj := (items.filter (fun i ↦ jdx i = j)).image (fun i ↦ K (rec i)) with hKj
  have hmem : ∀ k ∈ Kj, ∃ i ∈ items, jdx i = j ∧ K (rec i) = k := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    exact ⟨i, hi1, hi2, rfl⟩
  have hlt : ∀ k ∈ Kj, k < ends (j + 1) := by
    intro k hk
    obtain ⟨i, hi, hj, rfl⟩ := hmem k hk
    have := (hjdx i hi).2.2
    rwa [hj] at this
  set good := Kj.filter (fun k ↦ G₀ ≤ k ∧ k + G₀ ≤ ends (j + 1)) with hgood
  set bad := Kj.filter (fun k ↦ ¬ (G₀ ≤ k ∧ k + G₀ ≤ ends (j + 1))) with hbad
  have hsum : good.card + bad.card = Kj.card := Finset.card_filter_add_card_filter_not _
  have hbadcard : bad.card ≤ 2 * G₀ := by
    have hsub : bad ⊆ Finset.range G₀ ∪ Finset.Ico (ends (j + 1) - G₀) (ends (j + 1)) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
      have := hlt k hk1
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    refine (Finset.card_le_card hsub).trans (Finset.card_union_le _ _ |>.trans ?_)
    simp only [Finset.card_range, Nat.card_Ico]
    omega
  have hgoodcard : good.card ≤ r * G₀ := by
    by_contra hcon
    rw [not_le] at hcon
    have := hSfin j
    have hlt' : Module.finrank ℝ (S j) * G₀ < good.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (hS j)) hcon
    obtain ⟨f, hf, hfs⟩ := exists_separated_ranks good (Module.finrank ℝ (S j)) G₀ hG₀ hlt'
    have hex : ∀ t, ∃ i ∈ items, jdx i = j ∧ K (rec i) = f t :=
      fun t ↦ hmem _ (Finset.mem_filter.mp (hf t)).1
    choose i hi hij hiK using hex
    have hgd : ∀ t, G₀ ≤ f t ∧ f t + G₀ ≤ ends (j + 1) := fun t ↦
      (Finset.mem_filter.mp (hf t)).2
    refine quotient_rank_contradiction L K (S j) G₀ P₁ (fun t ↦ rec (i t))
      (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ A (i t)) (fun t ↦ hA _ (hi t))
      (fun k k' x hx ↦ ?_) (fun t ↦ ?_) (fun x M es hM h1 h2 ↦ ?_)
    · simpa only [hiK] using hfs t
    · simpa only [hiK] using (hgd t).1
    · have h1 := hAlater _ (hi k') x hx
      rw [hij k'] at h1
      have h2 := (hgd k).2
      simp only [hiK]
      omega
    · have h := hspan _ (hi t)
      rwa [hij t] at h
    · refine hsep x M es (hM.trans ?_) h1 h2
      have := hS j
      exact Nat.add_le_add this (Nat.mul_le_mul_right _ (by omega))
  calc Kj.card = good.card + bad.card := hsum.symm
    _ ≤ r * G₀ + 2 * G₀ := Nat.add_le_add hgoodcard hbadcard
    _ = (r + 2) * G₀ := by ring

end RetainedRanks

open Classical in
theorem retained_mass_le {V : Type u} [AddCommGroup V] [Module ℝ V] {R : Type v} [Fintype R]
    {ι : Type w} (K : R → ℕ) (L : R → Submodule ℝ V) (π : R → ℝ)
    (items : Finset ι) (rec : ι → R) (wt : ι → ℝ) (hwt0 : ∀ i ∈ items, 0 ≤ wt i)
    (hwt : ∀ e, ∑ i ∈ items.filter (fun i ↦ rec i = e), wt i ≤ π e)
    {Jn : ℕ} (ends : ℕ → ℕ) (jdx : ι → ℕ)
    (hjdx : ∀ i ∈ items, jdx i < Jn ∧ ends (jdx i) ≤ K (rec i) ∧ K (rec i) < ends (jdx i + 1))
    (S : ℕ → Submodule ℝ V) (hSfin : ∀ j, FiniteDimensional ℝ (S j)) {r P₁ G₀ : ℕ}
    (hS : ∀ j, Module.finrank ℝ (S j) ≤ r)
    (A : ι → Finset R) (hA : ∀ i ∈ items, (A i).card ≤ P₁)
    (hAlater : ∀ i ∈ items, ∀ x ∈ A i, ends (jdx i + 1) ≤ K x)
    (hspan : ∀ i ∈ items, L (rec i) ≤ S (jdx i) ⊔ ⨆ x ∈ A i, L x)
    (hsep : ∀ (x : R) (M : ℕ) (es : Fin M → R), M ≤ r + (r + 1) * P₁ →
      G₀ ≤ K x → (∀ j, K x + G₀ ≤ K (es j)) → ¬ L x ≤ ⨆ j, L (es j))
    (hG₀ : 1 ≤ G₀) {Bh : ℝ}
    (hrank : ∀ k, ∑ e ∈ Finset.univ.filter (fun e ↦ K e = k), π e ≤ Bh) :
    ∑ i ∈ items, wt i ≤ Jn * ((r + 2) * G₀ : ℕ) * Bh := by
  have hBh : 0 ≤ Bh := by
    refine le_trans ?_ (hrank (Finset.univ.sup K + 1))
    have : Finset.univ.filter (fun e ↦ K e = Finset.univ.sup K + 1) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr (fun e _ h ↦ ?_)
      have := Finset.le_sup (f := K) (Finset.mem_univ e)
      omega
    simp [this]
  -- bound for a single rank class
  have hrankmass : ∀ (j k : ℕ),
      ∑ i ∈ (items.filter (fun i ↦ jdx i = j)).filter (fun i ↦ K (rec i) = k), wt i ≤ Bh := by
    intro j k
    set T := (items.filter (fun i ↦ jdx i = j)).filter (fun i ↦ K (rec i) = k)
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.univ.filter (fun e ↦ K e = k))
      (g := rec) (f := wt) (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hi).2)]
    refine le_trans (Finset.sum_le_sum (fun e _ ↦ ?_)) (hrank k)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hwt e)
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1, by simpa using h2⟩
    · intro i hi _
      exact hwt0 i (Finset.mem_filter.mp hi).1
  have hfiber : ∀ j, ∑ i ∈ items.filter (fun i ↦ jdx i = j), wt i ≤ ((r + 2) * G₀ : ℕ) * Bh := by
    intro j
    set Kj := (items.filter (fun i ↦ jdx i = j)).image (fun i ↦ K (rec i)) with hKj
    rw [← Finset.sum_fiberwise_of_maps_to (s := items.filter (fun i ↦ jdx i = j)) (t := Kj)
      (g := fun i ↦ K (rec i)) (f := wt) (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
    calc _ ≤ ∑ _k ∈ Kj, Bh := Finset.sum_le_sum (fun k _ ↦ hrankmass j k)
      _ = Kj.card * Bh := by simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hBh
        exact_mod_cast RetainedRanks.card_ranks_le K L items rec ends jdx hjdx S hSfin hS A hA
          hAlater hspan hsep hG₀ j
  rw [← Finset.sum_fiberwise_of_maps_to (s := items) (t := Finset.range Jn) (g := jdx) (f := wt)
    (fun i hi ↦ Finset.mem_range.mpr (hjdx i hi).1)]
  calc _ ≤ ∑ _j ∈ Finset.range Jn, (((r + 2) * G₀ : ℕ) : ℝ) * Bh :=
        Finset.sum_le_sum (fun j _ ↦ hfiber j)
    _ = _ := by simp [mul_assoc]

end MultilinearJumps

end
