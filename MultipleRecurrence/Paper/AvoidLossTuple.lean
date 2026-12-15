module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.AvoidDefs

/-! # Lemma `avoid`: sums over label tuples

The sum over the tuples supported exactly on `V` of a product over the slots factors as the
product of the label sums, and a tuple on `V` splits along `V' ⊆ V` into its two restrictions. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace AvoidLoss

open Classical in
theorem tuple_sum_prod {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] (f : (i : Fin m) → Ω i → ℝ)
    (V : Finset (Fin m)) :
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
        ∏ i, (τ i).elim 1 (fun u => f i u) = ∏ i ∈ V, ∑ u, f i u := by
  set g : (i : Fin m) → Option (Ω i) → ℝ := fun i o =>
    if (o.isSome = true ↔ i ∈ V) then o.elim 1 (f i) else 0 with hg
  have h1 : ∏ i, ∑ o : Option (Ω i), g i o = ∑ τ : LabelTuple Ω, ∏ i, g i (τ i) :=
    Fintype.prod_sum g
  have h2 : ∀ i, ∑ o : Option (Ω i), g i o = if i ∈ V then ∑ u, f i u else 1 := by
    intro i
    rw [Fintype.sum_option]
    by_cases hi : i ∈ V
    · simp [hg, hi]
    · simp [hg, hi]
  have h3 : ∀ τ : LabelTuple Ω, ∏ i, g i (τ i) =
      if (∀ i, (τ i).isSome ↔ i ∈ V) then ∏ i, (τ i).elim 1 (f i) else 0 := by
    intro τ
    simp only [hg]
    rw [Finset.prod_ite_zero]
    simp only [Finset.mem_univ, true_implies]
  simp only [h2] at h1
  simp only [h3] at h1
  rw [Finset.prod_ite_mem Finset.univ V, Finset.univ_inter] at h1
  rw [Finset.sum_filter]
  exact h1.symm

theorem prod_restrict_split {Ω : Fin m → Type} (f : (i : Fin m) → Ω i → ℝ) (V V' : Finset (Fin m))
    (hV' : V' ⊆ V) (τ : LabelTuple Ω) (hτ : ∀ i, (τ i).isSome ↔ i ∈ V) :
    ∏ i, (τ i).elim 1 (fun u => f i u) =
      (∏ i, ((τ.restrict V') i).elim 1 (fun u => f i u)) *
        ∏ i, ((τ.restrict (V \ V')) i).elim 1 (fun u => f i u) := by
  have _ := hV'
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ V'
  · have h2 : i ∉ V \ V' := by simp [h1]
    simp [LabelTuple.restrict, h1, h2]
  · by_cases h2 : i ∈ V
    · have h3 : i ∈ V \ V' := by simp [h1, h2]
      simp [LabelTuple.restrict, h1, h3]
    · have h3 : i ∉ V \ V' := by simp [h2]
      have : τ i = none := by
        by_contra hne
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hne
        exact h2 ((hτ i).1 (by simp [hu]))
      simp [LabelTuple.restrict, h1, h3, this]

open Classical in
theorem sum_split {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] (V V' : Finset (Fin m))
    (hV' : V' ⊆ V) (Φ1 Φ2 : LabelTuple Ω → ℝ) :
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
        Φ1 (τ.restrict V') * Φ2 (τ.restrict (V \ V')) =
      (∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple Ω => ∀ i, (τ i).isSome ↔ i ∈ V'), Φ1 τ) *
        ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple Ω => ∀ i, (τ i).isSome ↔ i ∈ V \ V'),
          Φ2 τ := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun τ _ => (τ.restrict V', τ.restrict (V \ V')))
    (fun p _ => fun j => if j ∈ V' then p.1 j else p.2 j) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hτ ⊢
    constructor
    · intro i
      by_cases h : i ∈ V'
      · simp [LabelTuple.restrict, h, hτ i, hV' h]
      · simp [LabelTuple.restrict, h]
    · intro i
      by_cases h : i ∈ V \ V'
      · have h1 := (hτ i).2 (Finset.mem_sdiff.1 h).1
        simp [LabelTuple.restrict, h, h1]
      · simp [LabelTuple.restrict, h]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
    intro i
    by_cases h : i ∈ V'
    · simp [h, hp.1 i, hV' h]
    · by_cases h2 : i ∈ V
      · have := (hp.2 i)
        simp [h, h2, this]
      · have := (hp.2 i)
        simp [h, h2, this]
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    funext i
    by_cases h : i ∈ V'
    · simp [LabelTuple.restrict, h]
    · by_cases h2 : i ∈ V
      · simp [LabelTuple.restrict, h, h2]
      · have : τ i = none := by
          by_contra hne
          obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hne
          exact h2 ((hτ i).1 (by simp [hu]))
        simp [LabelTuple.restrict, h, h2, this]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp
    refine Prod.ext ?_ ?_
    · funext i
      by_cases h : i ∈ V'
      · simp [LabelTuple.restrict, h]
      · have : p.1 i = none := by
          by_contra hne
          obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hne
          exact h ((hp.1 i).1 (by simp [hu]))
        simp [LabelTuple.restrict, h, this]
    · funext i
      by_cases h : i ∈ V \ V'
      · have h' : i ∉ V' := (Finset.mem_sdiff.1 h).2
        simp [LabelTuple.restrict, h, h']
      · by_cases h' : i ∈ V'
        · have : p.2 i = none := by
            by_contra hne
            obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hne
            exact h ((hp.2 i).1 (by simp [hu]))
          simp [LabelTuple.restrict, h, this]
        · have : p.2 i = none := by
            by_contra hne
            obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hne
            exact h ((hp.2 i).1 (by simp [hu]))
          simp [LabelTuple.restrict, h, this]
  · intro τ hτ
    rfl

end AvoidLoss

end MultilinearJumps

end
