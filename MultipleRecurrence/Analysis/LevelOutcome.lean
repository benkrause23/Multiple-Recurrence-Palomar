module

public import MultipleRecurrence.Analysis.BlockIndependence
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Per-level existence of spanning batches
A union bound over the parents `π ∈ par`: if for each parent the failure events of the `J` batches
depend on disjoint blocks of the shifts and tables, then the event that every batch fails has
weight at most `(1/4)^J`, so when `|par| (1/4)^J < 1` some outcome gives every parent a spanning
batch. -/

@[expose] public section

universe u v w x y

namespace MultilinearJumps

namespace LevelOutcome

private lemma sum_prod_one {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (q : I → V → ℝ)
    (hq : ∀ i, ∑ v, q i v = 1) : ∑ c : I → V, ∏ i, q i (c i) = 1 := by
  have := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset V)) q
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [hq]

private lemma filter_sum_congr {T : Type*} (a b : Fintype T) (P : T → Prop)
    (da db : DecidablePred P) (f : T → ℝ) :
    @Finset.sum T ℝ _ (@Finset.filter T P da (@Finset.univ T a)) f =
      @Finset.sum T ℝ _ (@Finset.filter T P db (@Finset.univ T b)) f := by
  cases Subsingleton.elim a b
  cases Subsingleton.elim da db
  rfl

end LevelOutcome

open Classical in
theorem exists_level_outcome {It : Type v} [Fintype It] {X : Type w} {Ξ : Type x} [Fintype X]
    [Fintype Ξ] {J : ℕ} (p : X → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (κ : It → (Fin J → X) → Ξ → ℝ) (hκ0 : ∀ j ω s, 0 ≤ κ j ω s)
    (hκ1 : ∀ j ω, ∑ s, κ j ω s = 1) {Par : Type y} (par : Finset Par)
    (St : Par → Fin J → Finset It) (hdt : ∀ π, Pairwise fun k k' ↦ Disjoint (St π k) (St π k'))
    (hκdep : ∀ π k, ∀ j ∈ St π k, ∀ ω ω' : Fin J → X, ω k = ω' k → κ j ω = κ j ω')
    (F : Par → Fin J → (Fin J → X) → (It → Ξ) → Prop)
    (hFdep : ∀ π k ω ξ ω' ξ', ω k = ω' k → (∀ j ∈ St π k, ξ j = ξ' j) →
      (F π k ω ξ ↔ F π k ω' ξ'))
    (hF : ∀ π ∈ par, ∀ k,
      ∑ ωξ ∈ Finset.univ.filter (fun ωξ : (Fin J → X) × (It → Ξ) ↦ F π k ωξ.1 ωξ.2),
        (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j) ≤ 1 / 4)
    (hunion : (par.card : ℝ) * (1 / 4) ^ J < 1) :
    ∃ (ω : Fin J → X) (ξ : It → Ξ), ∀ π ∈ par, ∃ k, ¬ F π k ω ξ := by
  let _ : DecidableEq (Fin J) := fun a b => Classical.propDecidable (a = b)
  have hF' : ∀ π ∈ par, ∀ k,
      ∑ ωξ ∈ Finset.univ.filter (fun ωξ : (Fin J → X) × (It → Ξ) ↦ F π k ωξ.1 ωξ.2),
        (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j) ≤ 1 / 4 := fun π hπ k =>
    (LevelOutcome.filter_sum_congr _ _ _ _ _ _).le.trans (hF π hπ k)
  have hbad : ∀ π ∈ par,
      ∑ ωξ ∈ Finset.univ.filter (fun ωξ : (Fin J → X) × (It → Ξ) ↦ ∀ k, F π k ωξ.1 ωξ.2),
        (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j)
        ≤ (1 / 4) ^ J := by
    intro π hπ
    have hind := block_independence (Is := Fin J) p hp1 κ hκ1 (fun k => ({k} : Finset (Fin J)))
      (St π) (fun k k' hkk' => by simpa using hkk') (hdt π)
      (fun k j hj ω ω' h => hκdep π k j hj ω ω' (h k (by simp)))
      (fun k ω ξ => F π k ω ξ)
      (fun k ω ξ ω' ξ' h1 h2 => hFdep π k ω ξ ω' ξ' (h1 k (by simp)) h2)
    have hprod : ∏ k, ∑ ωξ ∈ Finset.univ.filter
        (fun ωξ : (Fin J → X) × (It → Ξ) ↦ F π k ωξ.1 ωξ.2),
          (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j) ≤ (1 / 4) ^ J := by
      calc ∏ k, ∑ ωξ ∈ Finset.univ.filter (fun ωξ : (Fin J → X) × (It → Ξ) ↦ F π k ωξ.1 ωξ.2),
          (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j)
        ≤ ∏ _k : Fin J, (1 / 4 : ℝ) :=
          Finset.prod_le_prod₀
            (fun k _ => Finset.sum_nonneg fun x _ =>
              mul_nonneg (Finset.prod_nonneg fun i _ => hp0 _)
                (Finset.prod_nonneg fun j _ => hκ0 _ _ _))
            (fun k _ => hF' π hπ k)
      _ = (1 / 4) ^ J := by simp
    exact hind.trans_le hprod
  set w : (Fin J → X) × (It → Ξ) → ℝ :=
    fun ωξ => (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j) with hw
  have hw0 : ∀ ωξ, 0 ≤ w ωξ := fun ωξ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hp0 _) (Finset.prod_nonneg fun j _ => hκ0 _ _ _)
  have htot : ∑ ωξ, w ωξ = 1 := by
    rw [Fintype.sum_prod_type]
    have : ∀ ω : Fin J → X, ∑ ξ : It → Ξ, w (ω, ξ) = ∏ i, p (ω i) := by
      intro ω
      simp only [hw]
      rw [← Finset.mul_sum, LevelOutcome.sum_prod_one (fun j s => κ j ω s) (fun j => hκ1 j ω),
        mul_one]
    simp only [this]
    exact LevelOutcome.sum_prod_one (fun _ a => p a) (fun _ => hp1)
  by_contra hcon0
  have hcon : ∀ ω ξ, ∃ π ∈ par, ∀ k, F π k ω ξ := by
    intro ω ξ
    by_contra h
    apply hcon0
    refine ⟨ω, ξ, fun π hπ => ?_⟩
    by_contra h2
    exact h ⟨π, hπ, fun k => by by_contra hk; exact h2 ⟨k, hk⟩⟩
  have h1 : ∑ ωξ, w ωξ ≤ ∑ ωξ, ∑ π ∈ par,
      if (∀ k, F π k ωξ.1 ωξ.2) then w ωξ else 0 := by
    refine Finset.sum_le_sum fun ωξ _ => ?_
    obtain ⟨π, hπ, hπF⟩ := hcon ωξ.1 ωξ.2
    calc w ωξ = (if (∀ k, F π k ωξ.1 ωξ.2) then w ωξ else 0) := by simp [hπF]
      _ ≤ _ := Finset.single_le_sum (f := fun π => if (∀ k, F π k ωξ.1 ωξ.2) then w ωξ else 0)
          (fun π _ => by split_ifs <;> simp [hw0]) hπ
  rw [Finset.sum_comm] at h1
  have h2 : ∑ π ∈ par, ∑ ωξ : (Fin J → X) × (It → Ξ),
      (if (∀ k, F π k ωξ.1 ωξ.2) then w ωξ else 0) ≤ ∑ _π ∈ par, (1 / 4 : ℝ) ^ J := by
    refine Finset.sum_le_sum fun π hπ => ?_
    rw [← Finset.sum_filter]
    exact hbad π hπ
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  rw [htot] at h1
  exact absurd (h1.trans h2) (not_le.2 hunion)
end MultilinearJumps

end
