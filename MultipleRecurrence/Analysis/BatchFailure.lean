module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import MultipleRecurrence.Analysis.SampleSubspace
public import MultipleRecurrence.Analysis.BatchTrialLaw

/-! # Failure probability of one batch
In a batch with weights `q⁻² ∏_w κ(n_w, ξ_w)` the trial vectors are pairwise independent with the
law of one trial, so by Lemma `sample` on a subspace the probability that `R` trials fail to span
is at most `4 d² / (R κ'²)`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

universe v w

namespace MultilinearJumps

namespace BatchFailure

/-- The batch sample space. -/
abbrev Bt (q R : ℕ) (Ξ : Type v) : Type v := (ZMod q × ZMod q) × (Fin R → Ξ)

/-- The common difference of trial `w`. -/
abbrev nn {q R : ℕ} (c : ZMod q) (w : Fin R) {Ξ : Type v} (ω : Bt q R Ξ) : ZMod q :=
  c + ω.1.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2

set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

section Weights

variable {q : ℕ} {R : ℕ} {Ξ : Type v} [Fintype Ξ] [DecidableEq Ξ]

/-- The weight of an outcome. -/
noncomputable def wt (c : ZMod q) (κ : ZMod q → Ξ → ℝ) (ω : Bt q R Ξ) : ℝ :=
  ((q : ℝ)⁻¹) ^ 2 * ∏ w₀ : Fin R, κ (nn c w₀ ω) (ω.2 w₀)

lemma wt_nonneg (c : ZMod q) {κ : ZMod q → Ξ → ℝ} (hκ0 : ∀ n s, 0 ≤ κ n s) (ω : Bt q R Ξ) :
    0 ≤ wt c κ ω :=
  mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    (Finset.prod_nonneg fun _ _ => hκ0 _ _)

variable [Fact q.Prime]

lemma marg1 (c : ZMod q) (κ : ZMod q → Ξ → ℝ) (hκ1 : ∀ n, ∑ s, κ n s = 1) {β : Type*}
    [DecidableEq β] (g : ZMod q × Ξ → β) (x : β) (j : Fin R) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Bt q R Ξ => g (nn c j ω, ω.2 j) = x), wt c κ ω =
      ∑ p ∈ Finset.univ.filter (fun p : ZMod q × Ξ => g p = x), (q : ℝ)⁻¹ * κ p.1 p.2 := by
  classical
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω : Bt q R Ξ => g (nn c j ω, ω.2 j) = x), wt c κ ω =
      ∑ ω : Bt q R Ξ, if g (nn c j ω, ω.2 j) = x then wt c κ ω else 0 := Finset.sum_filter _ _
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : ZMod q × Ξ => g p = x),
        (q : ℝ)⁻¹ * κ p.1 p.2 =
      ∑ p : ZMod q × Ξ, if g p = x then (q : ℝ)⁻¹ * κ p.1 p.2 else 0 :=
    Finset.sum_filter _ _
  rw [h1, h2, ← Finset.sum_fiberwise Finset.univ (fun ω : Bt q R Ξ => (nn c j ω, ω.2 j))
    (fun ω => if g (nn c j ω, ω.2 j) = x then wt c κ ω else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : ∀ ω ∈ Finset.univ.filter (fun ω : Bt q R Ξ => (nn c j ω, ω.2 j) = p),
      (if g (nn c j ω, ω.2 j) = x then wt c κ ω else 0) = if g p = x then wt c κ ω else 0 :=
    fun ω hω => by rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this]
  by_cases h : g p = x
  · simp only [h, ite_true]
    rw [← batch_trial_law c κ hκ1 j p.1 p.2]
    exact Finset.sum_congr (by ext ω; simp [Prod.ext_iff, nn]) (fun _ _ => rfl)
  · simp [h]

lemma marg2 (hRq : R < q) (c : ZMod q) (κ : ZMod q → Ξ → ℝ) (hκ1 : ∀ n, ∑ s, κ n s = 1)
    {β : Type*} [DecidableEq β] (g : ZMod q × Ξ → β) (x y : β) (j k : Fin R) (hne : j ≠ k) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Bt q R Ξ =>
        g (nn c j ω, ω.2 j) = x ∧ g (nn c k ω, ω.2 k) = y), wt c κ ω =
      (∑ p ∈ Finset.univ.filter (fun p : ZMod q × Ξ => g p = x), (q : ℝ)⁻¹ * κ p.1 p.2) *
      (∑ p ∈ Finset.univ.filter (fun p : ZMod q × Ξ => g p = y), (q : ℝ)⁻¹ * κ p.1 p.2) := by
  classical
  have hR : (∑ p ∈ Finset.univ.filter (fun p : ZMod q × Ξ => g p = x),
        (q : ℝ)⁻¹ * κ p.1 p.2) *
      (∑ p ∈ Finset.univ.filter (fun p : ZMod q × Ξ => g p = y), (q : ℝ)⁻¹ * κ p.1 p.2) =
      ∑ p : ZMod q × Ξ, ∑ r : ZMod q × Ξ, if g p = x ∧ g r = y then
        ((q : ℝ)⁻¹ * κ p.1 p.2) * ((q : ℝ)⁻¹ * κ r.1 r.2) else 0 := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases ha : g p = x <;> by_cases hb : g r = y <;> simp [ha, hb]
  rw [hR, Finset.sum_filter,
    ← Finset.sum_fiberwise Finset.univ
    (fun ω : Bt q R Ξ => ((nn c j ω, ω.2 j), (nn c k ω, ω.2 k)))
    (fun ω => if g (nn c j ω, ω.2 j) = x ∧ g (nn c k ω, ω.2 k) = y then wt c κ ω else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  have : ∀ ω ∈ Finset.univ.filter (fun ω : Bt q R Ξ =>
      ((nn c j ω, ω.2 j), (nn c k ω, ω.2 k)) = (p, r)),
      (if g (nn c j ω, ω.2 j) = x ∧ g (nn c k ω, ω.2 k) = y then wt c κ ω else 0) =
        if g p = x ∧ g r = y then wt c κ ω else 0 := fun ω hω => by
    have h := (Finset.mem_filter.1 hω).2
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  rw [Finset.sum_congr rfl this]
  by_cases h : g p = x ∧ g r = y
  · simp only [h, and_self, ite_true]
    rw [← batch_trial_pair_law hRq c κ hκ1 hne p.1 r.1 p.2 r.2]
    exact Finset.sum_congr (by ext ω; simp [Prod.ext_iff, nn, and_assoc, and_left_comm])
      (fun _ _ => rfl)
  · simp only [h, ite_false, Finset.sum_const_zero]

lemma wt_sum (hR : 1 ≤ R) (c : ZMod q) (κ : ZMod q → Ξ → ℝ) (hκ1 : ∀ n, ∑ s, κ n s = 1) :
    ∑ ω : Bt q R Ξ, wt c κ ω = 1 := by
  classical
  have h := marg1 c κ hκ1 (fun _ => (0 : ℕ)) 0 (⟨0, hR⟩ : Fin R)
  simp only [Finset.filter_true] at h
  rw [h, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [hκ1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : (q : ℝ) ≠ 0 := by
    have := (Fact.out : q.Prime).pos
    exact_mod_cast this.ne'
  simp [ZMod.card, this]

/-- The probability mass function of the batch model. -/
noncomputable def pmf (hR : 1 ≤ R) (c : ZMod q) (κ : ZMod q → Ξ → ℝ) (hκ0 : ∀ n s, 0 ≤ κ n s)
    (hκ1 : ∀ n, ∑ s, κ n s = 1) : PMF (Bt q R Ξ) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (wt c κ ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => wt_nonneg c hκ0 ω), wt_sum hR c κ hκ1]
    simp)

open Classical in
lemma meas_apply [MeasurableSpace (Bt q R Ξ)] [MeasurableSingletonClass (Bt q R Ξ)]
    (hR : 1 ≤ R) (c : ZMod q) (κ : ZMod q → Ξ → ℝ) (hκ0 : ∀ n s, 0 ≤ κ n s)
    (hκ1 : ∀ n, ∑ s, κ n s = 1) (S : Set (Bt q R Ξ)) :
    (pmf hR c κ hκ0 hκ1).toMeasure S =
      ENNReal.ofReal (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ S), wt c κ ω) := by
  classical
  rw [PMF.toMeasure_apply_fintype, Finset.sum_filter,
    ENNReal.ofReal_sum_of_nonneg (fun ω _ => by split_ifs <;> simp [wt_nonneg c hκ0])]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ S <;> simp [Set.indicator, hω, pmf, PMF.ofFintype_apply]

end Weights

open Classical in
/-- The law of the trial vectors, as a function on `H`. -/
noncomputable def lawFun {q : ℕ} [NeZero q] {Ξ : Type v} [Fintype Ξ] {H : Type w}
    (κ : ZMod q → Ξ → ℝ) (vec : ZMod q → Ξ → H) (x : H) : ℝ :=
  ∑ p : ZMod q × Ξ, if vec p.1 p.2 = x then (q : ℝ)⁻¹ * κ p.1 p.2 else 0

open Classical in
lemma lawFun_push {q : ℕ} [NeZero q] {Ξ : Type v} [Fintype Ξ] {H : Type w}
    (κ : ZMod q → Ξ → ℝ) (vec : ZMod q → Ξ → H) (φ : H → ℝ) :
    ∑ x ∈ Finset.univ.image (fun p : ZMod q × Ξ => vec p.1 p.2), φ x * lawFun κ vec x =
      ∑ p : ZMod q × Ξ, (q : ℝ)⁻¹ * κ p.1 p.2 * φ (vec p.1 p.2) := by
  unfold lawFun
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : ∀ x, φ x * (if vec p.1 p.2 = x then (q : ℝ)⁻¹ * κ p.1 p.2 else 0) =
      if vec p.1 p.2 = x then (q : ℝ)⁻¹ * κ p.1 p.2 * φ (vec p.1 p.2) else 0 := by
    intro x
    by_cases h : vec p.1 p.2 = x
    · subst h; simp [mul_comm]
    · simp [h]
  simp only [this]
  rw [Finset.sum_ite_eq]
  simp

end BatchFailure

set_option linter.unusedDecidableInType false in
open BatchFailure in
open Classical in
theorem batch_failure_le {q : ℕ} [Fact q.Prime] {R : ℕ} (hRq : R < q) (hR : 1 ≤ R) (c : ZMod q)
    {Ξ : Type v} [Fintype Ξ] [DecidableEq Ξ] (κ : ZMod q → Ξ → ℝ) (hκ0 : ∀ n s, 0 ≤ κ n s)
    (hκ1 : ∀ n, ∑ s, κ n s = 1) {H : Type w} [AddCommGroup H] [Module ℝ H]
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] (vec : ZMod q → Ξ → H)
    (hvecV : ∀ n s, vec n s ∈ V) {κ' : ℝ} (hκ' : 0 < κ')
    (hesc : ∀ W' : Submodule ℝ H, W' ≤ V → W' ≠ V →
      κ' ≤ ∑ n, ∑ s, (q : ℝ)⁻¹ * κ n s * (if vec n s ∈ W' then 0 else 1)) :
    ∑ ω ∈ Finset.univ.filter (fun ω : (ZMod q × ZMod q) × (Fin R → Ξ) ↦
        Submodule.span ℝ (Set.range fun w : Fin R ↦
          vec (c + ω.1.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2) (ω.2 w)) ≠ V),
      ((q : ℝ)⁻¹) ^ 2 * ∏ w₀ : Fin R,
        κ (c + ω.1.1 + (((w₀ : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2) (ω.2 w₀) ≤
      4 * (Module.finrank ℝ V : ℝ) ^ 2 / (R * κ' ^ 2) := by
  by_cases h0 : Module.finrank ℝ V = 0
  · have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hemp : Finset.univ.filter (fun ω : (ZMod q × ZMod q) × (Fin R → Ξ) ↦
        Submodule.span ℝ (Set.range fun w : Fin R ↦
          vec (c + ω.1.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2) (ω.2 w)) ≠ V) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun ω _ => ?_
      rw [not_not]
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        exact hvecV _ _
      · rw [hbot]; exact bot_le
    rw [hemp, Finset.sum_empty]
    have : (0 : ℝ) ≤ 4 * (Module.finrank ℝ V : ℝ) ^ 2 / (R * κ' ^ 2) := by positivity
    exact this
  · have hV : 1 ≤ Module.finrank ℝ V := Nat.one_le_iff_ne_zero.2 h0
    let : MeasurableSpace (Bt q R Ξ) := ⊤
    have : MeasurableSingletonClass (Bt q R Ξ) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    set μ : Measure (Bt q R Ξ) := (pmf hR c κ hκ0 hκ1).toMeasure with hμ
    have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
    set P : H →₀ ℝ := Finsupp.onFinset (Finset.univ.image (fun p : ZMod q × Ξ => vec p.1 p.2))
      (lawFun κ vec) (by
        intro x hx
        by_contra hx'
        apply hx
        unfold lawFun
        apply Finset.sum_eq_zero
        intro p _
        refine ite_eq_right_iff.2 fun h => ?_
        exact (hx' (Finset.mem_image.2 ⟨p, Finset.mem_univ _, h⟩)).elim) with hPdef
    have hPx : ∀ x, P x = lawFun κ vec x := fun x => rfl
    have hP : ∀ x, 0 ≤ P x := by
      intro x
      rw [hPx]
      unfold lawFun
      refine Finset.sum_nonneg fun p _ => ?_
      split_ifs
      · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hκ0 _ _)
      · exact le_rfl
    have hPsub : P.support ⊆ Finset.univ.image (fun p : ZMod q × Ξ => vec p.1 p.2) :=
      Finsupp.support_onFinset_subset
    have hq : (q : ℝ) ≠ 0 := by
      have := (Fact.out : q.Prime).pos
      exact_mod_cast this.ne'
    have hP1 : P.sum (fun _ p ↦ p) = 1 := by
      rw [Finsupp.sum_of_support_subset P hPsub (fun _ p ↦ p) (fun _ _ => rfl)]
      have := lawFun_push κ vec (fun _ => 1)
      simp only [one_mul, mul_one] at this
      simp only [hPx]
      rw [this, ← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [hκ1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      simp [ZMod.card, hq]
    have hPV : ∀ x ∈ P.support, x ∈ V := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 (hPsub hx)
      exact hvecV _ _
    have hspan : ∀ W' : Submodule ℝ H, W' ≤ V → W' ≠ V →
        κ' ≤ ∑ x ∈ P.support, if x ∈ W' then 0 else P x := by
      intro W' h1 h2
      refine (hesc W' h1 h2).trans (le_of_eq ?_)
      have hpush := lawFun_push κ vec (fun x => if x ∈ W' then 0 else 1)
      have hterm : ∀ x, (if x ∈ W' then 0 else P x) =
          (if x ∈ W' then 0 else 1) * lawFun κ vec x := by
        intro x
        by_cases hx : x ∈ W' <;> simp [hx, hPx]
      calc ∑ n, ∑ s, (q : ℝ)⁻¹ * κ n s * (if vec n s ∈ W' then 0 else 1)
          = ∑ p : ZMod q × Ξ, (q : ℝ)⁻¹ * κ p.1 p.2 *
              (if vec p.1 p.2 ∈ W' then 0 else 1) := by rw [Fintype.sum_prod_type]
        _ = ∑ x ∈ Finset.univ.image (fun p : ZMod q × Ξ => vec p.1 p.2),
              (if x ∈ W' then 0 else 1) * lawFun κ vec x := hpush.symm
        _ = ∑ x ∈ P.support, (if x ∈ W' then 0 else 1) * lawFun κ vec x := by
            refine (Finset.sum_subset hPsub ?_).symm
            intro x _ hx
            rw [← hterm]
            simp [Finsupp.notMem_support_iff.1 hx]
        _ = _ := by simp only [hterm]
    let a : Fin R → Bt q R Ξ → H := fun j ω => vec (nn c j ω) (ω.2 j)
    have hlaw : ∀ j x, μ (a j ⁻¹' {x}) = ENNReal.ofReal (P x) := by
      intro j x
      rw [hμ, meas_apply]
      congr 1
      have := marg1 c κ hκ1 (fun p : ZMod q × Ξ => vec p.1 p.2) x j
      refine (Finset.sum_congr (by ext ω; simp [a, nn]) (fun _ _ => rfl)).trans
        (this.trans ?_)
      rw [hPx]
      unfold lawFun
      rw [Finset.sum_filter]
    have hind : Pairwise fun j k ↦ ∀ x y,
        μ (a j ⁻¹' {x} ∩ a k ⁻¹' {y}) = μ (a j ⁻¹' {x}) * μ (a k ⁻¹' {y}) := by
      intro j k hjk x y
      rw [hlaw j x, hlaw k y, ← ENNReal.ofReal_mul (hP x), hμ, meas_apply]
      congr 1
      have := marg2 hRq c κ hκ1 (fun p : ZMod q × Ξ => vec p.1 p.2) x y j k hjk
      refine (Finset.sum_congr (by ext ω; simp [a, nn]) (fun _ _ => rfl)).trans
        (this.trans ?_)
      rw [hPx, hPx]
      unfold lawFun
      rw [Finset.sum_filter, Finset.sum_filter]
    have hsamp := sample_spanning_in_subspace μ V hV P hP hP1 hPV hκ' hspan hR a hlaw hind
    rw [hμ, meas_apply] at hsamp
    have hnn : (0 : ℝ) ≤ 4 * (Module.finrank ℝ V : ℝ) ^ 2 / (R * κ' ^ 2) := by positivity
    rw [ENNReal.ofReal_le_ofReal_iff hnn] at hsamp
    refine le_trans (le_of_eq ?_) hsamp
    refine Finset.sum_congr (by ext ω; simp [a, nn]) (fun ω _ => rfl)

end MultilinearJumps

end
