module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import MultipleRecurrence.Analysis.SampleSubspace
public import MultipleRecurrence.Analysis.FormalSiteLaw

/-! # Existence of spanning starts
For the formal sites `y(c) = Y + ∑ c_ℓ Z_ℓ` with independent marks, every requested label whose
trials escape each proper subspace with probability at least `κ'` is spanned by its trials at some
outcome, provided the union bound `4 |req| d² / (2^t κ'²) < 1` holds. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

universe u v w x

namespace MultilinearJumps

namespace SpanningStarts

/-- The sample space of formal sites and marks. -/
abbrev Om (G : Type u) (Ξ : Type v) (t : ℕ) : Type _ :=
  (G × (Fin t → G)) × ((Fin t → Fin 2) → Ξ)

section Weights

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
  {Ξ : Type v} [Fintype Ξ] [DecidableEq Ξ]

omit [DecidableEq G] [Fintype Ξ] [DecidableEq Ξ] in
/-- The formal site indexed by `c`. -/
def site (c : Fin t → Fin 2) (ω : Om G Ξ t) : G :=
  ω.1.1 + ∑ l, ((c l : ℕ) • ω.1.2 l)

omit [DecidableEq G] [Fintype Ξ] [DecidableEq Ξ] in
/-- The weight of an outcome. -/
noncomputable def wt (κ : G → Ξ → ℝ) (ω : Om G Ξ t) : ℝ :=
  ((Fintype.card G : ℝ)⁻¹) ^ (t + 1) * ∏ c₀ : Fin t → Fin 2, κ (site c₀ ω) (ω.2 c₀)

omit [DecidableEq G] [Fintype Ξ] [DecidableEq Ξ] in
lemma wt_nonneg {κ : G → Ξ → ℝ} (hκ0 : ∀ y s, 0 ≤ κ y s) (ω : Om G Ξ t) : 0 ≤ wt κ ω :=
  mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    (Finset.prod_nonneg fun _ _ => hκ0 _ _)

lemma fiber1 (κ : G → Ξ → ℝ) (hκ1 : ∀ y, ∑ s, κ y s = 1) (c : Fin t → Fin 2) (p : G × Ξ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Om G Ξ t => (site c ω, ω.2 c) = p), wt κ ω =
      (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2 := by
  rw [← formal_site_law κ hκ1 c p.1 p.2]
  exact Finset.sum_congr (by ext ω; simp [site, Prod.ext_iff]) (fun _ _ => rfl)

lemma fiber2 (κ : G → Ξ → ℝ) (hκ1 : ∀ y, ∑ s, κ y s = 1) (c c' : Fin t → Fin 2) (hne : c ≠ c')
    (p q : G × Ξ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Om G Ξ t =>
      ((site c ω, ω.2 c), (site c' ω, ω.2 c')) = (p, q)), wt κ ω =
      ((Fintype.card G : ℝ)⁻¹ * κ p.1 p.2) * ((Fintype.card G : ℝ)⁻¹ * κ q.1 q.2) := by
  rw [← formal_site_pair_law κ hκ1 c c' hne p.1 q.1 p.2 q.2]
  exact Finset.sum_congr (by ext ω; simp [site, Prod.ext_iff, and_assoc]) (fun _ _ => rfl)

omit [DecidableEq G] [DecidableEq Ξ] in
lemma marg1 (κ : G → Ξ → ℝ) (hκ1 : ∀ y, ∑ s, κ y s = 1) {β : Type*} [DecidableEq β]
    (g : G × Ξ → β) (x : β) (c : Fin t → Fin 2) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Om G Ξ t => g (site c ω, ω.2 c) = x), wt κ ω =
      ∑ p ∈ Finset.univ.filter (fun p : G × Ξ => g p = x),
        (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2 := by
  classical
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω : Om G Ξ t => g (site c ω, ω.2 c) = x), wt κ ω =
      ∑ ω : Om G Ξ t, if g (site c ω, ω.2 c) = x then wt κ ω else 0 := Finset.sum_filter _ _
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : G × Ξ => g p = x),
        (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2 =
      ∑ p : G × Ξ, if g p = x then (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2 else 0 :=
    Finset.sum_filter _ _
  rw [h1, h2, ← Finset.sum_fiberwise Finset.univ (fun ω : Om G Ξ t => (site c ω, ω.2 c))
    (fun ω => if g (site c ω, ω.2 c) = x then wt κ ω else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : ∀ ω ∈ Finset.univ.filter (fun ω : Om G Ξ t => (site c ω, ω.2 c) = p),
      (if g (site c ω, ω.2 c) = x then wt κ ω else 0) = if g p = x then wt κ ω else 0 :=
    fun ω hω => by rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this]
  by_cases h : g p = x
  · simp only [h, ite_true]
    exact fiber1 κ hκ1 c p
  · simp [h]

omit [DecidableEq G] [DecidableEq Ξ] in
lemma marg2 (κ : G → Ξ → ℝ) (hκ1 : ∀ y, ∑ s, κ y s = 1) {β : Type*} [DecidableEq β]
    (g : G × Ξ → β) (x y : β) (c c' : Fin t → Fin 2) (hne : c ≠ c') :
    ∑ ω ∈ Finset.univ.filter (fun ω : Om G Ξ t =>
        g (site c ω, ω.2 c) = x ∧ g (site c' ω, ω.2 c') = y), wt κ ω =
      (∑ p ∈ Finset.univ.filter (fun p : G × Ξ => g p = x),
        (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2) *
      (∑ p ∈ Finset.univ.filter (fun p : G × Ξ => g p = y),
        (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2) := by
  classical
  have hR : (∑ p ∈ Finset.univ.filter (fun p : G × Ξ => g p = x),
        (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2) *
      (∑ p ∈ Finset.univ.filter (fun p : G × Ξ => g p = y),
        (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2) =
      ∑ p : G × Ξ, ∑ q : G × Ξ, if g p = x ∧ g q = y then
        ((Fintype.card G : ℝ)⁻¹ * κ p.1 p.2) * ((Fintype.card G : ℝ)⁻¹ * κ q.1 q.2) else 0 := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases ha : g p = x <;> by_cases hb : g q = y <;> simp [ha, hb]
  rw [hR, Finset.sum_filter,
    ← Finset.sum_fiberwise Finset.univ
    (fun ω : Om G Ξ t => ((site c ω, ω.2 c), (site c' ω, ω.2 c')))
    (fun ω => if g (site c ω, ω.2 c) = x ∧ g (site c' ω, ω.2 c') = y then wt κ ω else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have : ∀ ω ∈ Finset.univ.filter (fun ω : Om G Ξ t =>
      ((site c ω, ω.2 c), (site c' ω, ω.2 c')) = (p, q)),
      (if g (site c ω, ω.2 c) = x ∧ g (site c' ω, ω.2 c') = y then wt κ ω else 0) =
        if g p = x ∧ g q = y then wt κ ω else 0 := fun ω hω => by
    have h := (Finset.mem_filter.1 hω).2
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  rw [Finset.sum_congr rfl this]
  by_cases h : g p = x ∧ g q = y
  · simp only [h, and_self, ite_true]
    exact fiber2 κ hκ1 c c' hne p q
  · simp only [h, ite_false, Finset.sum_const_zero]

omit [DecidableEq G] [DecidableEq Ξ] in
lemma wt_sum (κ : G → Ξ → ℝ) (hκ1 : ∀ y, ∑ s, κ y s = 1) :
    ∑ ω : Om G Ξ t, wt κ ω = 1 := by
  classical
  have h := marg1 κ hκ1 (t := t) (fun _ => (0 : ℕ)) 0 (fun _ => 0)
  simp only [Finset.filter_true] at h
  rw [h, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [hκ1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : (Fintype.card G : ℝ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this.ne'
  field_simp

/-- The probability mass function of the formal-site model. -/
noncomputable def pmf (κ : G → Ξ → ℝ) (hκ0 : ∀ y s, 0 ≤ κ y s) (hκ1 : ∀ y, ∑ s, κ y s = 1) :
    PMF (Om G Ξ t) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (wt κ ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => wt_nonneg hκ0 ω), wt_sum κ hκ1]
    simp)

omit [DecidableEq G] [DecidableEq Ξ] in
open Classical in
lemma meas_apply [MeasurableSpace (Om G Ξ t)] [MeasurableSingletonClass (Om G Ξ t)]
    (κ : G → Ξ → ℝ) (hκ0 : ∀ y s, 0 ≤ κ y s) (hκ1 : ∀ y, ∑ s, κ y s = 1)
    (S : Set (Om G Ξ t)) :
    (pmf (t := t) κ hκ0 hκ1).toMeasure S =
      ENNReal.ofReal (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ S), wt κ ω) := by
  classical
  rw [PMF.toMeasure_apply_fintype, Finset.sum_filter,
    ENNReal.ofReal_sum_of_nonneg (fun ω _ => by split_ifs <;> simp [wt_nonneg hκ0])]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ S <;> simp [Set.indicator, hω, pmf, PMF.ofFintype_apply]

end Weights

section Law

variable {G : Type u} [AddCommGroup G] [Fintype G] {t : ℕ}
  {Ξ : Type v} [Fintype Ξ] {H : Type w} [AddCommGroup H] [Module ℝ H]

open Classical in
/-- The law of the trial vectors, as a function on `H`. -/
noncomputable def lawFun (κ : G → Ξ → ℝ) (v : G → Ξ → H) (x : H) : ℝ :=
  ∑ p : G × Ξ, if v p.1 p.2 = x then (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2 else 0

omit [AddCommGroup G] [AddCommGroup H] [Module ℝ H] in
open Classical in
lemma lawFun_push (κ : G → Ξ → ℝ) (v : G → Ξ → H) (φ : H → ℝ) :
    ∑ x ∈ Finset.univ.image (fun p : G × Ξ => v p.1 p.2), φ x * lawFun κ v x =
      ∑ p : G × Ξ, (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2 * φ (v p.1 p.2) := by
  unfold lawFun
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : ∀ x, φ x * (if v p.1 p.2 = x then (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2 else 0) =
      if v p.1 p.2 = x then (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2 * φ (v p.1 p.2) else 0 := by
    intro x
    by_cases h : v p.1 p.2 = x
    · subst h; simp [mul_comm]
    · simp [h]
  simp only [this]
  rw [Finset.sum_ite_eq]
  simp

end Law

end SpanningStarts

set_option linter.unusedDecidableInType false in
open SpanningStarts in
open Classical in
theorem exists_spanning_starts {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {t : ℕ} {Ξ : Type v} [Fintype Ξ] [DecidableEq Ξ] (κ : G → Ξ → ℝ) (hκ0 : ∀ y s, 0 ≤ κ y s)
    (hκ1 : ∀ y, ∑ s, κ y s = 1) {H : Type w} [AddCommGroup H] [Module ℝ H] {Lab : Type x}
    (req : Finset Lab) (W : Lab → Submodule ℝ H) (hfin : ∀ ℓ, FiniteDimensional ℝ (W ℓ))
    {d : ℕ} (hdim : ∀ ℓ, Module.finrank ℝ (W ℓ) ≤ d) (vec : Lab → G → Ξ → H)
    (hvecW : ∀ ℓ y s, vec ℓ y s ∈ W ℓ) {κ' : ℝ} (hκ' : 0 < κ')
    (hesc : ∀ ℓ ∈ req, ∀ W' : Submodule ℝ H, W' ≤ W ℓ → W' ≠ W ℓ →
      κ' ≤ ∑ y, ∑ s, (Fintype.card G : ℝ)⁻¹ * κ y s * (if vec ℓ y s ∈ W' then 0 else 1))
    (hfail : 4 * (req.card : ℝ) * d ^ 2 / (2 ^ t * κ' ^ 2) < 1) :
    ∃ (YZ : G × (Fin t → G)) (ξ : (Fin t → Fin 2) → Ξ), ∀ ℓ ∈ req,
      Submodule.span ℝ (Set.range fun c : Fin t → Fin 2 ↦
        vec ℓ (YZ.1 + ∑ l, ((c l : ℕ) • YZ.2 l)) (ξ c)) = W ℓ := by
  let : MeasurableSpace (Om G Ξ t) := ⊤
  have : MeasurableSingletonClass (Om G Ξ t) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  set μ : Measure (Om G Ξ t) := (pmf (t := t) κ hκ0 hκ1).toMeasure with hμ
  have e : Fin (2 ^ t) ≃ (Fin t → Fin 2) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hbound : ∀ ℓ ∈ req, μ {ω : Om G Ξ t | Submodule.span ℝ (Set.range fun c : Fin t → Fin 2 ↦
        vec ℓ (site c ω) (ω.2 c)) ≠ W ℓ} ≤ ENNReal.ofReal (4 * (d : ℝ) ^ 2 / (2 ^ t * κ' ^ 2)) := by
    intro ℓ hℓ
    have := hfin ℓ
    by_cases h0 : Module.finrank ℝ (W ℓ) = 0
    · have hbot : W ℓ = ⊥ := Submodule.finrank_eq_zero.mp h0
      have : {ω : Om G Ξ t | Submodule.span ℝ (Set.range fun c : Fin t → Fin 2 ↦
          vec ℓ (site c ω) (ω.2 c)) ≠ W ℓ} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        refine le_antisymm ?_ ?_
        · refine Submodule.span_le.2 ?_
          rintro _ ⟨c, rfl⟩
          exact hvecW ℓ _ _
        · rw [hbot]; exact bot_le
      rw [this]; simp
    · have hV : 1 ≤ Module.finrank ℝ (W ℓ) := Nat.one_le_iff_ne_zero.2 h0
      set P : H →₀ ℝ := Finsupp.onFinset (Finset.univ.image (fun p : G × Ξ => vec ℓ p.1 p.2))
        (lawFun κ (vec ℓ)) (by
          intro x hx
          by_contra hx'
          apply hx
          unfold lawFun
          apply Finset.sum_eq_zero
          intro p _
          refine ite_eq_right_iff.2 fun h => ?_
          exact (hx' (Finset.mem_image.2 ⟨p, Finset.mem_univ _, h⟩)).elim) with hPdef
      have hPx : ∀ x, P x = lawFun κ (vec ℓ) x := fun x => rfl
      have hP : ∀ x, 0 ≤ P x := by
        intro x
        rw [hPx]
        unfold lawFun
        refine Finset.sum_nonneg fun p _ => ?_
        split_ifs
        · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hκ0 _ _)
        · exact le_rfl
      have hPsub : P.support ⊆ Finset.univ.image (fun p : G × Ξ => vec ℓ p.1 p.2) :=
        Finsupp.support_onFinset_subset
      have hP1 : P.sum (fun _ p ↦ p) = 1 := by
        rw [Finsupp.sum_of_support_subset P hPsub (fun _ p ↦ p) (fun _ _ => rfl)]
        have := lawFun_push κ (vec ℓ) (fun _ => 1)
        simp only [one_mul, mul_one] at this
        simp only [hPx]
        rw [this, ← Finset.mul_sum, Fintype.sum_prod_type]
        simp only [hκ1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have : (Fintype.card G : ℝ) ≠ 0 := by
          have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
          exact_mod_cast this.ne'
        exact inv_mul_cancel₀ this
      have hPV : ∀ x ∈ P.support, x ∈ W ℓ := by
        intro x hx
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 (hPsub hx)
        exact hvecW ℓ _ _
      have hspan : ∀ W' : Submodule ℝ H, W' ≤ W ℓ → W' ≠ W ℓ →
          κ' ≤ ∑ x ∈ P.support, if x ∈ W' then 0 else P x := by
        intro W' h1 h2
        refine (hesc ℓ hℓ W' h1 h2).trans (le_of_eq ?_)
        have hpush := lawFun_push κ (vec ℓ) (fun x => if x ∈ W' then 0 else 1)
        have hterm : ∀ x, (if x ∈ W' then 0 else P x) =
            (if x ∈ W' then 0 else 1) * lawFun κ (vec ℓ) x := by
          intro x
          by_cases hx : x ∈ W' <;> simp [hx, hPx]
        calc ∑ y, ∑ s, (Fintype.card G : ℝ)⁻¹ * κ y s * (if vec ℓ y s ∈ W' then 0 else 1)
            = ∑ p : G × Ξ, (Fintype.card G : ℝ)⁻¹ * κ p.1 p.2 *
                (if vec ℓ p.1 p.2 ∈ W' then 0 else 1) := by rw [Fintype.sum_prod_type]
          _ = ∑ x ∈ Finset.univ.image (fun p : G × Ξ => vec ℓ p.1 p.2),
                (if x ∈ W' then 0 else 1) * lawFun κ (vec ℓ) x := hpush.symm
          _ = ∑ x ∈ P.support, (if x ∈ W' then 0 else 1) * lawFun κ (vec ℓ) x := by
              refine (Finset.sum_subset hPsub ?_).symm
              intro x _ hx
              rw [← hterm]
              simp [Finsupp.notMem_support_iff.1 hx]
          _ = _ := by simp only [hterm]
      let a : Fin (2 ^ t) → Om G Ξ t → H := fun j ω => vec ℓ (site (e j) ω) (ω.2 (e j))
      have hlaw : ∀ j x, μ (a j ⁻¹' {x}) = ENNReal.ofReal (P x) := by
        intro j x
        rw [hμ, meas_apply]
        congr 1
        have := marg1 κ hκ1 (fun p : G × Ξ => vec ℓ p.1 p.2) x (e j)
        refine (Finset.sum_congr (by ext ω; simp [a]) (fun _ _ => rfl)).trans
          (this.trans ?_)
        rw [hPx]
        unfold lawFun
        rw [Finset.sum_filter]
      have hind : Pairwise fun j k ↦ ∀ x y,
          μ (a j ⁻¹' {x} ∩ a k ⁻¹' {y}) = μ (a j ⁻¹' {x}) * μ (a k ⁻¹' {y}) := by
        intro j k hjk x y
        rw [hlaw j x, hlaw k y, ← ENNReal.ofReal_mul (hP x), hμ, meas_apply]
        congr 1
        have := marg2 κ hκ1 (fun p : G × Ξ => vec ℓ p.1 p.2) x y (e j) (e k)
          (fun h => hjk (e.injective h))
        refine (Finset.sum_congr (by ext ω; simp [a]) (fun _ _ => rfl)).trans
          (this.trans ?_)
        rw [hPx, hPx]
        unfold lawFun
        rw [Finset.sum_filter, Finset.sum_filter]
      have hsamp := sample_spanning_in_subspace μ (W ℓ) hV P hP hP1 hPV hκ' hspan
        (R := 2 ^ t) Nat.one_le_two_pow a hlaw hind
      have hset : {ω : Om G Ξ t | Submodule.span ℝ (Set.range fun j => a j ω) ≠ W ℓ} =
          {ω : Om G Ξ t | Submodule.span ℝ (Set.range fun c : Fin t → Fin 2 ↦
            vec ℓ (site c ω) (ω.2 c)) ≠ W ℓ} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [show (Set.range fun j => a j ω) =
          Set.range fun c : Fin t → Fin 2 ↦ vec ℓ (site c ω) (ω.2 c) from
            e.surjective.range_comp (fun c : Fin t → Fin 2 => vec ℓ (site c ω) (ω.2 c))]
      rw [← hset]
      refine hsamp.trans (ENNReal.ofReal_le_ofReal ?_)
      have hd : (Module.finrank ℝ (W ℓ) : ℝ) ≤ d := Nat.cast_le.2 (hdim ℓ)
      have hd0 : (0 : ℝ) ≤ Module.finrank ℝ (W ℓ) := Nat.cast_nonneg _
      push_cast
      gcongr
  have hu : μ (⋃ ℓ ∈ req, {ω : Om G Ξ t | Submodule.span ℝ (Set.range fun c : Fin t → Fin 2 ↦
        vec ℓ (site c ω) (ω.2 c)) ≠ W ℓ}) < 1 := by
    calc _ ≤ ∑ ℓ ∈ req, μ {ω : Om G Ξ t | Submodule.span ℝ (Set.range fun c : Fin t → Fin 2 ↦
          vec ℓ (site c ω) (ω.2 c)) ≠ W ℓ} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ℓ ∈ req, ENNReal.ofReal (4 * (d : ℝ) ^ 2 / (2 ^ t * κ' ^ 2)) :=
          Finset.sum_le_sum hbound
      _ = ENNReal.ofReal ((req.card : ℝ) * (4 * (d : ℝ) ^ 2 / (2 ^ t * κ' ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ < 1 := by
          rw [← ENNReal.ofReal_one]
          refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
          have : (req.card : ℝ) * (4 * (d : ℝ) ^ 2 / (2 ^ t * κ' ^ 2)) =
              4 * (req.card : ℝ) * d ^ 2 / (2 ^ t * κ' ^ 2) := by ring
          linarith
  have hex : ∃ ω, ω ∉ ⋃ ℓ ∈ req, {ω : Om G Ξ t | Submodule.span ℝ
      (Set.range fun c : Fin t → Fin 2 ↦ vec ℓ (site c ω) (ω.2 c)) ≠ W ℓ} := by
    by_contra hcon
    push Not at hcon
    rw [Set.eq_univ_of_forall hcon, measure_univ] at hu
    exact lt_irrefl _ hu
  obtain ⟨ω, hω⟩ := hex
  refine ⟨ω.1, ω.2, fun ℓ hℓ => ?_⟩
  by_contra hne
  exact hω (Set.mem_iUnion₂.2 ⟨ℓ, hℓ, hne⟩)

end MultilinearJumps

end
