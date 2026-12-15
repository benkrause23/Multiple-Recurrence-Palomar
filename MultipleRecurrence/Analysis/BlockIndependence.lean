module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-! # Independence of events on disjoint blocks
A finite sample space `(Is → X) × (It → Ξ)` with weight `∏ i, p (ω i) * ∏ j, κ j ω (ξ j)`: the
shifts `ω` are independent with law `p`, and the table entries `ξ j` are drawn from a law
`κ j ω` depending on the shifts.  Events depending on pairwise disjoint blocks of shifts and
table entries, whose tables only see the shifts of their own block, are independent. -/

@[expose] public section

universe u v w x

namespace MultilinearJumps

namespace BlockIndependence

private lemma nonempty_of_sum_one {V : Type*} [Fintype V] (q : V → ℝ) (h : ∑ v, q v = 1) :
    Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  simp [Finset.univ_eq_empty] at h

private lemma sum_prod_eq_one {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (q : I → V → ℝ)
    (hq : ∀ i, ∑ v, q i v = 1) : ∑ c : I → V, ∏ i, q i (c i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hq]

private lemma sum_pi_split {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (P : I → Prop)
    [DecidablePred P]
    (F : (I → V) → ℝ) :
    ∑ ω, F ω = ∑ a : {i // P i} → V, ∑ c : {i // ¬P i} → V,
      F ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c)) := by
  rw [← (Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm.sum_comp, Fintype.sum_prod_type]

private lemma prod_split {I V : Type*} [Fintype I] (q : I → V → ℝ)
    (P : I → Prop) [DecidablePred P]
    (a : {i // P i} → V) (c : {i // ¬P i} → V) :
    ∏ i, q i ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c) i) =
      (∏ i : {i // P i}, q i.1 (a i)) * ∏ i : {i // ¬P i}, q i.1 (c i) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.2]

private lemma key {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (q : I → V → ℝ)
    (P : I → Prop) [DecidablePred P]
    (f g : (I → V) → ℝ)
    (hf : ∀ ω ω', (∀ i, P i → ω i = ω' i) → f ω = f ω')
    (hg : ∀ ω ω', (∀ i, ¬P i → ω i = ω' i) → g ω = g ω')
    (a0 : {i // P i} → V) (c0 : {i // ¬P i} → V) :
    ∑ ω, (∏ i, q i (ω i)) * (f ω * g ω) =
      (∑ a : {i // P i} → V, (∏ i : {i // P i}, q i.1 (a i)) *
          f ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c0))) *
        ∑ c : {i // ¬P i} → V, (∏ i : {i // ¬P i}, q i.1 (c i)) *
          g ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a0, c)) := by
  rw [sum_pi_split P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [prod_split]
  have h1 : f ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c)) =
      f ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c0)) :=
    hf _ _ fun i hi => by simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have h2 : g ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c)) =
      g ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a0, c)) :=
    hg _ _ fun i hi => by simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  rw [h1, h2]
  ring

private lemma sum_dep {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (q : I → V → ℝ)
    (hq : ∀ i, ∑ v, q i v = 1) (P : I → Prop) [DecidablePred P] (f : (I → V) → ℝ)
    (hf : ∀ ω ω', (∀ i, P i → ω i = ω' i) → f ω = f ω')
    (c0 : {i // ¬P i} → V) :
    ∑ ω, (∏ i, q i (ω i)) * f ω =
      ∑ a : {i // P i} → V, (∏ i : {i // P i}, q i.1 (a i)) *
          f ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c0)) := by
  have a0 : {i // P i} → V := fun i => Classical.choice (nonempty_of_sum_one _ (hq i.1))
  have := key q P f (fun _ => 1) hf (fun _ _ _ => rfl) a0 c0
  beta_reduce at this
  simp only [mul_one] at this
  rw [this]
  rw [sum_prod_eq_one (fun i : {i // ¬P i} => q i.1) (fun i => hq i.1), mul_one]

private lemma indep_two {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (q : I → V → ℝ)
    (hq : ∀ i, ∑ v, q i v = 1) (P : I → Prop) (f g : (I → V) → ℝ)
    (hf : ∀ ω ω', (∀ i, P i → ω i = ω' i) → f ω = f ω')
    (hg : ∀ ω ω', (∀ i, ¬P i → ω i = ω' i) → g ω = g ω') :
    ∑ ω, (∏ i, q i (ω i)) * (f ω * g ω) =
      (∑ ω, (∏ i, q i (ω i)) * f ω) * ∑ ω, (∏ i, q i (ω i)) * g ω := by
  classical
  have a0 : {i // P i} → V := fun i => Classical.choice (nonempty_of_sum_one _ (hq i.1))
  have c0 : {i // ¬P i} → V := fun i => Classical.choice (nonempty_of_sum_one _ (hq i.1))
  have k1 := key q P f g hf hg a0 c0
  have k2 := key q P f (fun _ => 1) hf (fun _ _ _ => rfl) a0 c0
  have k3 := key q P (fun _ => 1) g (fun _ _ _ => rfl) hg a0 c0
  beta_reduce at k2 k3
  simp only [mul_one, one_mul] at k2 k3
  rw [sum_prod_eq_one (fun i : {i // ¬P i} => q i.1) (fun i => hq i.1)] at k2
  rw [sum_prod_eq_one (fun i : {i // P i} => q i.1) (fun i => hq i.1)] at k3
  rw [k1, k2, k3]
  simp

private lemma indep_prod {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (q : I → V → ℝ)
    (hq : ∀ i, ∑ v, q i v = 1) {J : ℕ} (S : Fin J → Finset I)
    (hS : Pairwise fun k k' ↦ Disjoint (S k) (S k')) (f : Fin J → (I → V) → ℝ)
    (hf : ∀ k ω ω', (∀ i ∈ S k, ω i = ω' i) → f k ω = f k ω') :
    ∑ ω, (∏ i, q i (ω i)) * ∏ k, f k ω = ∏ k, ∑ ω, (∏ i, q i (ω i)) * f k ω := by
  classical
  have main : ∀ K : Finset (Fin J), ∑ ω, (∏ i, q i (ω i)) * ∏ k ∈ K, f k ω =
      ∏ k ∈ K, ∑ ω, (∏ i, q i (ω i)) * f k ω := by
    intro K
    induction K using Finset.induction_on with
    | empty => simpa using sum_prod_eq_one q hq
    | insert k0 K hk0 ih =>
      simp_rw [Finset.prod_insert hk0]
      rw [← ih]
      refine indep_two q hq (fun i => i ∈ S k0) (f k0) (fun ω => ∏ k ∈ K, f k ω)
        (hf k0) ?_
      intro ω ω' h
      refine Finset.prod_congr rfl fun k hk => hf k _ _ fun i hi => h i ?_
      have hne : k ≠ k0 := fun e => hk0 (e ▸ hk)
      exact Finset.disjoint_left.1 (hS hne) hi
  exact main Finset.univ

end BlockIndependence

open Classical in
theorem block_independence {Is : Type u} {It : Type v} [Fintype Is] [Fintype It]
    {X : Type w} {Ξ : Type x} [Fintype X] [Fintype Ξ] (p : X → ℝ) (hp1 : ∑ a, p a = 1)
    (κ : It → (Is → X) → Ξ → ℝ) (hκ1 : ∀ j ω, ∑ s, κ j ω s = 1) {J : ℕ}
    (Ss : Fin J → Finset Is) (St : Fin J → Finset It)
    (hds : Pairwise fun k k' ↦ Disjoint (Ss k) (Ss k'))
    (hdt : Pairwise fun k k' ↦ Disjoint (St k) (St k'))
    (hκdep : ∀ k, ∀ j ∈ St k, ∀ ω ω' : Is → X, (∀ i ∈ Ss k, ω i = ω' i) → κ j ω = κ j ω')
    (E : Fin J → (Is → X) → (It → Ξ) → Prop)
    (hEdep : ∀ k ω ξ ω' ξ', (∀ i ∈ Ss k, ω i = ω' i) → (∀ j ∈ St k, ξ j = ξ' j) →
      (E k ω ξ ↔ E k ω' ξ')) :
    ∑ ωξ ∈ Finset.univ.filter (fun ωξ : (Is → X) × (It → Ξ) ↦ ∀ k, E k ωξ.1 ωξ.2),
        (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j) =
      ∏ k, ∑ ωξ ∈ Finset.univ.filter (fun ωξ : (Is → X) × (It → Ξ) ↦ E k ωξ.1 ωξ.2),
        (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j) := by
  obtain ⟨x0⟩ := BlockIndependence.nonempty_of_sum_one p hp1
  have conv : ∀ (R : (Is → X) → (It → Ξ) → Prop)
      (_ : DecidablePred (fun ωξ : (Is → X) × (It → Ξ) ↦ R ωξ.1 ωξ.2)),
      ∑ ωξ ∈ Finset.univ.filter (fun ωξ : (Is → X) × (It → Ξ) ↦ R ωξ.1 ωξ.2),
        (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j) =
      ∑ ω, (∏ i, p (ω i)) * ∑ ξ, (∏ j, κ j ω (ξ j)) * (if R ω ξ then 1 else 0) := by
    intro R _
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : R ω ξ <;> simp [h]
  set Q : Fin J → (Is → X) → ℝ := fun k ω =>
    ∑ ξ, (∏ j, κ j ω (ξ j)) * (if E k ω ξ then 1 else 0) with hQ
  have hQdep : ∀ k ω ω', (∀ i ∈ Ss k, ω i = ω' i) → Q k ω = Q k ω' := by
    intro k ω ω' h
    have hne : ∀ j, Nonempty Ξ := fun j =>
      BlockIndependence.nonempty_of_sum_one _ (hκ1 j (fun _ => x0))
    let c0 : {j // ¬ j ∈ St k} → Ξ := fun j => Classical.choice (hne j.1)
    have hS : ∀ ω'' : Is → X, Q k ω'' =
        ∑ a : {j // j ∈ St k} → Ξ, (∏ j : {j // j ∈ St k}, κ j.1 ω'' (a j)) *
          (if E k ω'' ((Equiv.piEquivPiSubtypeProd (fun j => j ∈ St k) (fun _ => Ξ)).symm
            (a, c0)) then 1 else 0) := by
      intro ω''
      convert BlockIndependence.sum_dep (fun j => κ j ω'') (fun j => hκ1 j ω'')
        (fun j => j ∈ St k) (fun ξ => if E k ω'' ξ then 1 else 0) ?_ c0
      intro ξ ξ' hξ
      have := hEdep k ω'' ξ ω'' ξ' (fun _ _ => rfl) hξ
      simp [this]
    rw [hS ω, hS ω']
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [hκdep k j.1 j.2 ω ω' h]
    · have := hEdep k ω
        ((Equiv.piEquivPiSubtypeProd (fun j => j ∈ St k) (fun _ => Ξ)).symm (a, c0)) ω'
        ((Equiv.piEquivPiSubtypeProd (fun j => j ∈ St k) (fun _ => Ξ)).symm (a, c0)) h
        (fun _ _ => rfl)
      simp [this]
  have hI : ∀ ω, ∑ ξ, (∏ j, κ j ω (ξ j)) * (if ∀ k, E k ω ξ then 1 else 0) =
      ∏ k, Q k ω := by
    intro ω
    have := BlockIndependence.indep_prod (fun j => κ j ω) (fun j => hκ1 j ω) St hdt
      (fun k ξ => if E k ω ξ then 1 else 0) (by
        intro k ξ ξ' h
        have := hEdep k ω ξ ω ξ' (fun _ _ => rfl) h
        simp [this])
    have hb : ∀ ξ, (if ∀ k, E k ω ξ then (1 : ℝ) else 0) = ∏ k, if E k ω ξ then (1 : ℝ) else 0 :=
      fun ξ => by simp [Finset.prod_boole]
    simp_rw [hb]
    exact this
  rw [conv (fun ω ξ => ∀ k, E k ω ξ) _, Finset.prod_congr rfl fun k _ => conv (E k) _]
  have h2 := BlockIndependence.indep_prod (fun _ => p) (fun _ => hp1) Ss hds Q hQdep
  refine Eq.trans ?_ h2
  refine Finset.sum_congr rfl fun ω _ => ?_
  convert congrArg (HMul.hMul (∏ i, p (ω i))) (hI ω)

end MultilinearJumps

end
