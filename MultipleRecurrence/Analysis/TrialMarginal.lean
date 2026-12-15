module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-! # The marginal law of one batch in the level space
In the level space `(Is → X) × (It → Ξ)` with weight `∏ i, p (ω i) * ∏ j, κ j ω (ξ j)`, a batch
uses one shift coordinate `k₀` and, for each trial `w`, the table coordinates `e w c`.  Pushing the
level weight forward to `(ω k₀, (w, c) ↦ ξ (e w c))` gives the batch weight
`p x * ∏ w, ∏ c, κ' c (n w x) (ζ w c)`. -/

@[expose] public section

universe u₁ u₂ u₃ u₄ u₅ u₆

namespace MultilinearJumps

namespace TrialMarginal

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

private lemma sum_dep {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (q : I → V → ℝ)
    (hq : ∀ i, ∑ v, q i v = 1) (P : I → Prop) [DecidablePred P] (f : (I → V) → ℝ)
    (hf : ∀ ω ω', (∀ i, P i → ω i = ω' i) → f ω = f ω')
    (c0 : {i // ¬P i} → V) :
    ∑ ω, (∏ i, q i (ω i)) * f ω =
      ∑ a : {i // P i} → V, (∏ i : {i // P i}, q i.1 (a i)) *
          f ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c0)) := by
  rw [sum_pi_split P]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ c : {i // ¬P i} → V,
      (∏ i, q i ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c) i)) *
        f ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c)) =
      ((∏ i : {i // P i}, q i.1 (a i)) *
        f ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c0))) *
        ∏ i : {i // ¬P i}, q i.1 (c i) := by
    intro c
    rw [prod_split]
    have : f ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c)) =
        f ((Equiv.piEquivPiSubtypeProd P (fun _ => V)).symm (a, c0)) :=
      hf _ _ fun i hi => by simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]
    rw [this]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_prod_eq_one (fun i : {i // ¬P i} => q i.1) (fun i => hq i.1), mul_one]

private lemma marginal_fixed {It : Type*} {Ξ : Type*} {Comp : Type*} [Fintype It]
    [DecidableEq It] [Fintype Ξ] [Fintype Comp] [DecidableEq Comp] {R : ℕ} (q : It → Ξ → ℝ)
    (hq : ∀ j, ∑ s, q j s = 1) (e : Fin R → Comp → It) (he : ∀ w, Function.Injective (e w))
    (hdisj : Pairwise fun w w' ↦ ∀ c c', e w c ≠ e w' c')
    (G : (Fin R → Comp → Ξ) → ℝ) :
    ∑ ξ : It → Ξ, (∏ j, q j (ξ j)) * G (fun w c ↦ ξ (e w c)) =
      ∑ ζ : Fin R → Comp → Ξ, (∏ w, ∏ c, q (e w c) (ζ w c)) * G ζ := by
  classical
  let ε : Fin R × Comp → It := fun x ↦ e x.1 x.2
  have hε : Function.Injective ε := by
    rintro ⟨w, c⟩ ⟨w', c'⟩ h
    by_cases hw : w = w'
    · subst hw
      exact congrArg (Prod.mk w) (he w h)
    · exact absurd h (hdisj hw c c')
  let P : It → Prop := fun j ↦ j ∈ Set.range ε
  have hne : ∀ j, Nonempty Ξ := fun j ↦ nonempty_of_sum_one _ (hq j)
  let c0 : {j // ¬P j} → Ξ := fun j ↦ Classical.choice (hne j.1)
  have hf : ∀ ξ ξ' : It → Ξ, (∀ j, P j → ξ j = ξ' j) →
      G (fun w c ↦ ξ (e w c)) = G (fun w c ↦ ξ' (e w c)) := by
    intro ξ ξ' h
    congr 1
    funext w c
    exact h _ ⟨(w, c), rfl⟩
  rw [sum_dep q hq P (fun ξ ↦ G (fun w c ↦ ξ (e w c))) hf c0]
  let σ : Fin R × Comp ≃ Set.range ε := Equiv.ofInjective ε hε
  let τ : (Fin R → Comp → Ξ) ≃ ({j // P j} → Ξ) :=
    (Equiv.curry (Fin R) Comp Ξ).symm.trans (Equiv.arrowCongr σ (Equiv.refl Ξ))
  have hτ : ∀ (ζ : Fin R → Comp → Ξ) (x : Fin R × Comp) (h : P (ε x)),
      τ ζ ⟨ε x, h⟩ = ζ x.1 x.2 := by
    intro ζ x h
    have : σ.symm ⟨ε x, h⟩ = x := σ.symm_apply_eq.2 rfl
    simp [τ, Equiv.arrowCongr, this, Function.uncurry]
  rw [← τ.sum_comp]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  congr 1
  · rw [← Equiv.prod_comp σ,
      ← Fintype.prod_prod_type (fun x : Fin R × Comp ↦ q (e x.1 x.2) (ζ x.1 x.2))]
    refine Finset.prod_congr rfl fun x _ => ?_
    have := hτ ζ x ⟨x, rfl⟩
    simp only [σ, Equiv.ofInjective_apply] at this ⊢
    rw [this]
  · congr 1
    funext w c
    have hp : P (e w c) := ⟨(w, c), rfl⟩
    have := hτ ζ (w, c) hp
    simpa [Equiv.piEquivPiSubtypeProd_symm_apply, hp] using this

private lemma marginal_shift {Is : Type*} {X : Type*} [Fintype Is] [DecidableEq Is] [Fintype X]
    (p : X → ℝ) (hp1 : ∑ a, p a = 1) (k₀ : Is) (H : X → ℝ) :
    ∑ ω : Is → X, (∏ i, p (ω i)) * H (ω k₀) = ∑ x, p x * H x := by
  have h1 : ∀ ω : Is → X, (∏ i, p (ω i)) * H (ω k₀) =
      ∏ i, (if i = k₀ then p (ω i) * H (ω i) else p (ω i)) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ p (ω i)) (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ if i = k₀ then p (ω i) * H (ω i) else p (ω i)) (Finset.mem_univ k₀)]
    simp only [ite_true]
    rw [mul_right_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (x : X) ↦ if i = k₀ then p x * H x else p x)]
  rw [Finset.prod_eq_single k₀]
  · simp
  · intro i _ hi
    simp [hi, hp1]
  · simp

end TrialMarginal

open Classical in
theorem trial_marginal {Is : Type u₁} {It : Type u₂} {X : Type u₃} {Ξ : Type u₄} {Comp : Type u₅}
    {Nn : Type u₆} [Fintype Is] [Fintype It] [Fintype X] [Fintype Ξ] [Fintype Comp]
    (p : X → ℝ) (hp1 : ∑ a, p a = 1) (κ : It → (Is → X) → Ξ → ℝ) (hκ1 : ∀ j ω, ∑ s, κ j ω s = 1)
    (k₀ : Is) {R : ℕ} (e : Fin R → Comp → It) (he : ∀ w, Function.Injective (e w))
    (hdisj : Pairwise fun w w' ↦ ∀ c c', e w c ≠ e w' c')
    (n : Fin R → X → Nn) (κ' : Comp → Nn → Ξ → ℝ)
    (hκ : ∀ w c (ω : Is → X), κ (e w c) ω = κ' c (n w (ω k₀)))
    (B : X × (Fin R → Comp → Ξ) → Prop) :
    ∑ ωξ ∈ Finset.univ.filter (fun ωξ : (Is → X) × (It → Ξ) ↦
        B (ωξ.1 k₀, fun w c ↦ ωξ.2 (e w c))),
      (∏ i, p (ωξ.1 i)) * ∏ j, κ j ωξ.1 (ωξ.2 j) =
    ∑ xζ ∈ Finset.univ.filter (fun xζ : X × (Fin R → Comp → Ξ) ↦ B xζ),
      p xζ.1 * ∏ w, ∏ c, κ' c (n w xζ.1) (xζ.2 w c) := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∀ ω : Is → X, ∑ ξ : It → Ξ, (if B (ω k₀, fun w c ↦ ξ (e w c)) then
        (∏ i, p (ω i)) * ∏ j, κ j ω (ξ j) else 0) =
      (∏ i, p (ω i)) * ∑ ζ : Fin R → Comp → Ξ,
        (∏ w, ∏ c, κ' c (n w (ω k₀)) (ζ w c)) * (if B (ω k₀, ζ) then 1 else 0) := by
    intro ω
    have := TrialMarginal.marginal_fixed (κ · ω) (hκ1 · ω) e he hdisj
      (fun ζ ↦ if B (ω k₀, ζ) then 1 else 0)
    simp_rw [hκ] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : B (ω k₀, fun w c ↦ ξ (e w c)) <;> simp [h]
  simp_rw [h1]
  rw [TrialMarginal.marginal_shift p hp1 k₀ (fun x ↦ ∑ ζ : Fin R → Comp → Ξ,
    (∏ w, ∏ c, κ' c (n w x) (ζ w c)) * (if B (x, ζ) then 1 else 0))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  by_cases h : B (x, ζ) <;> simp [h]

end MultilinearJumps

end
