module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import MultipleRecurrence.Nilseq.Labels
public import OAI.Combinatorics.Progressions.Nilpotent.SquarefreeBracketHeight
public import OAI.Combinatorics.Progressions.Estimates.RealSubquotientEquiv

/-! # Property N4 layer: restriction and extension of labels

`restrictLabels (qpi Λ₂) = qpi Λ₁` and the characterization of the `exp` of the extension of a
multigraded subalgebra (source line 331).
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace W66A

theorem piRightHom_eq_proj {ι : Type} [Fintype ι] [DecidableEq ι] {L : ι → Type}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] (x : ℝ ⊗[ℚ] (∀ i, L i)) (i : ι) :
    TensorProduct.piRightHom ℚ ℝ ℝ L x i = realificationLieHom (liePiEval (R := ℚ) i) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a f => rfl
  | add x y hx hy => simp [hx, hy]

/-- a vector of `ℝ ⊗ ∏ L_i` is determined by its coordinate projections. -/
theorem pi_ext_real {ι : Type} [Fintype ι] [DecidableEq ι] {L : ι → Type}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {x y : ℝ ⊗[ℚ] (∀ i, L i)}
    (h : ∀ i, realificationLieHom (liePiEval (R := ℚ) i) x =
      realificationLieHom (liePiEval (R := ℚ) i) y) :
    x = y := by
  apply (TensorProduct.piRight ℚ ℝ ℝ L).injective
  funext i
  simp only [TensorProduct.piRight_apply, piRightHom_eq_proj]
  exact h i

/-- extensionality for `AMap` (a map is determined by the coefficients of its logarithm). -/
theorem AMap_ext' {G : Type*} [LieRing G] [LieAlgebra ℚ G] {n : ℕ} {E : NilpotentLieFiltration G n}
    {g h : AMap E} (hgh : ∀ α, coefficients g.log α = coefficients h.log α) : g = h := by
  have : g.log = h.log := coefficients.injective (Finsupp.ext hgh)
  exact NilpotentLieBCHGroup.ext (Subtype.ext this)

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {s : ℕ} (M : Λ → LabelModel s)

theorem realificationLieHom_eval_projLie {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (ℓ : Λ₁)
    (x : ℝ ⊗[ℚ] (∀ ℓ : Λ₂, (M ℓ).L)) :
    realificationLieHom (liePiEval (R := ℚ) ℓ) (realificationLieHom (projLie M h) x) =
      realificationLieHom (liePiEval (R := ℚ) (⟨ℓ.1, h ℓ.2⟩ : Λ₂)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a f => rfl
  | add x y hx hy => simp [hx, hy]

/-- membership in the extension, on the real level. -/
theorem mem_real_extendLabels {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂)
    (U : MGSub (piModel M Λ₁).filtration)
    (α : MultiIndex) (hα : α ≠ 0) (x : ℝ ⊗[ℚ] (∀ ℓ : Λ₂, (M ℓ).L)) :
    x ∈ (extendLabels M h U).real α ↔
      x ∈ ((piModel M Λ₂).filtration.layer (deg α)).baseChange ℝ ∧
        realificationLieHom (projLie M h) x ∈ U.real α := by
  unfold MGSub.real
  have : (extendLabels M h U).U α = (piModel M Λ₂).filtration.layer (deg α) ⊓
      (U.U α).comap (projLie M h).toLinearMap := by simp [extendLabels, hα]
  rw [this, realification_inf, realification_comap, Submodule.mem_inf, Submodule.mem_comap]
  rfl

end

end W66A

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {s : ℕ} (M : Λ → LabelModel s)

theorem restrictLabels_qpi {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) :
    restrictLabels M h (qpi M Λ₂) = qpi M Λ₁ := by
  apply W66A.AMap_ext'
  intro α
  rw [restrictLabels_coef]
  apply W66A.pi_ext_real
  intro ℓ
  rw [W66A.realificationLieHom_eval_projLie M h ℓ, qpi_coefficient M Λ₂ ⟨ℓ.1, h ℓ.2⟩ α,
    qpi_coefficient M Λ₁ ℓ α]

/-- the extension of `U` has `exp` the lifts of `exp U` (normalized maps; `U₀ = 0`). -/
theorem inExp_extendLabels {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (U : MGSub (piModel M Λ₁).filtration)
    (g : AMap (piModel M Λ₂).filtration) (hg : g.Normalized) :
    g.InExp (extendLabels M h U) ↔ (restrictLabels M h g).InExp U := by
  unfold AMap.InExp
  refine forall_congr' fun α => ?_
  rw [restrictLabels_coef]
  by_cases hα : α = 0
  · subst hα
    have h0 : coefficients g.log 0 = 0 := hg
    rw [h0, map_zero]
    simp
  · rw [W66A.mem_real_extendLabels M h U α hα]
    have hl : coefficients g.log α ∈ ((piModel M Λ₂).filtration.layer (deg α)).baseChange ℝ :=
      (mem_adapted_iff _).mp g.coord.property α
    simp only [hl, true_and]

end

end MultilinearJumps.Nilseq

end
