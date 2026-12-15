-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import OAI.Combinatorics.Progressions.Linear.AssociatedGradedBasisIndependence

@[expose] public section

namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_associatedGradedPieceMap_of_pure
    {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (j : ℕ) (x : F.AssociatedGraded)
    (hx : basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x = x) :
    ∃ v : F.layer j, F.associatedGradedPieceMap j v = x := by
  have hm := basisCoordinateProjection_mem_span (F.associatedGradedBasis e ω hF)
    {i | ω i = j} x
  change basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x ∈ _ at hm
  rw [hx, ← F.associatedGradedPieceMap_range e ω hF j] at hm
  exact hm

end Erdos3.NilpotentLieFiltration

end

end OAI
