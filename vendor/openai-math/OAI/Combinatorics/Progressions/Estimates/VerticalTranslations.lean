-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import OAI.Combinatorics.Progressions.Fourier.VerticalFrequencyIdentification

@[expose] public section

namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup CircleFourier

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem vertical_left_translate (F : D.Space → ℂ) (eta : L →ₗ[ℚ] ℚ)
    (hF : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
      F (z • x) = character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * F x)
    (a : D.RealGroup) (z : D.RealGroup) (hz : z ∈ D.filtration.realification.subgroup s)
    (x : D.Space) :
    F (a • (z • x)) =
      character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * F (a • x) := by
  have hc : Commute z a := commute_of_lie_eq_zero z a
    (D.filtration.realification.top_layer_central hz a.coord)
  rw [← mul_smul, hc.eq.symm, mul_smul]
  exact hF z hz (a • x)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
