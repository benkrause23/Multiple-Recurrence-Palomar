-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Data.String.Defs
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
@[expose] public section

namespace OAI

section

namespace Erdos3

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem factoredDifference_fderiv (F G R : E → Y) (t : ℝ)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (hR : Differentiable ℝ R)
    (he : ∀ x, F x - G x = t • R x) (x : E) :
    fderiv ℝ F x - fderiv ℝ G x = t • fderiv ℝ R x := by
  rw [← fderiv_sub (hF x) (hG x), show F - G = t • R from funext he,
    fderiv_const_smul (hR x)]

theorem factoredDifference_second_fderiv (F G R : E → Y) (t : ℝ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 2 R)
    (he : ∀ x, F x - G x = t • R x) (x : E) :
    fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x = t • fderiv ℝ (fderiv ℝ R) x := by
  have hF' : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hG' : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hR' : ContDiff ℝ 1 (fderiv ℝ R) := hR.fderiv_right (by norm_num)
  exact factoredDifference_fderiv _ _ _ t (hF'.differentiable one_ne_zero)
    (hG'.differentiable one_ne_zero) (hR'.differentiable one_ne_zero)
    (factoredDifference_fderiv F G R t (hF.differentiable (by norm_num))
      (hG.differentiable (by norm_num)) (hR.differentiable (by norm_num)) he) x

theorem factoredDifference_c2_bounds (F G R : E → Y) (t : ℝ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 2 R)
    (he : ∀ x, F x - G x = t • R x) (x : E) {B₀ B₁ B₂ : ℝ}
    (h₀ : ‖R x‖ ≤ B₀) (h₁ : ‖fderiv ℝ R x‖ ≤ B₁) (h₂ : ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ B₂) :
    ‖F x - G x‖ ≤ |t| * B₀ ∧ ‖fderiv ℝ F x - fderiv ℝ G x‖ ≤ |t| * B₁ ∧
      ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x‖ ≤ |t| * B₂ := by
  rw [he x, factoredDifference_fderiv F G R t (hF.differentiable (by norm_num))
    (hG.differentiable (by norm_num)) (hR.differentiable (by norm_num)) he x,
    factoredDifference_second_fderiv F G R t hF hG hR he x]
  refine ⟨?_, ?_, ?_⟩
  · exact (norm_smul_le t (R x)).trans (mul_le_mul_of_nonneg_left h₀ (abs_nonneg t))
  · exact (ContinuousLinearMap.opNorm_smul_le t (fderiv ℝ R x)).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg t))
  · exact (ContinuousLinearMap.opNorm_smul_le t (fderiv ℝ (fderiv ℝ R) x)).trans
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg t))

end Erdos3

end

end OAI
