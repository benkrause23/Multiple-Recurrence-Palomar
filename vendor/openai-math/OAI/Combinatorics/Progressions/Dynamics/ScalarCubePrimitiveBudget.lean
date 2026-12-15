-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import OAI.Combinatorics.Progressions.Estimates.CoefficientSliceEmbedding
public import OAI.Combinatorics.Progressions.Lattices.ResidueCutoffLengthBudget

@[expose] public section

namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

structure ScalarCubePrimitiveBudget {I : Type*} [Fintype I] [DecidableEq I]
    (s : NormalizedScalarCubeSource I) (A : ℝ≥0) (U : ℝ) : Prop where
  one_le : 1 ≤ U
  dimension_le : (Fintype.card I : ℝ) + 1 ≤ U
  modulus_le : (s.modulusBound : ℝ) ≤ U
  weight_le : (s.weightBound : ℝ) ≤ U
  weightLipschitz_le : (s.weightLipschitz : ℝ) ≤ U
  boundary_le : scalarCubeBoundaryConstant I ≤ U
  grid_le : 2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) ≤ U
  derivative_le : scalarCubeCutoffDerivativeNumerator I A ≤ U
  density_le : paddedResidueDensityCap I s.modulusBound ≤ U

end Erdos3

end

end OAI
