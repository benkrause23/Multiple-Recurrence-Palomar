module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Normalized norms on finite sets

The source's convention (Section 1, line 114 of `sources/Multilinear_Jumps_Standalone.tex`):
`‖F‖_{s,E} = (E_{x ∈ E} |F(x)|^s)^{1/s}` for `1 ≤ s < ∞` and a nonempty finite set `E`, where
`E_{x ∈ E} F(x) = |E|⁻¹ ∑_{x ∈ E} F(x)`. Norms on a finite group with "uniform probability"
(Sections 6–7) are the case `E = univ`. Counting norms `ℓ^s` are not normalized and are not
this definition.

Only `s ≥ 1` (and `E` nonempty) carries the source meaning; other values are junk defaults
that are never used.
-/

@[expose] public section

namespace MultilinearJumps

universe u

/-- The normalized norm `‖F‖_{s,E} = (E_{x ∈ E} |F(x)|^s)^{1/s}` (source, line 114). -/
noncomputable def avgNorm {α : Type u} (E : Finset α) (s : ℝ) (F : α → ℝ) : ℝ :=
  ((E.card : ℝ)⁻¹ * ∑ x ∈ E, |F x| ^ s) ^ (1 / s)

end MultilinearJumps

end
