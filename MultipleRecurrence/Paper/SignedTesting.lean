module

public import MultipleRecurrence.Tests.Defs
public import MultipleRecurrence.Basic.Norms
public import MultipleRecurrence.Paper.SignCoeff
public import MultipleRecurrence.Analysis.CyclicDual

/-!
# The statement of Lemma `signlem` (signed testing inequality)

Paper `sources/Multilinear_Jumps_Standalone.tex`, lines 579–600 (setting and lemma). The
statement is a `Prop` indexed by the degree `d`, so that the base case (`signlem#base-d0`) and the
induction step can be proved separately and combined. Expectations over `G = ℤ/nℤ` are written
`(n : ℝ)⁻¹ * ∑`, tests are evaluated at the representative `y.val` (paper lines 201–203), and
`‖W‖_{1+β}` is the probability norm `avgNorm`.
-/

@[expose] public section

namespace MultilinearJumps

/-- Lemma `signlem` (signed testing inequality), paper lines 587–600, in the setting of lines
579–585: `G = ℤ/nℤ`, `n` an odd prime, distinct nonzero residues `c_j`, a density
`μ : G → [0, e^p]` with `𝔼 μ = 1`, real one-bounded `χ, u_j`, and the dual function
`D = cycD c μ χ u`. -/
def SignedTestingStatement (d : ℕ) : Prop :=
  ∃ Cd : ℕ, ∀ p δ β : ℝ, 2 ≤ p → 0 < δ → δ < 1 → 0 < β → β ≤ 1 →
  ∀ (n : ℕ) [NeZero n], n.Prime → Odd n → Real.exp ((2 + p + δ⁻¹ + β⁻¹) ^ Cd) ≤ n →
  ∀ c : Fin d → ℤ, (∀ j, ((c j : ℤ) : ZMod n) ≠ 0) →
    (∀ i j, i ≠ j → ((c i : ℤ) : ZMod n) ≠ ((c j : ℤ) : ZMod n)) →
  ∀ μ χ : ZMod n → ℝ, (∀ x, 0 ≤ μ x ∧ μ x ≤ Real.exp p) → (n : ℝ)⁻¹ * ∑ x, μ x = 1 →
    (∀ x, |χ x| ≤ 1) →
  ∀ u : Fin d → ZMod n → ℝ, (∀ j x, |u j x| ≤ 1) →
  ∀ W F : ZMod n → ℝ, (∀ y, 0 ≤ W y) → avgNorm Finset.univ (1 + β) W ≤ 1 → (∀ y, |F y| ≤ 1) →
  (∀ ψ ∈ Nils d ((2 + p + δ⁻¹ + β⁻¹) ^ Cd),
      |(n : ℝ)⁻¹ * ∑ y, F y * ψ (y.val : ℤ)| ≤
        signCoeff d δ * ((n : ℝ)⁻¹ * ∑ y, (1 + W y) * ψ (y.val : ℤ)) +
          Real.exp (-((2 + p + δ⁻¹ + β⁻¹) ^ Cd))) →
  |(n : ℝ)⁻¹ * ∑ y, F y * cycD c μ χ u y| ≤ δ

end MultilinearJumps

end
