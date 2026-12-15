module

public import OAI.Combinatorics.Progressions.Linear.ShiftFailurePositiveBasis
public import OAI.Combinatorics.Progressions.Estimates.CommonPositivePartitionRefinement
public import MultipleRecurrence.Recovery.BasisGivenTests

/-! # An adapted positive shift basis from given tests

Makes the basis of `MultilinearJumps.RecoveryBasis.exists_basis_given_tests` adapted
(`PositiveShiftBasis.exists_adapted`, which preserves `shifts` and the values of the tests) and
enlarges the budget with `PositiveShiftBasis.mono`. -/

@[expose] public section

open OAI.Erdos3
open scoped BigOperators TensorProduct

namespace MultilinearJumps

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

/-- Adapted from `OAI.Erdos3.exists_adapted_basis_of_shift_failure` (vendor/openai-math,
Apache-2.0), starting from the given tests. -/
theorem exists_positive_basis_of_given_tests (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p →
    ∀ a J : ZMod N → ℝ, (∀ x, |a x| ≤ Real.exp p) → (∀ x, 0 ≤ J x ∧ J x ≤ Real.exp p) →
    ∀ H : Finset (ZMod N), Real.exp (-p) * N ≤ H.card →
    ∀ F : ZMod N → ZMod N → ℝ, (∀ h ∈ H, PositiveCyclicNiltest.{0} s N p (F h)) →
      (∀ h ∈ H, Real.exp (-p) < 𝔼 n, a n * J (n + h) * F h n) →
    ∃ B : PositiveShiftBasis.{0} s N ((p + C) ^ C) a J, B.shifts ⊆ H ∧
      (∃ weight : Fin B.dim → ℕ, ∀ i, B.model.filtration.layer i =
        Submodule.span ℚ (B.model.basis '' {j | i ≤ weight j})) ∧
      ∀ h ∈ B.shifts, |𝔼 n, a n * J (n + h) * F h n -
        𝔼 n, a n * J (n + h) * ((B.test h).evalCyclic N (fun _ => n)).re| ≤
          Real.exp (-p) / 2 := by
  obtain ⟨c, _, hbasis⟩ := RecoveryBasis.exists_basis_given_tests s
  obtain ⟨k, _, hadapt⟩ := PositiveShiftBasis.exists_adapted
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C c) ^ c + Polynomial.C k) ^ k)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp a J ha hJ H hcard F hF hviolation
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨B, hsub, hclose⟩ := hbasis hp0 a J ha hJ H hcard F hF hviolation
  obtain ⟨B', hcount, ⟨weight, hweight⟩, hshifts, _, heval⟩ := hadapt B
  have hbound : ((p + c) ^ c + k) ^ k ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp0
  refine ⟨B'.mono hbound, ?_, ⟨weight, hweight⟩, ?_⟩
  · exact hshifts ▸ hsub
  · intro h hh
    have hh' : h ∈ B.shifts := hshifts ▸ hh
    have hq : ∀ n, ((B'.test h).evalCyclic N (fun _ => n)) =
        ((B.test h).evalCyclic N (fun _ => n)) := fun n => heval h _
    have := hclose h hh'
    simpa only [PositiveShiftBasis.mono, hq] using this

end MultilinearJumps

end
