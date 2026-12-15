module

public import MultipleRecurrence.Basecase.Assembly
public import MultipleRecurrence.Paper.AdjFromD1
public import MultipleRecurrence.Paper.PositiveComparisonAll

/-! # (d1) closed: the comparison, signed testing, dual and `adj` statements unconditionally

The base case `d1 : D1Statement` is `BasecaseSetup.d1_of_round_construction`; the corollaries
below discharge the (d1) hypothesis of the Section 7 chain (`positiveComparison_of_d1`,
`signedTesting_of_d1`, `unboundedDual_of_d1`, `cyclicApprox_of_d1`, `adj_of_d1`). -/

@[expose] public section

namespace MultilinearJumps

/-- Display (d1), the base case of `ad:comparison`. -/
theorem d1 : D1Statement := BasecaseSetup.d1_of_round_construction

/-- Proposition `ad:comparison` (positive comparison) in every degree. -/
theorem positiveComparison (d : ℕ) : PositiveComparisonStatement d :=
  positiveComparison_of_d1 d1 d

/-- Lemma `signlem` (signed testing) in every degree. -/
theorem signedTesting (d : ℕ) : SignedTestingStatement d := signedTesting_of_d1 d1 d

/-- Lemma `unboundeddual`. -/
theorem unboundedDual (m d : ℕ) (w : ℝ) : UnboundedDualStatement m d w :=
  unboundedDual_of_d1 d1 m d w

/-- Lemma `cyclicapprox`. -/
theorem cyclicApprox (m d : ℕ) (w : ℝ) : CyclicApproxStatement m d w := cyclicApprox_of_d1 d1 m d w

/-- Lemma `adj` (the signed adjoint approximation). -/
theorem adj {m : ℕ} (b : Fin m → ℤ) (C₀ w : ℝ) : AdjStatement b C₀ w := adj_of_d1 d1 b C₀ w

end MultilinearJumps

end
