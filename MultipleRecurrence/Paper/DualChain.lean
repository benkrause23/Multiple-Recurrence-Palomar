module

public import MultipleRecurrence.Paper.SignedTestingStep
public import MultipleRecurrence.Paper.SignedTestingZero
public import MultipleRecurrence.Paper.PositiveComparisonAll
public import MultipleRecurrence.Paper.UnboundedDual
public import MultipleRecurrence.Paper.CyclicApprox

/-!
# Section 7 chain from (d1): signed testing, unbounded duals and cyclic approximation

Lemma `signlem` in every degree (base case `signedTesting_zero`, step `signedTesting_succ`, with
Proposition `ad:comparison` from `positiveComparison_of_d1`), then Lemmas `unboundeddual` and
`cyclicapprox`. Everything is relative to (d1) (`eq:d1`), the stopping estimate of Appendix A.
-/

@[expose] public section

namespace MultilinearJumps

/-- Lemma `signlem` in every degree, from (d1). -/
theorem signedTesting_of_d1 (h1 : D1Statement) : ∀ d, SignedTestingStatement d := by
  intro d
  induction d with
  | zero => exact signedTesting_zero
  | succ k ih => exact signedTesting_succ k ih (positiveComparison_of_d1 h1 (k + 1))

/-- Lemma `unboundeddual`, from (d1). -/
theorem unboundedDual_of_d1 (h1 : D1Statement) (m d : ℕ) (w : ℝ) :
    UnboundedDualStatement m d w :=
  unboundedDual_of_signedTesting m d w (signedTesting_of_d1 h1 d)

/-- Lemma `cyclicapprox`, from (d1). -/
theorem cyclicApprox_of_d1 (h1 : D1Statement) (m d : ℕ) (w : ℝ) :
    CyclicApproxStatement m d w :=
  cyclicApprox_of_unboundedDual m d w (unboundedDual_of_d1 h1 m d w)

end MultilinearJumps

end
