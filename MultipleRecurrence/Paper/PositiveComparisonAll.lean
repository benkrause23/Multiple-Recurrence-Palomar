module

public import MultipleRecurrence.Paper.PositiveComparison
public import MultipleRecurrence.Paper.BasecaseOfD1

/-!
# Proposition `ad:comparison` in every degree, from (d1)

Graph node `ad:comparison` (paper lines 496–508, proof lines 512–576): the base case is
`basecase_of_d1` and the induction step is `positiveComparison_succ`. The result is relative to
(d1) (`eq:d1`), the stopping estimate of Appendix A.
-/

@[expose] public section

namespace MultilinearJumps

/-- Proposition `ad:comparison` holds in every degree once (d1) holds. -/
theorem positiveComparison_of_d1 (h1 : D1Statement) : ∀ d, PositiveComparisonStatement d := by
  intro d
  induction d with
  | zero => intro hd; exact absurd hd (by norm_num)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact basecase_of_d1 h1
    · exact positiveComparison_succ k hk ih

end MultilinearJumps

end
