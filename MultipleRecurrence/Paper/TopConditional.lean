module

public import MultipleRecurrence.Paper.AvoidAssembly
public import MultipleRecurrence.Paper.TransferCostAssembly
public import MultipleRecurrence.Paper.TransferCut
public import MultipleRecurrence.Paper.TwoMarks
public import MultipleRecurrence.Paper.OneIncAssembly
public import MultipleRecurrence.Paper.D1Closed

/-! # The top layer of Theorem 1.1, relative to Property N4

Proposition `transfer` and Lemma 4.1 (`OneIncreaseStatement`) from the separation
statement of Property N4 (`SeparationStatement (m - 1) m (slopeLists b)`), using the proved
`exists_cutoff`, `twoMarks_of_separation`, `avoid_of_oneSlot_and_stepU`,
`transfer_of_twoMarks_avoid`, `adj` and `oneIncrease_of_adj_transfer`. -/

@[expose] public section

namespace MultilinearJumps

universe u

/-- Proposition `transfer`, from Property N4. -/
theorem transfer_of_separation {m : ℕ} (b : Fin m → ℤ)
    (hsep : SeparationStatement (m - 1) m (slopeLists b)) (C₀ : ℝ) : TransferStatement b C₀ := by
  obtain ⟨κ, hκ⟩ := exists_cutoff b
  exact transfer_of_twoMarks_avoid b C₀ κ hκ (twoMarks_of_separation b κ hsep)
    (fun C C₁ => avoid_of_oneSlot_and_stepU b C₀ κ C C₁)

/-- Lemma 4.1, from Property N4. -/
theorem oneIncrease_of_separation {m : ℕ} (b : Fin m → ℤ)
    (hsep : SeparationStatement (m - 1) m (slopeLists b)) : OneIncreaseStatement b :=
  oneIncrease_of_adj_transfer b (fun C₀ w => adj b C₀ w) (transfer_of_separation b hsep)

end MultilinearJumps

end
