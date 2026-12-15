module

public import MultipleRecurrence.Paper.AdjMain
public import MultipleRecurrence.Paper.DualChain

/-!
# Proposition `adj` from (d1)

Proposition `adj` (paper lines 291–311) from Lemma `cyclicapprox` (`adj_of_cyclicApprox`)
and the Section 7 chain (`cyclicApprox_of_d1`). Relative to (d1) (`eq:d1`) only.
-/

@[expose] public section

namespace MultilinearJumps

/-- Proposition `adj`, from (d1). -/
theorem adj_of_d1 (h1 : D1Statement) {m : ℕ} (b : Fin m → ℤ) (C₀ w : ℝ) :
    AdjStatement b C₀ w :=
  adj_of_cyclicApprox b C₀ w (fun d _ => cyclicApprox_of_d1 h1 m d w)

end MultilinearJumps

end
