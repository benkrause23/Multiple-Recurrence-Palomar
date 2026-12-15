module

public import MultipleRecurrence.Paper.Basic
public import Mathlib.Data.Nat.Log

/-!
# Entries built from jump pairs (proof of Theorem 1.1 from Proposition 2.2)

Definitions for the transference argument of source lines 158–163: the root is `P = [1, H]`
with `H = 2^K`, `C₀ = 32 b_*`, and an endpoint `N` at a site `x` is assigned "the dyadic interval
through `x` of least size at least `16 b_* N`". A pair is retained at `x` if both endpoints are
admissible in their assigned intervals.
-/

@[expose] public section

namespace MultilinearJumps.Paper

variable {m : ℕ}

/-- The dyadic interval of `[1, 2^K]` through `x` of least size at least `16 b_* N`
(source line 161): its size is `s = 2^{⌈log₂(16 b_* N)⌉}` and it is the block
`[1 + s⌊(x−1)/s⌋, s⌊(x−1)/s⌋ + s]` of the tiling of `ℤ` by intervals of size `s` starting at `1`.
For `1 ≤ x ≤ 2^K` and `16 b_* N ≤ 2^K` this is a dyadic interval of `[1, 2^K]` containing `x`. -/
def assignedInterval (bs N : ℕ) (x : ℤ) : Finset ℤ :=
  let s : ℤ := 2 ^ Nat.clog 2 (16 * bs * N)
  Finset.Icc (1 + s * ((x - 1) / s)) (s * ((x - 1) / s) + s)

/-- A pair of lengths `(u, v)` is retained at the site `x` if both endpoints are admissible, with
`C₀ = 32 b_*`, in their assigned intervals (source line 161). -/
def Retained (b : Fin m → ℤ) (x : ℤ) (p : ℕ × ℕ) : Prop :=
  Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) p.1 x) x p.1 ∧
    Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) p.2 x) x p.2

end MultilinearJumps.Paper

end
