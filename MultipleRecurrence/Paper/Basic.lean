module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Section 2 of the source: averages on the integers, entries, hosts and moves

Definitions for the finite assertion (Proposition 2.2, `move`) of
`sources/Multilinear_Jumps_Standalone.tex`, Section 2 (lines 117–146), with the conventions of
lines 114–116. Graph nodes `def:A_N`, `hosts`, `def:moves`.

* Intervals are finite sets of consecutive integers, represented as `Finset ℤ`
  (`Finset.Icc lo hi`); `|I|` is `I.card`.
* A dyadic root is an interval whose cardinality is a power of two; its dyadic intervals are
  obtained by repeated bisection, the root included (line 116).
* The slopes `b : Fin m → ℤ` are fixed throughout; `b_* = max_i |b_i|`.

The operations "delete" and "move" of line 143 are modelled by a `Fate` for each entry. A move
to an ancestor `J` replaces the length by `n(J, x_a)` and costs `w_a |A_{N_a} − A_{n(J,x_a)}|`
at the center. The source allows successive moves with added costs; by the triangle inequality
a sequence of moves costs at least the single move to its final host, which is what this model
records.
-/

@[expose] public section

namespace MultilinearJumps.Paper

variable {m : ℕ}

/-- `b_* = max_i |b_i|`. -/
def bStar (b : Fin m → ℤ) : ℕ := Finset.univ.sup fun i ↦ (b i).natAbs

/-- The multilinear average on the integers (source line 121):
`A_N(v, x) = E_{n ≤ N} ∏_{i=1}^m v_i(x + b_i n)`, with `E_{n ≤ N}` the average over
`n ∈ [N] = {1, …, N}`. Slot `i` samples the point `x + b_i n`. Only `N ≥ 1` is used. -/
noncomputable def intAverage (b : Fin m → ℤ) (v : Fin m → ℤ → ℝ) (N : ℕ) (x : ℤ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i, v i (x + b i * n)

/-- `P` is a dyadic root: an interval of cardinality `2^K` (line 116). -/
def IsDyadicRoot (P : Finset ℤ) : Prop :=
  ∃ (s : ℤ) (K : ℕ), P = Finset.Icc s (s + 2 ^ K - 1)

/-- `I` is a dyadic interval of the dyadic root `P` (line 116): `P = [s, s + 2^K − 1]` and
`I = [s + j 2^k, s + (j+1) 2^k − 1]` with `k ≤ K` and `j < 2^{K−k}`, i.e. `I` is obtained from
`P` by `K − k` bisections (the root itself when `k = K`). -/
def IsDyadicIn (P I : Finset ℤ) : Prop :=
  ∃ (s : ℤ) (K k j : ℕ), P = Finset.Icc s (s + 2 ^ K - 1) ∧ k ≤ K ∧ j < 2 ^ (K - k) ∧
    I = Finset.Icc (s + j * 2 ^ k) (s + (j + 1) * 2 ^ k - 1)

/-- Definition 2.1 (`hosts`): a positive integer `N` is admissible in `I` at `x` if
`x ∈ I`, `x + b_i N ∈ I` for every slot `i`, and `|I| ≤ C₀ N`. -/
def Admissible (b : Fin m → ℤ) (C₀ : ℝ) (I : Finset ℤ) (x : ℤ) (N : ℕ) : Prop :=
  0 < N ∧ x ∈ I ∧ (∀ i, x + b i * N ∈ I) ∧ (I.card : ℝ) ≤ C₀ * N

/-- An entry (Definition 2.1): a center `x_a`, a host `I_a`, a length `N_a` and a weight `w_a`.
Validity in a root is `Entry.IsValid`. -/
structure Entry where
  /-- The center `x_a`. -/
  center : ℤ
  /-- The host `I_a`. -/
  host : Finset ℤ
  /-- The length `N_a`. -/
  len : ℕ
  /-- The weight `w_a`. -/
  weight : ℝ

/-- An entry in the dyadic root `P` (Definition 2.1): center in `P`, host a dyadic interval of
`P`, length admissible in the host at the center, and positive weight. -/
def Entry.IsValid (b : Fin m → ℤ) (C₀ : ℝ) (P : Finset ℤ) (a : Entry) : Prop :=
  a.center ∈ P ∧ IsDyadicIn P a.host ∧ Admissible b C₀ a.host a.center a.len ∧ 0 < a.weight

/-- The site condition (2.1): `∑_{a : x_a = x} w_a ≤ 1` for every `x ∈ P`, for a finite list
of entries (repetitions allowed). -/
def SiteCondition (P : Finset ℤ) (L : List Entry) : Prop :=
  ∀ x ∈ P, ((L.filter fun a ↦ decide (a.center = x)).map Entry.weight).sum ≤ 1

/-- The occupied hosts of a list: the distinct hosts of its entries (line 136). -/
def occupiedHosts (L : List Entry) : Finset (Finset ℤ) :=
  (L.map Entry.host).toFinset

/-- At each center the hosts are nondecreasing by inclusion in the order of the entries
(hypothesis and conclusion of Proposition 2.2). -/
def HostsOrdered (L : List Entry) : Prop :=
  ∀ (j k : ℕ) (hj : j < k) (hk : k < L.length),
    L[j].center = L[k].center → L[j].host ⊆ L[k].host

/-- `n(J, x) = max {n ∈ ℕ : x + b_i n ∈ J for all i}` (line 140). The maximum is taken over
`n ≤ |J|`; when all slopes are nonzero and `J` is an interval, every such `n` satisfies
`n < |J|`, so this is the true maximum. The source uses it only when `x` admits a positive
length with all sampled points in `J`. -/
def maxLen (b : Fin m → ℤ) (J : Finset ℤ) (x : ℤ) : ℕ :=
  Nat.findGreatest (fun n ↦ ∀ i, x + b i * n ∈ J) J.card

/-- What happens to one entry under the operations of Section 2 (line 143): it is deleted, kept
unchanged, or moved to an ancestor `J` of its host (equality allowed), taking the length
`n(J, x_a)`. -/
inductive Fate where
  | deleted
  | kept
  | moved (J : Finset ℤ)

/-- A fate is allowed for an entry of the root `P`: a move must go to a dyadic interval `J` of
`P` containing the host, at which `n(J, x_a)` is admissible (line 143). -/
def Fate.IsAllowed (b : Fin m → ℤ) (C₀ : ℝ) (P : Finset ℤ) (a : Entry) : Fate → Prop
  | .deleted => True
  | .kept => True
  | .moved J => IsDyadicIn P J ∧ a.host ⊆ J ∧ Admissible b C₀ J a.center (maxLen b J a.center)

/-- The entry after its fate: none if deleted; the center and weight stay fixed (line 146). -/
def Fate.result (b : Fin m → ℤ) (a : Entry) : Fate → Option Entry
  | .deleted => none
  | .kept => some a
  | .moved J => some { a with host := J, len := maxLen b J a.center }

/-- The cost of a fate (line 143): deleting costs `w_a`; moving to `J` costs
`w_a |A_{N_a}(v, x_a) − A_{n(J, x_a)}(v, x_a)|`; keeping costs nothing. -/
noncomputable def Fate.cost (b : Fin m → ℤ) (v : Fin m → ℤ → ℝ) (a : Entry) : Fate → ℝ
  | .deleted => a.weight
  | .kept => 0
  | .moved J =>
      a.weight * |intAverage b v a.len a.center - intAverage b v (maxLen b J a.center) a.center|

/-- The surviving entries, in their original order, after applying `fates` entrywise. -/
def applyFates (b : Fin m → ℤ) (L : List Entry) (fates : List Fate) : List Entry :=
  (L.zip fates).filterMap fun p ↦ p.2.result b p.1

/-- The total cost of applying `fates` entrywise. -/
noncomputable def totalCost (b : Fin m → ℤ) (v : Fin m → ℤ → ℝ) (L : List Entry)
    (fates : List Fate) : ℝ :=
  ((L.zip fates).map fun p ↦ p.2.cost b v p.1).sum

end MultilinearJumps.Paper

end
