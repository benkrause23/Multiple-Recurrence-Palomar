module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-! # The formal descent of the proof of Theorem 8.1

Definitions for "Sharing shifts across the starts" (source lines 808–828): formal sites (rational
coefficient vectors of the
primary and auxiliary shifts), the counts `k` and `w`, the splitting groups `D_a`, the children
`y(c) + (b_a - b_i) n_v`, terminal
sites, and the evaluated site modulo `q`.

Later lemmas need `m ≥ 2`, `b` injective, `a ≠ i`, fresh distinct `z₁ z₂` (zero parent
coefficients), and for `site`, denominators
invertible modulo `q`. -/

@[expose] public section

namespace MultilinearJumps.Descent

/-- A formal site of the descent (source lines 808–816): rational coefficients of the `t` primary
shifts `Z_ℓ` and of the `A` auxiliary shifts (the fresh pairs `Z'`, `Z''` of all levels and
batches); the coefficient of `Y` is one. -/
structure FormalVec (t A : ℕ) where
  /-- Coefficients of the primary shifts. -/
  prim : Fin t → ℚ
  /-- Coefficients of the auxiliary shifts. -/
  aux : Fin A → ℚ

variable {t A : ℕ}

/-- The starting formal site `y(c) = Y + ∑_ℓ c_ℓ Z_ℓ`, `c ∈ {0,1}^t`. -/
def start (c : Fin t → Fin 2) : FormalVec t A where
  prim l := ((c l : ℕ) : ℚ)
  aux _ := 0

/-- The auxiliary index of the shift `Z'` (`e = 0`) or `Z''` (`e = 1`) of batch `k` at level `ℓ`. -/
def auxIdx {L J : ℕ} (ℓ : Fin L) (k : Fin J) (e : Fin 2) : Fin (L * J * 2) :=
  finProdFinEquiv (finProdFinEquiv (ℓ, k), e)

/-- The nonzero primary coordinates, in increasing order. -/
def primSupp (c : FormalVec t A) : List (Fin t) :=
  (Finset.univ.filter fun l ↦ c.prim l ≠ 0).sort (· ≤ ·)

/-- The nonzero auxiliary coordinates, in increasing order. -/
def auxSupp (c : FormalVec t A) : List (Fin A) :=
  (Finset.univ.filter fun l ↦ c.aux l ≠ 0).sort (· ≤ ·)

/-- `k`: the number of nonzero primary coefficients. -/
def kCount (c : FormalVec t A) : ℕ := (primSupp c).length

/-- `w`: the number of nonzero auxiliary coefficients. -/
def wCount (c : FormalVec t A) : ℕ := (auxSupp c).length

variable {m : ℕ}

/-- The slots other than `i`, in increasing order; the `j`-th of them receives the `j`-th group. -/
def others (i : Fin m) : List (Fin m) := (Finset.univ.erase i).sort (· ≤ ·)

/-- The `j`-th block of `g` consecutive entries of a list (remainders ignored). -/
def block {α : Type*} (g j : ℕ) (l : List α) : List α := (l.drop (j * g)).take g

/-- The primary part of `D_a` at a parent `c` in slot `i`: the `j`-th group of `⌊k/r₀⌋` nonzero
primary
indices, where `a` is the `j`-th slot other than `i` and `r₀ = m - 1` (empty for `a = i`). -/
def groupPrim (c : FormalVec t A) (i a : Fin m) : List (Fin t) :=
  if a = i then [] else block (kCount c / (m - 1)) ((others i).idxOf a) (primSupp c)

/-- The auxiliary part of `D_a`: the `j`-th group of `⌊w/r₀⌋` nonzero auxiliary indices (empty for
`a = i`). -/
def groupAux (c : FormalVec t A) (i a : Fin m) : List (Fin A) :=
  if a = i then [] else block (wCount c / (m - 1)) ((others i).idxOf a) (auxSupp c)

/-- The slot `a' ≠ i` whose primary group contains `l`, if any. -/
def primOwner (c : FormalVec t A) (i : Fin m) (l : Fin t) : Option (Fin m) :=
  (others i).find? fun a' ↦ decide (l ∈ groupPrim c i a')

/-- The slot `a' ≠ i` whose auxiliary group contains `l`, if any. -/
def auxOwner (c : FormalVec t A) (i : Fin m) (l : Fin A) : Option (Fin m) :=
  (others i).find? fun a' ↦ decide (l ∈ groupAux c i a')

/-- The factor `1 - (b_a - b_i)/(b_{a'} - b_i)` applied to a coefficient of `D_{a'}` in the child in
slot
`a`; it is `1` for a coefficient in no group. -/
def factor (b : Fin m → ℤ) (i a : Fin m) : Option (Fin m) → ℚ
  | none => 1
  | some a' => 1 - ((b a - b i : ℤ) : ℚ) / ((b a' - b i : ℤ) : ℚ)

/-- The child in slot `a ≠ i` of the parent `c` in slot `i` for the fresh pair with auxiliary
indices
`z₁` (`Z'`), `z₂` (`Z''`) and trial number `v`: the formal site `y(c) + (b_a - b_i) n_v`, where
`n_v = -∑_{a' ≠ i} ∑_{ℓ ∈ D_{a'}} c_ℓ Z_ℓ / (b_{a'} - b_i) + Z' + v Z''`. -/
def child (b : Fin m → ℤ) (c : FormalVec t A) (i a : Fin m) (z₁ z₂ : Fin A) (v : ℕ) :
    FormalVec t A where
  prim l := c.prim l * factor b i a (primOwner c i l)
  aux l := c.aux l * factor b i a (auxOwner c i l) +
    (if l = z₁ then ((b a - b i : ℤ) : ℚ) else 0) +
    (if l = z₂ then ((b a - b i : ℤ) : ℚ) * v else 0)

/-- The factors that can multiply a coefficient in the child in slot `a` of a parent in slot `i`
(the values of `factor b i a`). -/
def factorSet (b : Fin m → ℤ) (i a : Fin m) : Finset ℚ :=
  insert 1 ((Finset.univ.erase i).image fun a' ↦
    1 - ((b a - b i : ℤ) : ℚ) / ((b a' - b i : ℤ) : ℚ))

/-- A formal site is terminal when it has fewer than `2 r₀` nonzero primary coefficients. -/
def IsTerminal (c : FormalVec t A) : Prop := kCount c < 2 * (m - 1)

/-- The evaluated site `Y + ∑ c_ℓ Z_ℓ + ∑ (auxiliary terms)` modulo the prime `q`. -/
def site (q : ℕ) [Fact q.Prime] (c : FormalVec t A) (Y : ZMod q) (Z : Fin t → ZMod q)
    (Zaux : Fin A → ZMod q) : ZMod q :=
  Y + ∑ l, (c.prim l : ZMod q) * Z l + ∑ l, (c.aux l : ZMod q) * Zaux l

end MultilinearJumps.Descent

end
