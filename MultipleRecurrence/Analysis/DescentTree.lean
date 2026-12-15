module

public import MultipleRecurrence.Analysis.FormalDescent
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Descendants and coefficient values of the formal descent

Definitions for the proof of Theorem 8.1 ("Sharing shifts across the starts", source lines 808–828):
the descendants of a start along a path of slots, and the finite sets of possible coefficient
values. -/

@[expose] public section

namespace MultilinearJumps.Descent

open scoped Pointwise

variable {t m : ℕ}

/-- Descendants (source lines 808–816). `IsDesc b L J R c₀ i₀ p i c` says that the formal site `c`
in
slot `i` is reached from the start `y(c₀)` in slot `i₀` along the path `p` of child slots; its level
is
`p.length`. A non-terminal parent in slot `i` at level `ℓ < L` has, for each of the `J` batches `k`
of
level `ℓ`, each trial `1 ≤ v ≤ R` and each slot `a ≠ i`, the child in slot `a` built from the fresh
pair
of batch `k` at level `ℓ`. Terminal parents ("Stop if k < 2r₀") have no children. -/
inductive IsDesc (b : Fin m → ℤ) (L J R : ℕ) (c₀ : Fin t → Fin 2) (i₀ : Fin m) :
    List (Fin m) → Fin m → FormalVec t (L * J * 2) → Prop
  | start : IsDesc b L J R c₀ i₀ [] i₀ (start c₀)
  | step {p : List (Fin m)} {i : Fin m} {c : FormalVec t (L * J * 2)}
      (hc : IsDesc b L J R c₀ i₀ p i c) (hnt : ¬ IsTerminal (m := m) c) (hℓ : p.length < L)
      (a : Fin m) (hai : a ≠ i) (k : Fin J) (v : ℕ) (hv1 : 1 ≤ v) (hvR : v ≤ R) :
      IsDesc b L J R c₀ i₀ (p ++ [a]) a
        (child b c i a (auxIdx ⟨p.length, hℓ⟩ k 0) (auxIdx ⟨p.length, hℓ⟩ k 1) v)

/-- All coefficient factors (`factorSet b i a` over all slots). -/
def allFactors (b : Fin m → ℤ) : Finset ℚ :=
  Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun a ↦ factorSet b i a

/-- Initial coefficient values: `0`, `1` (starts), and the inserted auxiliary values `b_a - b_i`,
`(b_a - b_i) v`, `1 ≤ v ≤ R` (the value `v = 0` only enlarges the set). -/
def initVals (b : Fin m → ℤ) (R : ℕ) : Finset ℚ :=
  {0, 1} ∪ (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun a ↦
    (Finset.Icc 0 R).image fun v : ℕ ↦ ((b a - b i : ℤ) : ℚ) * (v : ℚ))

/-- Products of at most `ℓ` factors. -/
def factorProds (b : Fin m → ℤ) : ℕ → Finset ℚ
  | 0 => {1}
  | ℓ + 1 => factorProds b ℓ ∪ factorProds b ℓ * allFactors b

/-- The possible coefficient values at level `ℓ`. -/
def valSet (b : Fin m → ℤ) (R ℓ : ℕ) : Finset ℚ := initVals b R * factorProds b ℓ

/-- The primary vector of the child in slot `a` of a parent in slot `i` with primary vector `p`; it
does not depend on the auxiliary coefficients, the fresh pair or the trial number. -/
def childPrim (b : Fin m → ℤ) (p : Fin t → ℚ) (i a : Fin m) : Fin t → ℚ :=
  fun l ↦ p l * factor b i a (primOwner (A := 0) ⟨p, Fin.elim0⟩ i l)

/-- The primary vector reached from the start `y(c₀)` in slot `i₀` along the path `ps` of child
slots. -/
def primAlong (b : Fin m → ℤ) (c₀ : Fin t → Fin 2) (i₀ : Fin m) (ps : List (Fin m)) : Fin t → ℚ :=
  (ps.foldl (fun st a ↦ (childPrim b st.1 st.2 a, a)) ((start (A := 0) c₀).prim, i₀)).1

end MultilinearJumps.Descent

end
