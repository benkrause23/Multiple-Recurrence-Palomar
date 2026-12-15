module

public import MultipleRecurrence.Tests.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Labels, tuples, product means, scales and records (Property N4)

Paper `sources/Multilinear_Jumps_Standalone.tex`, lines 256–273 (graph node `NS/def:label-products`
and the indexing of Property N4, `n:sep`). The statement of Property N4 itself is the `Prop`
`SeparationStatement s m S` below.
-/

@[expose] public section

namespace MultilinearJumps

/-- A tuple of labels (paper lines 257–258): it selects at most one label in each slot; slot `i`
belongs to `V` iff `τ i = some u`, and then `u ∈ Ω_i` is the label `(i, u)` of that slot. -/
abbrev LabelTuple {m : ℕ} (Ω : Fin m → Type) : Type := (i : Fin m) → Option (Ω i)

/-- The `k`-th scale `𝒪_k = [2^k, 2^{k+1}] ∩ [H]` (paper lines 260–261). -/
def scaleSet (H k : ℕ) : Finset ℕ := (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter (· ≤ H)

/-- `P^c_{τ,N}(ψ; y) = 𝔼_{n ≤ N} ∏_{i ∈ V} ψ_{i,u_i}(y + c_i n)` (paper line 259). -/
noncomputable def labelProduct {m : ℕ} {Ω : Fin m → Type} (ψ : (i : Fin m) → Ω i → ℤ → ℝ)
    (c : Fin m → ℤ) (τ : LabelTuple Ω) (N : ℕ) (y : ℤ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i, (τ i).elim 1 (fun u => ψ i u (y + c i * n))

/-- A record `e = (τ, k)` (paper lines 264–267): `V` is nonempty and some `c ∈ 𝒮` and
`U, W ∈ 𝒪_k` satisfy `𝔼_{y ∈ P⁺} |P^c_{τ,U} − P^c_{τ,W}|² ≥ e^{-p}`, where
`P⁺ = [a, a + N)`. -/
def IsRecord {m : ℕ} {Ω : Fin m → Type} (S : Finset (Fin m → ℤ)) (ψ : (i : Fin m) → Ω i → ℤ → ℝ)
    (p : ℝ) (H : ℕ) (a : ℤ) (N : ℕ) (τ : LabelTuple Ω) (k : ℕ) : Prop :=
  (∃ i, (τ i).isSome) ∧ ∃ c ∈ S, ∃ U ∈ scaleSet H k, ∃ W ∈ scaleSet H k,
    Real.exp (-p) ≤ (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico a (a + N),
      (labelProduct ψ c τ U y - labelProduct ψ c τ W y) ^ 2

/-- The coordinates `⊕_{i ∈ V} E_{i,u_i}` of a tuple inside `⊕_{labels} ℝ^d`
(paper lines 270–273): vectors vanishing at every label not selected by `τ`. -/
def tupleCoordinates {m : ℕ} {Ω : Fin m → Type} (d : ℕ) (τ : LabelTuple Ω) :
    Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ) where
  carrier := {x | ∀ ℓ : Σ i, Ω i, τ ℓ.1 ≠ some ℓ.2 → x ℓ = 0}
  add_mem' := by intro x y hx hy ℓ h; simp [hx ℓ h, hy ℓ h]
  zero_mem' := by intro ℓ _; rfl
  smul_mem' := by intro r x hx ℓ h; simp [hx ℓ h]

/-- Property N4 (`n:sep`, paper lines 262–285; [NS] Theorem B), for fixed `s`, `m ≥ 2` and `𝒮`. -/
def SeparationStatement (s m : ℕ) (S : Finset (Fin m → ℤ)) : Prop :=
    ∃ C : ℕ, ∀ (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] (p : ℝ), 2 ≤ p →
    ∀ ψ : (i : Fin m) → Ω i → ℤ → ℝ, (∀ i u, ψ i u ∈ Nils s p) →
    ∀ H : ℕ, 0 < H → ∀ (a : ℤ) (N : ℕ), H ≤ N →
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (2 + p) ^ C ∧
    ∃ L : LabelTuple Ω → ℕ → Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ),
      (∀ τ k, L τ k ≤ tupleCoordinates d τ) ∧
      ∀ (M : ℕ) (τ : LabelTuple Ω) (k : ℕ) (τs : Fin M → LabelTuple Ω) (ks : Fin M → ℕ),
        IsRecord S ψ p H a N τ k → (∀ j, IsRecord S ψ p H a N (τs j) (ks j)) →
        (2 + p + M) ^ C ≤ (k : ℝ) → (∀ j, (k : ℝ) + (2 + p + M) ^ C ≤ ks j) →
        ¬ L τ k ≤ ⨆ j, L (τs j) (ks j)

end MultilinearJumps

end
