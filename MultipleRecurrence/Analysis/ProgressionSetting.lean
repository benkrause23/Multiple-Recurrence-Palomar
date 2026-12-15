module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-! # The concrete setting of the pruning stage of Theorem 8.1

The ambient space `𝓗 = ⊕_{i,u} ℝ^d`, the coordinate blocks `E_{i,u}` and their projections, the
vertices (labels and marked sites) met by an edge `(e, x, n)`, the directions of an edge at a
vertex, and the reference masses (source lines 771–776). -/

@[expose] public section

namespace MultilinearJumps.Progression

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] {d : ℕ}

/-- The ambient space `𝓗 = ⊕_{i,u} ℝ^d` of Theorem 8.1. -/
abbrev Amb (Ω : Fin m → Type) (d : ℕ) : Type := (i : Fin m) → Ω i → Fin d → ℝ

/-- The projection of `𝓗` onto the coordinate block `E_{i,u}` (other coordinates set to zero). -/
def proj (i : Fin m) (u : Ω i) : Amb Ω d →ₗ[ℝ] Amb Ω d where
  toFun v j w := if h : j = i then (if h ▸ w = u then v j w else 0) else 0
  map_add' v v' := by
    funext j w l
    by_cases h : j = i
    · subst h; by_cases hw : w = u <;> simp [hw]
    · simp [h]
  map_smul' c v := by
    funext j w l
    by_cases h : j = i
    · subst h; by_cases hw : w = u <;> simp [hw]
    · simp [h]

/-- The coordinate block `E_{i,u}`: the range of `proj i u`. -/
def blockE (i : Fin m) (u : Ω i) : Submodule ℝ (Amb Ω d) := LinearMap.range (proj i u)

/-- Vertices of the pruning stage: labels `(i, u)` and marked sites `(i, y, u)`. -/
abbrev Vertex (Ω : Fin m → Type) (q : ℕ) : Type := (Σ i, Ω i) ⊕ (Σ i, ZMod q × Ω i)

variable {q : ℕ} {R : Type}

/-- The vertices met by the edge `(e, x, n)`: its labels `(i, T(e)_i)` and its marked sites
`(i, x + b_i n, T(e)_i)`. -/
def meets (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (en : R × ZMod q × ZMod q) : Finset (Vertex Ω q) :=
  (Finset.univ.image fun i : Fin m ↦ (Sum.inl ⟨i, T en.1 i⟩ : Vertex Ω q)) ∪
    (Finset.univ.image fun i : Fin m ↦
      (Sum.inr ⟨i, (en.2.1 + (b i : ZMod q) * en.2.2, T en.1 i)⟩ : Vertex Ω q))

/-- The direction of the edge `(e, x, n)` at a vertex with label `(i, u)`: the projection of `L_e`
onto `E_{i,u}`. -/
def dir (L : R → Submodule ℝ (Amb Ω d)) (en : R × ZMod q × ZMod q) :
    Vertex Ω q → Submodule ℝ (Amb Ω d)
  | Sum.inl ⟨i, u⟩ => (L en.1).map (proj i u)
  | Sum.inr ⟨i, (_, u)⟩ => (L en.1).map (proj i u)

/-- The coordinate block of a vertex. -/
def vblock : Vertex Ω q → Submodule ℝ (Amb Ω d)
  | Sum.inl ⟨i, u⟩ => blockE i u
  | Sum.inr ⟨i, (_, u)⟩ => blockE i u

/-- Reference masses: `ρ_i(u) = 𝔼_y h_{i,u}(y)` at labels and `q⁻¹ h_{i,u}(y)` at marked sites. -/
noncomputable def refMass [NeZero q] (h : (i : Fin m) → Ω i → ZMod q → ℝ) : Vertex Ω q → ℝ
  | Sum.inl ⟨i, u⟩ => (q : ℝ)⁻¹ * ∑ y, h i u y
  | Sum.inr ⟨i, (y, u)⟩ => (q : ℝ)⁻¹ * h i u y

end MultilinearJumps.Progression

end
