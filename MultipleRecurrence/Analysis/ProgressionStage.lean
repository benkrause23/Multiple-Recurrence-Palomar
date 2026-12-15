module

public import MultipleRecurrence.Analysis.ProgressionSetting
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Edge masses and label spans for the pruning stage of Theorem 8.1

`edgeMass` is π̃(e, x, n) = π(e) 𝔞(x, n, T(e)) / ν(T(e)) (source line 773; the same expression as
`πt`
in `edge_mass_properties`), and `labelSpan Q i u` is the span `W(i, u)` at a label of a collection
`Q` of
edges (lines 783, 790). -/

@[expose] public section

namespace MultilinearJumps.Progression

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] {d : ℕ}

/-- The edge mass `π̃(e, x, n) = π(e) 𝔞(x, n, T(e)) / ν(T(e))` (source line 773). -/
noncomputable def edgeMass [∀ i, Fintype (Ω i)] {q : ℕ} [NeZero q] {R : Type} (b : Fin m → ℤ)
    (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ) (T : R → (i : Fin m) → Ω i)
    (en : R × ZMod q × ZMod q) : ℝ :=
  π en.1 * ((q : ℝ)⁻¹ ^ 2 * ∏ i, h i (T en.1 i) (en.2.1 + (b i : ZMod q) * en.2.2)) /
    ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (T en.1 i) (x + (b i : ZMod q) * n)

open Classical in
/-- The span at the label `(i, u)` of a collection `Q` of edges: the sum of the directions of its
edges meeting that label (`W(i, u)` in the source). -/
noncomputable def labelSpan {q : ℕ} {R : Type} (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q)) (i : Fin m) (u : Ω i) :
    Submodule ℝ (Amb Ω d) :=
  ⨆ en ∈ Q.filter (fun en ↦ (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en),
    dir L en (Sum.inl ⟨i, u⟩)

end MultilinearJumps.Progression

end
