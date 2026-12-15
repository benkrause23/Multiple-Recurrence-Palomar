module

public import MultipleRecurrence.Analysis.ProgressionStage

/-! # Marked-site spans for the sampling stage of Theorem 8.1

`siteSpan Q i y u` is the span `V(i, y, u)` at a marked site of a collection `Q` of edges (source
lines 783, 796–806). -/

@[expose] public section

namespace MultilinearJumps.Progression

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] {d : ℕ}

open Classical in
/-- The span `V(i, y, u)` at the marked site `(i, y, u)` of a collection `Q` of edges: the sum of
the
directions of its edges meeting that site. -/
noncomputable def siteSpan {q : ℕ} {R : Type} (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q)) (i : Fin m) (y : ZMod q)
    (u : Ω i) : Submodule ℝ (Amb Ω d) :=
  ⨆ en ∈ Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en),
    dir L en (Sum.inr ⟨i, (y, u)⟩)

end MultilinearJumps.Progression

end
