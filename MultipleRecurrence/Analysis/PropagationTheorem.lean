module

public import MultipleRecurrence.Analysis.PropagationLaw
public import MultipleRecurrence.Analysis.Parameters
public import MultipleRecurrence.Analysis.DescentOutcome

/-! # Theorem 8.1 (propagation on a progression law)

Source: `sources/Multilinear_Jumps_Standalone.tex`, Theorem 8.1 (`prop:main`), lines 700–751,
and its proof, lines 752–830.

The proof is the assembly `propagation_of_outcomes` (pruning, the common small space for each
interval, the final count) applied to the parameter choices `Progression.exists_parameters` and
the shared-shift descent `Progression.exists_descent_outcome`. -/

@[expose] public section

namespace MultilinearJumps

theorem propagation_on_progression_law (m : ℕ) (hm : 2 ≤ m) (b : Fin m → ℤ)
    (hb : Function.Injective b) (Csep : ℝ) (hCsep : 1 ≤ Csep) :
    ∃ C : ℝ, ∀ (p : ℝ) (d : ℕ) (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
      (q : ℕ) [Fact q.Prime]
      (h : (i : Fin m) → Ω i → ZMod q → ℝ)
      (R : Type) [Fintype R] (π : R → ℝ) (T : R → (i : Fin m) → Ω i) (K : R → ℕ)
      (L : R → Submodule ℝ ((i : Fin m) → Ω i → Fin d → ℝ))
      (B D hη δ : ℝ) (μ : (i : Fin m) → Ω i → ℝ) (η : ℕ → ℝ),
      2 ≤ p → 1 ≤ d → (∀ i, (Fintype.card (Ω i) : ℝ) ≤ Real.exp p) →
      (∀ i u y, 0 ≤ h i u y) → (∀ i y, ∑ u, h i u y = 1) →
      (∀ e, 0 ≤ π e) → ∑ e, π e ≤ 1 →
      (∀ e, ∀ v ∈ L e, ∀ i u, u ≠ T e i → v i u = 0) →
      1 ≤ B → 1 ≤ D →
      (∀ i u, 0 ≤ μ i u) → (∀ i, ∑ u, μ i u = 1) →
      (∀ k, 0 ≤ η k) → (∀ s : Finset ℕ, ∑ k ∈ s, η k ≤ 1) → (∀ k, η k ≤ hη) →
      -- (prop:bounds), first inequality: π(T) ≤ D ν(T)
      (∀ τ : (i : Fin m) → Ω i,
        ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
          D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n)) →
      -- (prop:bounds), second inequality: π(K = k, u_i = u) ≤ B η(k) μ_i(u)
      (∀ (k : ℕ) (i : Fin m) (u : Ω i),
        ∑ e ∈ Finset.univ.filter (fun e ↦ K e = k ∧ T e i = u), π e ≤ B * η k * μ i u) →
      -- (prop:sep), with g(M) = (2 + p + d + M)^Csep
      (∀ (e : R) (M : ℕ) (es : Fin M → R),
        (2 + p + d + M) ^ Csep ≤ K e →
        (∀ j, (K e : ℝ) + (2 + p + d + M) ^ Csep ≤ K (es j)) →
        ¬ (L e ≤ ⨆ j, L (es j))) →
      0 < δ → δ < 1 →
      hη ≤ (2 + p + d + B + D + δ⁻¹) ^ (-C) →
      (2 + p + d + B + D + δ⁻¹) ^ C ≤ q →
      ∑ e, π e < δ :=
  propagation_of_outcomes m hm b hb Csep hCsep (Progression.exists_parameters b hm Csep hCsep)
    (Progression.exists_descent_outcome b hb hm)

end MultilinearJumps

end
