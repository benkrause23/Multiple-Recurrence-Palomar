module

public import MultipleRecurrence.Analysis.BoundaryErrors
public import MultipleRecurrence.Analysis.ConvolutionDichotomy

/-! # The dichotomy for the localized convolution on a regular Bohr set

Appendix A, Lemma `basecase`, "Two alternatives for the localized convolution": with
`F₁ *_L F₂ = |L|⁻¹ F₁ * F₂`, `R_F(t) = |L|⁻¹ ∑ₓ F(x + t) F(x)` and `ν = m_S * m_S`, either
`‖F₁ *_L F₂ - 1‖_{L^{2j}(ν)} ≤ δ`, or `‖R_F‖_{L^q(ν)} ≥ 1 + 2c₂` (`c₂ = δ²/1000`) for one of
`F = F₁, F₂` and some even `2j ≤ q ≤ q_* = 2⌈32/δ²⌉ j`. Both norms are stated through their
`q`-th powers. The boundary errors come from regularity (`regular_boundary_errors`, with
`ε = 12Mζ`) and the dichotomy from them (`dichotomy_of_boundary_errors`). -/

@[expose] public section

namespace MultilinearJumps

theorem localized_convolution_dichotomy (C : ℝ) (hC : 0 < C) (N : ℕ) [NeZero N]
    (Ω : Finset (ZMod N)) (hΩ : Ω.Nonempty) (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hreg : IsRegularBohr C N Ω ω) (S : Finset (ZMod N)) (hS : S.Nonempty)
    (hSsymm : ∀ s ∈ S, -s ∈ S) {ζ M δ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hM : 1 ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hζM : 12000 * M * ζ ≤ δ ^ 2)
    (hSS : ∀ s ∈ S, ∀ s' ∈ S, s + s' ∈ bohrSet N Ω (1 / (C * Ω.card) * ζ * ω))
    {j : ℕ} (hj : 1 ≤ j) (F₁ F₂ : ZMod N → ℝ)
    (hF₁0 : ∀ x, 0 ≤ F₁ x) (hF₁M : ∀ x, F₁ x ≤ M) (hF₁supp : ∀ x ∉ bohrSet N Ω ω, F₁ x = 0)
    (hF₁mean : ∑ x, F₁ x = (bohrSet N Ω ω).card)
    (hF₂0 : ∀ x, 0 ≤ F₂ x) (hF₂M : ∀ x, F₂ x ≤ M) (hF₂supp : ∀ x ∉ bohrSet N Ω ω, F₂ x = 0)
    (hF₂mean : ∑ x, F₂ x = (bohrSet N Ω ω).card) :
    ((S.card : ℝ)⁻¹) ^ 2 * ∑ s ∈ S, ∑ s' ∈ S,
        |((bohrSet N Ω ω).card : ℝ)⁻¹ * ∑ x, F₁ x * F₂ (s + s' - x) - 1| ^ (2 * j) ≤
          δ ^ (2 * j) ∨
      ∃ F : ZMod N → ℝ, (F = F₁ ∨ F = F₂) ∧ ∃ q : ℕ, Even q ∧ 2 * j ≤ q ∧
        q ≤ 2 * ⌈32 / δ ^ 2⌉₊ * j ∧
        (1 + 2 * (δ ^ 2 / 1000)) ^ q ≤
          ((S.card : ℝ)⁻¹) ^ 2 * ∑ s ∈ S, ∑ s' ∈ S,
            |((bohrSet N Ω ω).card : ℝ)⁻¹ * ∑ x, F (x + (s + s')) * F x| ^ q := by
  have hL : (bohrSet N Ω ω).Nonempty :=
    Finset.card_pos.1 (by exact_mod_cast BohrRegular.cardR_pos Ω hω0.le)
  have hMζ : 0 ≤ M * ζ := by positivity
  refine dichotomy_of_boundary_errors (bohrSet N Ω ω) S hL hS hSsymm F₁ F₂ hδ0 hδ1
    (ε := 12 * M * ζ) (by nlinarith) hj ?_ ?_
  · intro s hs s' hs'
    have h := (regular_boundary_errors C hC N Ω hΩ ω hω0 hω1 hreg hζ0 hζ1 hM F₂ hF₂0 hF₂M
      hF₂supp hF₂mean (s + s') (hSS s hs s' hs')).1
    linarith
  · intro s hs s' hs'
    exact (regular_boundary_errors C hC N Ω hΩ ω hω0 hω1 hreg hζ0 hζ1 hM F₁ hF₁0 hF₁M
      hF₁supp hF₁mean (s + s') (hSS s hs s' hs')).2

end MultilinearJumps

end
