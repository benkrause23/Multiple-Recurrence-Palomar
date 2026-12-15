module

public import MultipleRecurrence.Paper.SignedTesting
public import MultipleRecurrence.Paper.SignedAdjoint
public import MultipleRecurrence.Basic.Norms
public import MultipleRecurrence.Analysis.CyclicDual
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Statements of Proposition `ad:comparison`, (d1), Lemmas `unboundeddual` and `cyclicapprox`, and
Proposition `adj`

Paper `sources/Multilinear_Jumps_Standalone.tex`: `ad:comparison` lines 496–508 (base case
`basecase` lines 1107–1109 is `PositiveComparisonStatement 1`; (d1) lines 1156–1161),
`unboundeddual` lines 639–645 with the setting of lines 579–585, `cyclicapprox` lines 661–663,
`adj` lines 291–311.
Each is a
`Prop`, so that its proof can be assembled from separately proved, possibly relative, pieces.
-/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

/-- Proposition `ad:comparison`. -/
def PositiveComparisonStatement (d : ℕ) : Prop :=
  1 ≤ d → ∃ Cd : ℕ, ∀ p β ε : ℝ, 2 ≤ p → 0 < β → β ≤ 1 → 0 < ε → ε < 1 →
  ∀ (N : ℕ) [NeZero N], N.Prime → Odd N →
    Real.exp ((2 + p + ε⁻¹ + β⁻¹) ^ Cd) ≤ N →
  ∀ f g J : ZMod N → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ Real.exp p) →
    (∀ y, 0 ≤ J y ∧ J y ≤ Real.exp p) → (∀ y, 0 ≤ g y) →
    avgNorm Finset.univ (1 + β) g ≤ Real.exp p →
    (∀ ψ ∈ Nils d ((2 + p + ε⁻¹ + β⁻¹) ^ Cd),
      𝔼 y, (f y - g y) * ψ (y.val : ℤ) ≤ Real.exp (-((2 + p + ε⁻¹ + β⁻¹) ^ Cd))) →
  ∃ Bad : Finset (ZMod N), (Bad.card : ℝ) ≤ Real.exp (-p) * N ∧
    ∀ h ∉ Bad, ∀ ψ' ∈ Nils (d - 1) p,
      𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * ψ' (y.val : ℤ) ≤ Real.exp (-p)

/-- (d1) -/
def D1Statement : Prop :=
  ∃ Cd : ℕ, ∀ p β ε : ℝ, 2 ≤ p → 0 < β → β ≤ 1 → 0 < ε → ε < 1 →
  ∀ (N : ℕ) [NeZero N], N.Prime → Odd N →
    Real.exp ((2 + p + ε⁻¹ + β⁻¹) ^ Cd) ≤ N →
  ∀ f g : ZMod N → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ Real.exp p) → (∀ y, 0 ≤ g y) →
    avgNorm Finset.univ (1 + β) g ≤ Real.exp p →
    (∀ ψ ∈ Nils 1 ((2 + p + ε⁻¹ + β⁻¹) ^ Cd),
      𝔼 y, (f y - g y) * ψ (y.val : ℤ) ≤ Real.exp (-((2 + p + ε⁻¹ + β⁻¹) ^ Cd))) →
  ∀ H₁ H₂ : ZMod N → ℝ, (∀ x, 0 ≤ H₁ x ∧ H₁ x ≤ 1) → (∀ x, 0 ≤ H₂ x ∧ H₂ x ≤ 1) →
    𝔼 x, 𝔼 y, H₁ x * H₂ y * (f (x + y) - (1 + ε) * g (x + y)) ≤ Real.exp (-(4 * p))

end MultilinearJumps

namespace MultilinearJumps

/-- Lemma `unboundeddual` -/
def UnboundedDualStatement (m d : ℕ) (w : ℝ) : Prop :=
  1 < w → w < 2 → 2 * ((2 : ℝ) ^ (m - 1) + 2) < Real.conjExponent w → d ≤ m - 1 →
  ∃ C : ℕ, ∀ p r δ : ℝ, 2 ≤ p → 2 ≤ r → 0 < δ → δ < 1 →
  ∃ a Q : ℝ, 0 < a ∧ a⁻¹ ≤ (2 + δ⁻¹) ^ C ∧ Q ≤ (2 + p + r + δ⁻¹) ^ C ∧
  ∀ (n : ℕ) [NeZero n], n.Prime → Odd n → Real.exp Q ≤ n →
  ∀ c : Fin d → ℤ, (∀ j, ((c j : ℤ) : ZMod n) ≠ 0) →
    (∀ i j, i ≠ j → ((c i : ℤ) : ZMod n) ≠ ((c j : ℤ) : ZMod n)) →
  ∀ μ χ : ZMod n → ℝ, (∀ x, 0 ≤ μ x ∧ μ x ≤ Real.exp p) → (n : ℝ)⁻¹ * ∑ x, μ x = 1 →
    (∀ x, |χ x| ≤ 1) →
  ∀ u : Fin d → ZMod n → ℝ, (∀ j x, |u j x| ≤ 1) →
  ∀ W F : ZMod n → ℝ, (∀ y, 0 ≤ W y) →
    avgNorm Finset.univ (Real.conjExponent r) W ≤ 1 →
    avgNorm Finset.univ (Real.conjExponent w) F ≤ 1 →
  (∀ ψ ∈ Nils d Q,
      |𝔼 y, F y * ψ (y.val : ℤ)| ≤ a * (𝔼 y, W y * ψ (y.val : ℤ)) + Real.exp (-Q)) →
  |𝔼 y, F y * cycD c μ χ u y| ≤ δ

/-- Lemma `cyclicapprox`. -/
def CyclicApproxStatement (m d : ℕ) (w : ℝ) : Prop :=
  1 < w → w < 2 → 2 * ((2 : ℝ) ^ (m - 1) + 2) < Real.conjExponent w → d ≤ m - 1 →
  ∃ C : ℕ, ∀ p r ρ : ℝ, 2 ≤ p → 2 ≤ r → 0 < ρ → ρ < 1 →
  ∀ (n : ℕ) [NeZero n], n.Prime → Odd n → Real.exp ((2 + p + r + ρ⁻¹) ^ C) ≤ n →
  ∀ c : Fin d → ℤ, (∀ j, ((c j : ℤ) : ZMod n) ≠ 0) →
    (∀ i j, i ≠ j → ((c i : ℤ) : ZMod n) ≠ ((c j : ℤ) : ZMod n)) →
  ∀ μ χ : ZMod n → ℝ, (∀ x, 0 ≤ μ x ∧ μ x ≤ Real.exp p) → (n : ℝ)⁻¹ * ∑ x, μ x = 1 →
    (∀ x, |χ x| ≤ 1) →
  ∀ u : Fin d → ZMod n → ℝ, (∀ j x, |u j x| ≤ 1) →
  ∃ (K : ℕ) (cf : Fin K → ℝ) (ψ : Fin K → ℤ → ℝ),
    (K : ℝ) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
    (∀ ν, ψ ν ∈ Nils d ((2 + p + r + ρ⁻¹) ^ C)) ∧
    ∑ ν, |cf ν| ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
    avgNorm Finset.univ w
      (fun y : ZMod n => cycD c μ χ u y - ∑ ν, cf ν * ψ ν (y.val : ℤ)) ≤ ρ ∧
    avgNorm Finset.univ r (fun y : ZMod n => ∑ ν, |cf ν| * ψ ν (y.val : ℤ)) ≤
      (2 + ρ⁻¹) ^ C

variable {m : ℕ}

/-- Proposition `adj`. -/
def AdjStatement (b : Fin m → ℤ) (C₀ w : ℝ) : Prop :=
  2 ≤ m → Function.Injective b → (∀ i, b i ≠ 0) → 8 * (Paper.bStar b : ℝ) ≤ C₀ →
  1 < w → w < 2 → 2 * ((2 : ℝ) ^ (m - 1) + 2) < Real.conjExponent w →
  ∃ C : ℕ, ∀ (lo hi : ℤ) (E : Finset ℤ) (N : ℤ → ℕ) (i : Fin m) (χ : ℤ → ℝ)
    (u : Fin m → ℤ → ℝ) (p r ρ : ℝ),
  E.Nonempty → E ⊆ Finset.Icc lo hi →
  (∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x)) →
  (∀ x ∈ E, |χ x| ≤ 1) → (∀ j, j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1) →
  2 + Real.log (((Finset.Icc lo hi).card : ℝ) / E.card) ≤ p → 2 ≤ r → 0 < ρ → ρ < 1 →
  Real.exp ((2 + p + r + ρ⁻¹) ^ C) ≤ (Finset.Icc lo hi).card →
  ∃ (K : ℕ) (cf : Fin K → ℝ) (ψ : Fin K → ℤ → ℝ),
    (K : ℝ) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
    (∀ ν, ψ ν ∈ Nils (m - 1) ((2 + p + r + ρ⁻¹) ^ C)) ∧
    ∑ ν, |cf ν| ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
    avgNorm (Finset.Icc lo hi) w
      (fun y => signedAdjoint b i (Finset.Icc lo hi) E N χ u y - ∑ ν, cf ν * ψ ν y) ≤ ρ ∧
    avgNorm (Finset.Icc lo hi) r (fun y => ∑ ν, |cf ν| * ψ ν y) ≤ (2 + ρ⁻¹) ^ C

end MultilinearJumps

namespace MultilinearJumps

end MultilinearJumps

end
