module

public import MultipleRecurrence.Paper.MarksStatements
public import MultipleRecurrence.Paper.OneIncreaseStatement
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.Subdivision
public import MultipleRecurrence.Paper.RecordMass

/-! # Proposition `transfer`: summands and statements

`TestSums` (cutoff-free summands), `TransferStatement`, `CutoffStatement`, `TestSums.withCut`.
 -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

/-- Summands of Proposition `transfer`: no cutoff. -/
structure TestSums (m : ℕ) (q : ℝ) where
  Ω : Fin m → Type
  [fin : ∀ i, Fintype (Ω i)]
  coef : (i : Fin m) → Ω i → ℝ
  ψ : (i : Fin m) → Ω i → ℤ → ℝ
  ψ_mem : ∀ i u, ψ i u ∈ Nils (m - 1) q
  card_le : ∀ i, (Fintype.card (Ω i) : ℝ) ≤ Real.exp q
  coef_sum : ∀ i, ∑ u, |coef i u| ≤ Real.exp q

attribute [instance] TestSums.fin

/-- `W_i = ∑ c_{iν} ψ_{iν}`. -/
noncomputable def TestSums.W {q : ℝ} (T : TestSums m q) (i : Fin m) (y : ℤ) : ℝ :=
  ∑ u, T.coef i u * T.ψ i u y

/-- `H_i = ∑ |c_{iν}| ψ_{iν}`. -/
noncomputable def TestSums.H {q : ℝ} (T : TestSums m q) (i : Fin m) (y : ℤ) : ℝ :=
  ∑ u, |T.coef i u| * T.ψ i u y

/-- Proposition `transfer`. -/
def TransferStatement (b : Fin m → ℤ) (C₀ : ℝ) : Prop :=
  2 ≤ m → Function.Injective b → (∀ i, b i ≠ 0) → 8 * (Paper.bStar b : ℝ) ≤ C₀ →
  ∃ C : ℕ, ∀ q K ξ : ℝ, 2 ≤ q → 1 ≤ K → 0 < ξ → ξ < 1 →
  ∃ R : ℝ, 1 ≤ R ∧ R ≤ (2 + q + K + ξ⁻¹) ^ C ∧
  ∀ (T : TestSums m q) (s : ℤ) (e : ℕ),
    (∀ i, avgNorm (Finset.Icc s (s + 2 ^ e - 1)) (100 * (m : ℝ)) (T.H i) ≤ K) →
  ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b C₀ (Finset.Icc s (s + 2 ^ e - 1))) →
    Paper.SiteCondition (Finset.Icc s (s + 2 ^ e - 1)) L →
    (∀ I ∈ Paper.occupiedHosts L, max (density L I) ((I.card : ℝ)⁻¹) ≤ 1 / R) →
  ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ R ∧
    ∀ Lsel : Fin L.length → ℕ, (∀ a : Fin L.length, L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost (Finset.Icc s (s + 2 ^ e - 1)) L M L[a]).card ∧
      ∀ i, L[a].center + b i * Lsel a ∈ Finset.Icc s (s + 2 ^ e - 1)) →
    ∑ a : Fin L.length, L[a].weight *
      |Paper.intAverage b T.W L[a].len L[a].center - Paper.intAverage b T.W (Lsel a) L[a].center|
        ≤ ξ * (Finset.Icc s (s + 2 ^ e - 1)).card

/-- The cutoff: a degree-one test of complexity `(2+Λ)^κ`, supported in `A`, equal to one except at
`≤ 2 e^{-Λ}|A|` sites of `A`. -/
def CutoffStatement (b : Fin m → ℤ) (κ : ℕ) : Prop :=
  ∀ (s : ℤ) (e : ℕ) (Λ : ℝ), 0 ≤ Λ →
  ∃ cut : ℤ → ℝ, cut ∈ Nils 1 ((2 + Λ) ^ κ) ∧
    (∀ y ∈ plusInterval b s e, y ∉ Finset.Icc s (s + 2 ^ e - 1) → cut y = 0) ∧
    (((Finset.Icc s (s + 2 ^ e - 1)).filter fun y => cut y ≠ 1).card : ℝ) ≤
      2 * Real.exp (-Λ) * 2 ^ e

/-- `Summands` from `TestSums` and a cutoff. -/
def TestSums.withCut {q : ℝ} (T : TestSums m q) {Λ : ℝ} {κ : ℕ} (cut : ℤ → ℝ)
    (hcut : cut ∈ Nils 1 ((2 + Λ) ^ κ)) : Summands m q Λ κ where
  Ω := T.Ω
  coef := T.coef
  ψ := T.ψ
  cut := cut
  ψ_mem := T.ψ_mem
  cut_mem := hcut
  card_le := T.card_le
  coef_sum := T.coef_sum

end MultilinearJumps

end
