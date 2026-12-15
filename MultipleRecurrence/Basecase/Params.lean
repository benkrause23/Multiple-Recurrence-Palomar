module

public import MultipleRecurrence.Basecase.Fragments

/-! # Parameters, constants, permitted shapes, the invariant `Adm`

-/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]

/-- Parameter relations of the stopping estimate (paper L1175, L1181-L1187). -/
def StopParams (c₁ p β ε γ η κ b B₀ : ℝ) (R : ℕ) : Prop :=
  γ = c₁ * ε ^ 2 ∧ η = γ * Real.exp (-(10 * p)) ∧
  κ = (η * Real.exp (-p) / 100) ^ (1 / (1 - CellPair.theta)) ∧ R = ⌈12 * p / γ⌉₊ ∧
  B₀ = (R + 1) * (32 / κ) ^ R ∧
  b = 2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p)

/-! ## F2. Parameters, constants, permitted shapes, the invariant `Adm` -/

/-- Absolute constants of the paper (L1189): `K` with `θK^{1-θ}>2`, `c₀` with `(c₀K)^θ ≤ 1/2`. -/
noncomputable def Kc : ℝ := 20
noncomputable def c0 : ℝ := 1 / 400
/-- The absolute constant `c₃` of the allowed refinements (to be fixed once the error constants
of the localization are known; any positive value is admissible in `allowed_refinements_exist`). -/
noncomputable def c3 : ℝ := 1 / 10000

/-- The parameters `p, β, ε, b, γ, η, κ, M, δ, c₂, j, R₀, ζ` after `allowed_refinements_exist`. -/
structure Par where
  p : ℝ
  β : ℝ
  ε : ℝ
  b : ℝ
  η : ℝ
  κ : ℝ
  ζ : ℝ
  M : ℝ
  δ : ℝ
  c₂ : ℝ
  j : ℕ
  R₀ : ℕ
  hp : 2 ≤ p
  hβ0 : 0 < β
  hβ1 : β ≤ 1
  hε0 : 0 < ε
  hε1 : ε < 1
  hb : 2 * p ≤ b
  hη0 : 0 < η
  hη1 : η ≤ 1
  hκ0 : 0 < κ
  hκ1 : κ ≤ 1
  hκη : κ ^ (1 - CellPair.theta) = η * Real.exp (-p) / 100
  hM : M = (c0 * κ)⁻¹
  hδ : δ = ε / 20
  hc₂ : c₂ = δ ^ 2 / 1000
  hR₀ : R₀ = ⌈32 / δ ^ 2⌉₊
  hj : 1 ≤ j
  hζ0 : 0 < ζ
  hζ1 : ζ ≤ 1
  hjη : 100 * Real.exp b * (M + 1) * (1 / 2 : ℝ) ^ (2 * j) ≤ η / 100
  hjc : ((1 + c₂ / 2) / (1 + c₂)) ^ (2 * j) ≤ c₂ / 1000
  hζη : Real.exp b * κ ^ (-(2 * CellPair.theta)) * ζ ≤ c3 * η
  hζc : M ^ (2 * (2 * R₀ * j)) * ζ ≤ c3 * c₂

/-- `V = 2 + p + ε⁻¹ + β⁻¹`. -/
noncomputable def Par.V (par : Par) : ℝ := 2 + par.p + par.ε⁻¹ + par.β⁻¹

/-- `τ_D = 1/(C·D)` for the rank `D = |Ω|` of the pair. -/
noncomputable def CellPair.tau {C : ℝ} (P : CellPair C N) : ℝ := 1 / (C * P.Ω.card)

/-- A *permitted shape* at base data `(Ω, ω₀)` (paper L1204-1209): a regular Bohr set
`C = B(Ω', ω') ⊆ B_{τ_D ζ/100}`, `C⁺ ⊆ B_{τ_D ζ/50}`, rank `≤ D + A`, `log (ω₀/ω') ≤ W`. -/
def PermittedAt (par : Par) (A W : ℝ) (Ω : Finset (ZMod N)) (ω₀ : ℝ)
    (Ω' : Finset (ZMod N)) (ω' : ℝ) : Prop :=
  Ω'.Nonempty ∧ 0 < ω' ∧ ω' ≤ 1 ∧ IsRegularBohr Creg N Ω' ω' ∧
  bohrSet N Ω' ω' ⊆ bohrSet N Ω (1 / (Creg * Ω.card) * par.ζ / 100 * ω₀) ∧
  bohrPlus Creg Ω' ω' ⊆ bohrSet N Ω (1 / (Creg * Ω.card) * par.ζ / 50 * ω₀) ∧
  (Ω'.card : ℝ) ≤ Ω.card + A ∧ Real.log (ω₀ / ω') ≤ W

/-- `ω₁` is a regular small dilate of `ω₀` for the frequencies `Ω`, with factor in
`[τ_D ζ/1000, τ_D ζ/500]` (paper L1209). Existence: `exists_regular_dilate`. -/
def DilAt (par : Par) (Ω : Finset (ZMod N)) (ω₀ ω₁ : ℝ) : Prop :=
  ∃ s ∈ Set.Icc (1 / (Creg * Ω.card) * par.ζ / 1000) (1 / (Creg * Ω.card) * par.ζ / 500),
    ω₁ = s * ω₀ ∧ IsRegularBohr Creg N Ω ω₁

/-- The invariant carried by the rounds: rank and inverse width stay polynomially bounded. -/
def Adm (A W : ℝ) (r : ℕ) (P : CellPair Creg N) : Prop :=
  (P.Ω.card : ℝ) ≤ 1 + r * A ∧ Real.log (1 / P.ω) ≤ r * W

theorem Adm_zero (A W : ℝ) (P : CellPair Creg N) (hΩ : P.Ω = {0}) (hω : P.ω = 1) :
    Adm A W 0 P := by
  simp [Adm, hΩ, hω]

/-- Same cells, smaller weights. -/
def CellPair.reweight {C : ℝ} (P : CellPair C N) (H₁' H₂' : ZMod N → ℝ)
    (h₁ : ∀ x, 0 ≤ H₁' x ∧ H₁' x ≤ P.H₁ x) (h₂ : ∀ x, 0 ≤ H₂' x ∧ H₂' x ≤ P.H₂ x) :
    CellPair C N :=
  { P with
    H₁ := H₁', H₂ := H₂'
    H₁_mem := fun x => ⟨(h₁ x).1, (h₁ x).2.trans (P.H₁_mem x).2⟩
    H₂_mem := fun x => ⟨(h₂ x).1, (h₂ x).2.trans (P.H₂_mem x).2⟩
    H₁_supp := fun x hx => le_antisymm (by have := (h₁ x).2; have := P.H₁_supp x hx; linarith) (h₁ x).1
    H₂_supp := fun x hx => le_antisymm (by have := (h₂ x).2; have := P.H₂_supp x hx; linarith) (h₂ x).1 }


end BasecaseSetup
end MultilinearJumps
