module

public import MultipleRecurrence.Analysis.BohrRegular

/-! # The setting of the stopping estimate (Appendix A, proof of Lemma `basecase`)

Source: `sources/Multilinear_Jumps_Standalone.tex`, lines 1157–1181. On the cyclic group `ZMod N`:
cells (translates of a regular Bohr set), cell pairs with `[0,1]`-valued weights supported on the
cells (L1164), the integral `I_B` (the left side of (d1) with the truncated `a` and independent
uniform samples on the cells), the means `u, v`, the potential `Φ_B = (uv)^θ` with `θ = 1/4`, the
measure `Λ_B = δ_{x_B+y_B} * m_{B⁺} * m_{B⁺}` (L1165–1167), the truncation `a = f − (1+ε)g₀`, `g₀
= min(g, e^b)`, `G₁ = g − g₀` (L1163), and the round inequalities (stepI), (stepP), (stepL)
(L1174–1178). Measures are identified with the functions of their point masses (L1167). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup

variable {N : ℕ} [NeZero N]

/-- Counting convolution `(F * H)(x) = ∑_y F(y) H(x - y)` (source L1120); a measure on `ZMod N`
is identified with the function of its point masses (source L1167). -/
def conv (F H : ZMod N → ℝ) (x : ZMod N) : ℝ := ∑ y, F y * H (x - y)

/-- The unit point mass `δ_z` (source L1167). -/
def pointMass (z : ZMod N) : ZMod N → ℝ := fun x => if x = z then 1 else 0

/-- The uniform probability `m_S = 1_S / |S|` (source L1120); intended only for nonempty `S`
(for `S = ∅` it is `0`, never used: all `S` below contain `0`). -/
noncomputable def unifMeas (S : Finset (ZMod N)) : ZMod N → ℝ :=
  fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0

/-- `B^+ = B_{1+τ_D}`, `τ_D = 1/(C·D)` (source L1125, with the repo's convention `c = 1/C`,
see `regular_translation_bound`). -/
noncomputable def bohrPlus (C : ℝ) (Ω : Finset (ZMod N)) (ω : ℝ) : Finset (ZMod N) :=
  bohrSet N Ω ((1 + 1 / (C * Ω.card)) * ω)

/-- The cell `x + B(Ω, ω)`. -/
noncomputable def cell (Ω : Finset (ZMod N)) (ω : ℝ) (x : ZMod N) : Finset (ZMod N) :=
  (bohrSet N Ω ω).image (x + ·)

/-- Uniform average over a finite set (an "independent uniform sample" as a finite average). -/
noncomputable def avg (S : Finset (ZMod N)) (F : ZMod N → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, F x

/-- A pair of cells `x_B + B`, `y_B + B` of one regular Bohr set `B` with `[0,1]`-valued weights
supported on the cells (extended by zero), source L1164. -/
structure CellPair (C : ℝ) (N : ℕ) [NeZero N] where
  C_pos : 0 < C
  Ω : Finset (ZMod N)
  ω : ℝ
  xB : ZMod N
  yB : ZMod N
  H₁ : ZMod N → ℝ
  H₂ : ZMod N → ℝ
  nonempty : Ω.Nonempty
  ω_pos : 0 < ω
  ω_le : ω ≤ 1
  regular : IsRegularBohr C N Ω ω
  H₁_mem : ∀ x, 0 ≤ H₁ x ∧ H₁ x ≤ 1
  H₂_mem : ∀ x, 0 ≤ H₂ x ∧ H₂ x ≤ 1
  H₁_supp : ∀ x, x ∉ cell Ω ω xB → H₁ x = 0
  H₂_supp : ∀ x, x ∉ cell Ω ω yB → H₂ x = 0

namespace CellPair
variable {C : ℝ}

/-- The first cell. -/
noncomputable def cell₁ (P : CellPair C N) : Finset (ZMod N) := cell P.Ω P.ω P.xB
noncomputable def cell₂ (P : CellPair C N) : Finset (ZMod N) := cell P.Ω P.ω P.yB

/-- `B⁺` of the pair. -/
noncomputable def plus (P : CellPair C N) : Finset (ZMod N) := bohrPlus C P.Ω P.ω

/-- Mean `u` of the first weight on its cell. -/
noncomputable def u (P : CellPair C N) : ℝ := avg P.cell₁ P.H₁
/-- Mean `v` of the second weight on its cell. -/
noncomputable def v (P : CellPair C N) : ℝ := avg P.cell₂ P.H₂

/-- `θ = 1/4` (source L1165). -/
noncomputable def theta : ℝ := 1 / 4

/-- The potential `Φ_B = (u v)^θ`. -/
noncomputable def Phi (P : CellPair C N) : ℝ := (P.u * P.v) ^ theta

/-- `I_B(a)`: `E_{x ∈ x_B+B, y ∈ y_B+B} H₁(x) H₂(y) a(x+y)`, independent uniform samples. -/
noncomputable def I (P : CellPair C N) (a : ZMod N → ℝ) : ℝ :=
  avg P.cell₁ fun x => avg P.cell₂ fun y => P.H₁ x * P.H₂ y * a (x + y)

/-- `Λ_B = δ_{x_B+y_B} * m_{B⁺} * m_{B⁺}`. -/
noncomputable def Lam (P : CellPair C N) : ZMod N → ℝ :=
  conv (conv (pointMass (P.xB + P.yB)) (unifMeas P.plus)) (unifMeas P.plus)

end CellPair

/-- Truncated `a = f - (1+ε) g₀`, `g₀ = min(g, e^b)` (source L1163). -/
noncomputable def truncA (f g : ZMod N → ℝ) (ε b : ℝ) : ZMod N → ℝ :=
  fun z => f z - (1 + ε) * min (g z) (Real.exp b)

/-- `G₁ = g - g₀`. -/
noncomputable def tailG (g : ZMod N → ℝ) (b : ℝ) : ZMod N → ℝ :=
  fun z => g z - min (g z) (Real.exp b)

variable {C : ℝ}

/-! ### Rounds -/

/-- One round at a parent pair: finitely many children with coefficients `b_ν ≥ 0` and a
nonnegative measure `σ` (point masses) of stopping sums (source L1170-L1178). -/
structure Round (C : ℝ) (N : ℕ) [NeZero N] where
  ι : Type
  fin : Fintype ι
  b : ι → ℝ
  b_nonneg : ∀ ν, 0 ≤ b ν
  child : ι → CellPair C N
  σ : ZMod N → ℝ
  σ_nonneg : ∀ z, 0 ≤ σ z

instance (r : Round C N) : Fintype r.ι := r.fin

namespace Round

/-- (stepI): `I_B ≤ ∑ b_ν I_ν + η Φ_B + 2 ∫ G₁ dσ_B`. -/
def StepI (r : Round C N) (P : CellPair C N) (a G₁ : ZMod N → ℝ) (η : ℝ) : Prop :=
  P.I a ≤ ∑ ν, r.b ν * (r.child ν).I a + η * P.Phi + 2 * ∑ z, G₁ z * r.σ z

/-- (stepP): `∑ b_ν Φ_ν ≤ (1-γ) Φ_B`. -/
def StepP (r : Round C N) (P : CellPair C N) (γ : ℝ) : Prop :=
  ∑ ν, r.b ν * (r.child ν).Phi ≤ (1 - γ) * P.Phi

/-- (stepL): `σ_B + ∑ b_ν Λ_ν ≤ c Λ_B` pointwise (`c = 32/κ`). -/
def StepL (r : Round C N) (P : CellPair C N) (c : ℝ) : Prop :=
  ∀ z, r.σ z + ∑ ν, r.b ν * (r.child ν).Lam z ≤ c * P.Lam z

end Round

end BasecaseSetup
end MultilinearJumps

end
