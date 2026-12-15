module

public import MultipleRecurrence.Basecase.Params

/-! # Local quantities and numerics of the round construction

`TorusBound`, `NoConc`, `locW`, `locMean`,
`locI`, `RF`, `Kset`, `smoothW`, `locF`, `dropFactor`, `centerNu`, `qmax`, `PolyBdd`, `c1`, and the proved
numerics `stepL_budget`, `c1_pos`, `c1_le_one`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]

/-- Output of the torus minorization: on every regular Bohr set of bounded rank and width, all
translates have `f - g`-average at most `η/100` (paper L1267-L1271). -/
def TorusBound (f g : ZMod N → ℝ) (η Dmax Wmax : ℝ) : Prop :=
  ∀ (Ω : Finset (ZMod N)) (ω : ℝ), Ω.Nonempty → 0 < ω → ω ≤ 1 → IsRegularBohr Creg N Ω ω →
    (Ω.card : ℝ) ≤ Dmax → Real.log (1 / ω) ≤ Wmax →
    ∀ z, avg (bohrSet N Ω ω) (fun s => f (z + s) - g (z + s)) ≤ η / 100

/-- No concentration: on every translate of every permitted shape, the mean of each weight is at
most `K` times its mean on the cell (paper L1211-L1216). -/
def NoConc (par : Par) (A W : ℝ) (P : CellPair Creg N) : Prop :=
  ∀ (Ω' : Finset (ZMod N)) (ω' : ℝ), PermittedAt par A W P.Ω P.ω Ω' ω' → ∀ x : ZMod N,
    avg (cell Ω' ω' x) P.H₁ ≤ Kc * P.u ∧ avg (cell Ω' ω' x) P.H₂ ≤ Kc * P.v

/-- Localized weight `h(t) = H(x₀ + t) 1_L(t)` (paper L1224). -/
noncomputable def locW (H : ZMod N → ℝ) (x₀ : ZMod N) (L : Finset (ZMod N)) : ZMod N → ℝ :=
  open Classical in fun t => if t ∈ L then H (x₀ + t) else 0

/-- Mean `u₀`, `v₀` of a localized weight on `L`. -/
noncomputable def locMean (H : ZMod N → ℝ) (x₀ : ZMod N) (L : Finset (ZMod N)) : ℝ :=
  avg L (locW H x₀ L)

/-- The localized integral `E_{r∈L} E_{s,s'∈S} h₁(r) h₂(s+s'-r) a(x₀+y₀+s+s')` at centers
`(x₀,y₀)`; the law of `s+s'` is `ν = m_S * m_S` (paper L1219-L1228). -/
noncomputable def locI (P : CellPair Creg N) (a : ZMod N → ℝ) (L S : Finset (ZMod N))
    (x₀ y₀ : ZMod N) : ℝ :=
  avg L fun r => avg S fun s => avg S fun s' =>
    locW P.H₁ x₀ L r * locW P.H₂ y₀ L (s + s' - r) * a (x₀ + y₀ + (s + s'))

/-- `R_F(t) = |L|⁻¹ ∑ₓ F(x+t) F(x)`. -/
noncomputable def RF (L : Finset (ZMod N)) (F : ZMod N → ℝ) (z : ZMod N) : ℝ :=
  (L.card : ℝ)⁻¹ * ∑ x, F (x + z) * F x

open Classical in
/-- `K'`: differences in `S - (s₀ + S')` with `R_F ≥ 1 + c₂/2` (paper L1278). -/
noncomputable def Kset (par : Par) (L S S' : Finset (ZMod N)) (F : ZMod N → ℝ) (s₀ : ZMod N) :
    Finset (ZMod N) :=
  Finset.univ.filter fun z => (∃ a ∈ S, ∃ s ∈ S', z = a - (s₀ + s)) ∧ 1 + par.c₂ / 2 ≤ RF L F z
/-- Local means of the smoothed weights: `U(r) = E_{t∈C} h₁(r+t)`, `W(t') = E_{t∈C} h₂(t'+t)`. -/
noncomputable def smoothW (H : ZMod N → ℝ) (x₀ : ZMod N) (L C : Finset (ZMod N)) (r : ZMod N) :
    ℝ := avg C fun t => locW H x₀ L (r + t)

/-- Normalized localized weight `F = h/u₀` (paper L1238). -/
noncomputable def locF (H : ZMod N → ℝ) (x₀ : ZMod N) (L : Finset (ZMod N)) : ZMod N → ℝ :=
  fun x => locW H x₀ L x / locMean H x₀ L

/-- The constant by which the potential drops (`c = c₂/5` in `potential_drop_of_second_moment`,
`K' = K/c₀`). -/
noncomputable def dropFactor (par : Par) : ℝ := par.c₂ / (20 * (1 + Real.sqrt (Kc / c0)) ^ 2)

/-- The measure `δ_{x₀+y₀} * ν`, `ν = m_S * m_S`, as a function (point masses). -/
noncomputable def centerNu (S : Finset (ZMod N)) (x₀ y₀ : ZMod N) : ZMod N → ℝ :=
  fun z => avg S fun s => avg S fun s' => pointMass (x₀ + y₀ + (s + s')) z

/-- The measure budget: `8/κ + 4 + 16 ≤ 32/κ` for `κ ≤ 1`. -/
theorem stepL_budget {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) : 8 / κ + 4 + 16 ≤ 32 / κ := by
  have h : 20 ≤ 24 / κ := by rw [le_div_iff₀ h0]; linarith
  have : 32 / κ = 8 / κ + 24 / κ := by ring
  linarith
/-- The largest density parameter `q'` used by `second_alternative_shape`. -/
noncomputable def qmax (par : Par) : ℝ := 1 + (2 * par.R₀ * par.j) * Real.log (2 * par.M ^ 2)

/-- Polynomial boundedness of the parameters (output of `allowed_refinements_exist`, `b_le`, ...). -/
def PolyBdd (par : Par) (R : ℕ) (Cp : ℕ) : Prop :=
  par.p ≤ par.V ^ Cp ∧ par.b ≤ par.V ^ Cp ∧ Real.log (1 / par.η) ≤ par.V ^ Cp ∧
  Real.log (1 / par.κ) ≤ par.V ^ Cp ∧ Real.log (1 / par.ζ) ≤ par.V ^ Cp ∧
  (2 * par.R₀ * par.j : ℝ) ≤ par.V ^ Cp ∧ (R : ℝ) ≤ par.V ^ Cp ∧ par.c₂⁻¹ ≤ par.V ^ Cp

/-- The explicit absolute constant `c₁`: `γ = c₁ ε² = dropFactor/2`. -/
noncomputable def c1 : ℝ := 1 / (16000000 * (1 + Real.sqrt (Kc / c0)) ^ 2)

theorem c1_pos : 0 < c1 := by unfold c1; positivity
theorem c1_le_one : c1 ≤ 1 := by
  unfold c1
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (1 + Real.sqrt (Kc / c0)), Real.sqrt_nonneg (Kc / c0)]


end BasecaseSetup
end MultilinearJumps
