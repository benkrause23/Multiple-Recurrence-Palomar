module

public import MultipleRecurrence.Basecase.OneRoundAux

/-! # One round: the shared context and the output at a center

`Ctx` bundles the hypotheses shared by all steps of the construction at a pair `P` whose
concentrations have been removed.  `CenterOut` is the output of the construction at one center
`(x₀, y₀)`: a round with the three fragments, uniform in the three cases of the classification. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
namespace W61A

variable {N : ℕ} [NeZero N]

/-- The logarithmic loss of one dilation step. -/
noncomputable def Lg (par : Par) (Dmax : ℝ) : ℝ := Real.log (2000 * Creg * Dmax / par.ζ)

/-- The hypotheses shared by the construction at the pair `P`. -/
structure Ctx (par : Par) (A W Dmax Wmax : ℝ) (f g : ZMod N → ℝ) (r : ℕ)
    (P : CellPair Creg N) : Prop where
  hf0 : ∀ z, 0 ≤ f z
  hf : ∀ z, f z ≤ Real.exp par.p
  hg0 : ∀ z, 0 ≤ g z
  htor : TorusBound f g par.η Dmax Wmax
  hA : (2 + qmax par + 100 / par.c₂) ^ capShape ≤ A
  hW : (2 + Dmax + qmax par + 100 / par.c₂) ^ capShape +
    3 * Real.log (2000 * Creg * Dmax / par.ζ) ≤ W
  hr₁ : 1 + r * A ≤ Dmax
  hr₂ : r * W + 3 * Real.log (2000 * Creg * Dmax / par.ζ) ≤ Wmax
  hP : Adm A W r P
  hnc : NoConc par A W P
  hu : par.κ ≤ P.u
  hv : par.κ ≤ P.v

section facts
variable {par : Par} {A W Dmax Wmax : ℝ} {f g : ZMod N → ℝ} {r : ℕ} {P : CellPair Creg N}

lemma Ctx.facts (hc : Ctx par A W Dmax Wmax f g r P) :
    0 ≤ A ∧ 1 ≤ Dmax ∧ (P.Ω.card : ℝ) ≤ Dmax ∧ 0 ≤ Lg par Dmax ∧ 3 * Lg par Dmax ≤ W := by
  have hq := (W59B.q_facts par).1
  have hc2 := W59B.c₂_pos par
  have hcap := capShape_nonneg
  have hA0 : 0 ≤ A := by
    refine le_trans (Real.rpow_nonneg (by positivity) _) hc.hA
  have hr0 : (0 : ℝ) ≤ r * A := mul_nonneg (Nat.cast_nonneg _) hA0
  have hD1 : 1 ≤ Dmax := by have := hc.hr₁; linarith
  have hD : (P.Ω.card : ℝ) ≤ Dmax := hc.hP.1.trans (by have := hc.hr₁; linarith)
  have hLg : 0 ≤ Lg par Dmax := by
    unfold Lg
    refine Real.log_nonneg ?_
    have := par.hζ0
    have := par.hζ1
    rw [le_div_iff₀ par.hζ0]
    have : (Creg : ℝ) = 400 := rfl
    nlinarith
  refine ⟨hA0, hD1, hD, hLg, ?_⟩
  have h0 : 0 ≤ (2 + Dmax + qmax par + 100 / par.c₂) ^ capShape :=
    Real.rpow_nonneg (by positivity) _
  have := hc.hW
  unfold Lg
  linarith

/-- The two dilation steps `P.ω ⟶ ωL ⟶ ωS`. -/
lemma dil_chain (hc : Ctx par A W Dmax Wmax f g r P) {ωL ωS : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) :
    0 < ωL ∧ ωL ≤ P.ω ∧ ωL ≤ 1 ∧ 0 < ωS ∧ ωS ≤ ωL ∧ ωS ≤ 1 ∧
      IsRegularBohr Creg N P.Ω ωS ∧ Real.log (P.ω / ωL) ≤ Lg par Dmax ∧
      Real.log (ωL / ωS) ≤ Lg par Dmax ∧ Real.log (P.ω / ωS) ≤ 2 * Lg par Dmax ∧
      Real.log (1 / ωS) ≤ r * W + 2 * Lg par Dmax := by
  obtain ⟨-, -, hD, -, -⟩ := hc.facts
  obtain ⟨hL0, hLle, -, hLlog⟩ := dil_data par P.nonempty P.ω_pos P.ω_le hL hD
  have hLω1 : ωL ≤ 1 := hLle.trans P.ω_le
  obtain ⟨hS0, hSle, hSreg, hSlog⟩ := dil_data par P.nonempty hL0 hLω1 hS hD
  have hlog : Real.log (P.ω / ωS) = Real.log (P.ω / ωL) + Real.log (ωL / ωS) := by
    rw [show P.ω / ωS = (P.ω / ωL) * (ωL / ωS) by field_simp,
      Real.log_mul (div_pos P.ω_pos hL0).ne' (div_pos hL0 hS0).ne']
  have hinv : Real.log (1 / ωS) = Real.log (1 / P.ω) + Real.log (P.ω / ωS) := by
    rw [show 1 / ωS = (1 / P.ω) * (P.ω / ωS) by have := P.ω_pos; field_simp,
      Real.log_mul (by have := P.ω_pos; positivity) (div_pos P.ω_pos hS0).ne']
  have h2 := hc.hP.2
  unfold Lg
  refine ⟨hL0, hLle, hLω1, hS0, hSle, hSle.trans hLω1, hSreg, hLlog, hSlog, ?_, ?_⟩
  · linarith
  · linarith

/-- A permitted shape for the dilates of `ωS`, and the same shape seen from the base width `P.ω`. -/
lemma Ctx.permitted_pair (hc : Ctx par A W Dmax Wmax f g r P) {ωL ωS : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) {A₁ W₁ : ℝ}
    {Ωc : Finset (ZMod N)} {ωc : ℝ} (h : PermittedAt par A₁ W₁ P.Ω ωS Ωc ωc) (hA₁ : A₁ ≤ A)
    (hW₁ : W₁ + 2 * Lg par Dmax ≤ W) :
    PermittedAt par A W P.Ω ωS Ωc ωc ∧ PermittedAt par A W P.Ω P.ω Ωc ωc := by
  obtain ⟨-, -, -, hLg, -⟩ := hc.facts
  obtain ⟨hL0, hLle, -, hS0, hSL, -, -, -, -, hlog, -⟩ := dil_chain hc hL hS
  refine ⟨permitted_rebase (V := 0) h hS0 hS0 le_rfl (by rw [div_self hS0.ne', Real.log_one]) hA₁
      (by linarith),
    permitted_rebase h hS0 P.ω_pos (hSL.trans hLle) hlog hA₁ hW₁⟩

lemma Ctx.permitted_L (hc : Ctx par A W Dmax Wmax f g r P) {ωL : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) : PermittedAt par A W P.Ω P.ω P.Ω ωL := by
  obtain ⟨hA0, -, hD, hLg, hW3⟩ := hc.facts
  exact permitted_of_dil par P.nonempty P.ω_pos P.ω_le hL hA0 hD (by unfold Lg at *; linarith)

lemma Ctx.permitted_dil (hc : Ctx par A W Dmax Wmax f g r P) {ωL ωS ωS' : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) (hS' : DilAt par P.Ω ωS ωS') :
    PermittedAt par A W P.Ω ωS P.Ω ωS' ∧ PermittedAt par A W P.Ω P.ω P.Ω ωS' := by
  obtain ⟨hA0, -, hD, hLg, hW3⟩ := hc.facts
  obtain ⟨-, -, -, hS0, -, hS1, -, -, -, -, -⟩ := dil_chain hc hL hS
  exact hc.permitted_pair hL hS
    (permitted_of_dil par P.nonempty hS0 hS1 hS' (A := 0) (W := Lg par Dmax) le_rfl hD le_rfl)
    hA0 (by linarith)

end facts

/-- The localized potential `x = (u₀ v₀)^θ` at a center. -/
noncomputable def xpot (P : CellPair Creg N) (L : Finset (ZMod N)) (x₀ y₀ : ZMod N) : ℝ :=
  (locMean P.H₁ x₀ L * locMean P.H₂ y₀ L) ^ CellPair.theta

lemma xpot_nonneg (P : CellPair Creg N) (L : Finset (ZMod N)) (x₀ y₀ : ZMod N) :
    0 ≤ xpot P L x₀ y₀ :=
  Real.rpow_nonneg (mul_nonneg (locMean_nonneg (fun x => (P.H₁_mem x).1) _ _)
    (locMean_nonneg (fun x => (P.H₂_mem x).1) _ _)) _

/-- The output of the construction at the center `(x₀, y₀)`: a round `rd` whose fragments are
those of the three classes (terminal, small local mean, second alternative). -/
structure CenterOut (par : Par) (A W : ℝ) (r : ℕ) (P : CellPair Creg N) (f g : ZMod N → ℝ)
    (ωL ωS : ℝ) (x₀ y₀ : ZMod N) (rd : Round Creg N) (Ωc : Finset (ZMod N)) (ωc pot : ℝ) :
    Prop where
  perm : PermittedAt par A W P.Ω ωS Ωc ωc
  fragI : rd.FragI (truncA f g par.ε par.b) (tailG g par.b)
    (locI P (truncA f g par.ε par.b) (bohrSet N P.Ω ωL) (bohrSet N P.Ω ωS) x₀ y₀)
    (par.η / 10 * xpot P (bohrSet N P.Ω ωL) x₀ y₀ + 10 * Real.exp par.b * par.ζ)
  fragP : rd.FragP pot
  cls : pot = 0 ∨ (pot ≤ xpot P (bohrSet N P.Ω ωL) x₀ y₀ ∧
      xpot P (bohrSet N P.Ω ωL) x₀ y₀ ≤ P.Phi / 2) ∨
    pot ≤ (1 - dropFactor par) * xpot P (bohrSet N P.Ω ωL) x₀ y₀
  fragL : rd.FragL (fun z => centerNu (bohrSet N P.Ω ωS) x₀ y₀ z +
    conv (conv (centerNu (bohrSet N P.Ω ωS) x₀ y₀) (unifMeas (bohrPlus Creg Ωc ωc)))
      (unifMeas (bohrPlus Creg Ωc ωc)) z)
  adm : ∀ ν, Adm A W (r + 1) (rd.child ν)

end W61A
end BasecaseSetup
end MultilinearJumps

end
