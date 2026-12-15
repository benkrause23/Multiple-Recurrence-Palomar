module

public import MultipleRecurrence.Basecase.OneRound
public import MultipleRecurrence.Basecase.Choices
public import MultipleRecurrence.Basecase.ChoicesPar
public import MultipleRecurrence.Basecase.TorusBound
public import MultipleRecurrence.Basecase.SmallNumerics
public import MultipleRecurrence.Analysis.BasecaseIterate
public import MultipleRecurrence.Paper.Statements

/-! # The base case of `ad:comparison`: assembly of (d1)

`round_construction'` (the round construction for all admissible pairs, from
`exists_par_of_le_one`, `order_of_choices`, `torus_bound_of_comp`, `c1_le_dropFactor`, `one_round`)
and `d1_of_round_construction : D1Statement` (via `d1_of_round_claim`). -/

@[expose] public section

open scoped BigOperators
open MultilinearJumps

namespace MultilinearJumps
namespace BasecaseSetup

/-- T0 follows from the pieces above (interface check; the sorries are the pieces). -/
theorem round_construction' :
    ∃ (c₁ : ℝ) (Cd : ℕ), 0 < c₁ ∧ c₁ ≤ 1 ∧
    ∀ p β ε : ℝ, 2 ≤ p → 0 < β → β ≤ 1 → 0 < ε → ε < 1 →
    ∀ (N : ℕ) [NeZero N] (f g : ZMod N → ℝ),
      (∀ z, 0 ≤ f z) → (∀ z, f z ≤ Real.exp p) → (∀ z, 0 ≤ g z) →
      (Fintype.card (ZMod N) : ℝ)⁻¹ * ∑ z, g z ^ (1 + β) ≤ Real.exp ((1 + β) * p) →
      (∀ ψ ∈ Nils 1 ((2 + p + ε⁻¹ + β⁻¹) ^ Cd),
        𝔼 y, (f y - g y) * ψ (y.val : ℤ) ≤ Real.exp (-((2 + p + ε⁻¹ + β⁻¹) ^ Cd))) →
    ∀ γ η κ b B₀ : ℝ, ∀ R : ℕ, StopParams c₁ p β ε γ η κ b B₀ R →
    ∃ Adm : ℕ → CellPair Creg N → Prop,
      (∀ P : CellPair Creg N, P.Ω = {0} → P.ω = 1 → Adm 0 P) ∧
      ∀ r < R, ∀ P : CellPair Creg N, Adm r P → ∃ rd : Round Creg N,
        rd.StepI P (truncA f g ε b) (tailG g b) η ∧ rd.StepP P γ ∧ rd.StepL P (32 / κ) ∧
        ∀ ν, Adm (r + 1) (rd.child ν) := by
  obtain ⟨Cp, hCp⟩ := exists_par_of_le_one c1 c1_pos c1_le_one
  obtain ⟨Cc, hCc⟩ := order_of_choices Cp
  refine ⟨c1, Cc, c1_pos, c1_le_one, ?_⟩
  intro p β ε hp hβ0 hβ1 hε0 hε1 N _ f g hf0 hf hg0 hgmom hcomp γ η κ b B₀ R hsp
  obtain ⟨par, rfl, rfl, rfl, rfl, rfl, rfl, hpoly⟩ :=
    hCp p β ε hp hβ0 hβ1 hε0 hε1 γ η κ b B₀ R hsp
  obtain ⟨A, W, Dmax, Wmax, Pn, hA0, hW0', hA, hW, hD, hWm, hD1, hW0, hP₁, hP₂, hPn⟩ :=
    hCc par R hpoly
  have hV : par.V = 2 + par.p + par.ε⁻¹ + par.β⁻¹ := rfl
  have htor : TorusBound f g par.η Dmax Wmax := by
    refine torus_bound_of_comp (P := par.V ^ Cc) f g hf (fun z => hg0 z) par.hη0 par.hη1 hD1 hW0
      ?_ ?_ ?_
    · rw [hV] at *; exact hcomp
    · linarith
    · linarith
  refine ⟨Adm A W, fun P hΩ hω => Adm_zero A W P hΩ hω, ?_⟩
  intro r hr P hP
  have hγ : γ ≤ dropFactor par / 2 := by
    rw [hsp.1]; exact c1_le_dropFactor par
  have hlog : 0 ≤ Real.log (2000 * Creg * Dmax / par.ζ) :=
    Real.log_nonneg (by rw [le_div_iff₀ par.hζ0]; unfold Creg; nlinarith [par.hζ1])
  have hr' : (r : ℝ) ≤ R := by exact_mod_cast hr.le
  exact one_round par A W Dmax Wmax hf0 hf hg0 htor hγ hA hW r
    (by nlinarith [mul_le_mul_of_nonneg_right hr' hA0])
    (by nlinarith [mul_le_mul_of_nonneg_right hr' hW0']) P hP

theorem d1_of_round_construction : D1Statement := by
  obtain ⟨c₁, Cd, hc₁0, hc₁1, key⟩ := round_construction'
  refine ⟨Cd, ?_⟩
  intro p β ε hp hβ0 hβ1 hε0 hε1 N _ _hprime _hodd _hN f g hf hg hgnorm hcomp H₁ H₂ h₁ h₂
  have hgmom : (Fintype.card (ZMod N) : ℝ)⁻¹ * ∑ z, g z ^ (1 + β) ≤
      Real.exp ((1 + β) * p) := by
    unfold avgNorm at hgnorm
    simp only [Finset.card_univ] at hgnorm
    have hs : (0 : ℝ) < 1 + β := by linarith
    have hX : 0 ≤ (Fintype.card (ZMod N) : ℝ)⁻¹ * ∑ z, |g z| ^ (1 + β) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (abs_nonneg _) _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hX _) hgnorm hs.le
    rw [← Real.rpow_mul hX, one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one,
      ← Real.exp_mul] at h2
    have e : ∀ z, |g z| = g z := fun z => abs_of_nonneg ((hg z))
    simp only [e] at h2
    simpa [mul_comm] using h2
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = c₁ * ε ^ 2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = γ * Real.exp (-(10 * p)) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (η * Real.exp (-p) / 100) ^ (1 / (1 - CellPair.theta)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈12 * p / γ⌉₊ := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = (R + 1) * (32 / κ) ^ R := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p) := ⟨_, rfl⟩
  obtain ⟨Adm, hAdm0, hclaim⟩ := key p β ε hp hβ0 hβ1 hε0 hε1 N f g (fun z => (hf z).1)
    (fun z => (hf z).2) hg hgmom hcomp γ η κ b B₀ R ⟨hγ, hη, hκ, hR, hB₀, hb⟩
  have hmain := @d1_of_round_claim N _ Creg Adm f g p β ε c₁ γ η κ b B₀ R hp hβ0 hβ1 hε0 hε1
    hc₁0 hc₁1
    (fun z => (hf z).1) (fun z => (hf z).2) hg hgmom hγ hη hκ hR hB₀ hb hclaim hAdm0 H₁ H₂ h₁ h₂
    (by norm_num [Creg])
  simpa [Finset.expect_eq_sum_div_card, Finset.sum_div, div_eq_inv_mul, pow_two, mul_comm,
    mul_left_comm, mul_assoc, Finset.mul_sum] using hmain

end BasecaseSetup
end MultilinearJumps

end
