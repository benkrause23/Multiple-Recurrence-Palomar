module

public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Analysis.D1Suffices
public import MultipleRecurrence.Tests.Basic

/-!
# The base case of Proposition `ad:comparison` from (d1)

Graph nodes `basecase` (paper lines 1107–1109) and `basecase#d1-suffices` (lines 1152–1161): the
base case `PositiveComparisonStatement 1` follows from (d1) by `d1_suffices`, since the
positive degree-zero tests are the constants in `[0,1]` (`Nils_zero_iff`).
-/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

/-- Uniform average over `ZMod N` as a normalized sum. -/
theorem E_eq {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : (𝔼 x, f x) = (N : ℝ)⁻¹ * ∑ x, f x := by
  simp [Finset.expect, ZMod.card, NNRat.smul_def, Finset.mul_sum]

/-- The base case of Proposition `ad:comparison` follows from (d1). -/
theorem basecase_of_d1 (h1 : D1Statement) : PositiveComparisonStatement 1 := by
  intro _
  obtain ⟨Cd, hCd⟩ := h1
  refine ⟨Cd, ?_⟩
  intro p β ε hp hβ0 hβ1 hε0 hε1 N _ hNp hNo hN f g J hf hJ hg hgn hP
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set a : ZMod N → ℝ := fun y => f y - (1 + ε) * g y with ha
  have hd1 : ∀ H₁ H₂ : ZMod N → ℝ, (∀ x, 0 ≤ H₁ x ∧ H₁ x ≤ 1) → (∀ y, 0 ≤ H₂ y ∧ H₂ y ≤ 1) →
      ((Fintype.card (ZMod N) : ℝ)⁻¹) ^ 2 * ∑ x, ∑ y, H₁ x * H₂ y * a (x + y) ≤
        Real.exp (-(4 * p)) := by
    intro H₁ H₂ h₁ h₂
    have := hCd p β ε hp hβ0 hβ1 hε0 hε1 N hNp hNo hN f g hf hg hgn hP H₁ H₂ h₁ h₂
    simp only [E_eq] at this
    simp only [ZMod.card]
    calc _ = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ x, ∑ y, H₁ x * H₂ y * a (x + y)) := by ring
      _ = (N : ℝ)⁻¹ * ∑ x, ((N : ℝ)⁻¹ * ∑ y, H₁ x * H₂ y * a (x + y)) := by
          rw [Finset.mul_sum (a := (N : ℝ)⁻¹)]
      _ ≤ _ := this
  have hS := d1_suffices a J (by linarith) (fun y => (hJ y).1) (fun y => (hJ y).2) hd1
  refine ⟨Finset.univ.filter fun h ↦
        Real.exp (-p) < (Fintype.card (ZMod N) : ℝ)⁻¹ * ∑ y, a y * J (y + h), ?_, ?_⟩
  · simpa [ZMod.card] using hS
  · intro h hh ψ' hψ'
    have hψ : ψ' ∈ Nils 0 p := by simpa using hψ'
    obtain ⟨c, hc0, hc1, rfl⟩ := (Nils_zero_iff hp).1 hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, ZMod.card] at hh
    have : (𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * c) =
        c * ((N : ℝ)⁻¹ * ∑ y, a y * J (y + h)) := by
      rw [E_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [a]; ring
    rw [this]
    nlinarith [Real.exp_pos (-p)]

end MultilinearJumps

end
