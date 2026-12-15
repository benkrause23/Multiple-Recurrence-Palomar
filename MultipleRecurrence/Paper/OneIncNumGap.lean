module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1: numerical consequences of (gap)
(C15) With `X = 2 + p + ε⁻¹`, a single exponent `C₁ = 3 * D + D' + 8` makes all five numerical
inequalities follow from `e^{-p'} X^{C₁} ≤ ε`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

namespace OneIncNum

/-- The generic step: `100 W ≤ X^N` and `e^{-p'} X^N ≤ ε` give `e^{-p'} W ≤ ε / 100`. -/
private lemma gen_step {E X W ε : ℝ} {N : ℕ} (hE : 0 ≤ E) (hW : 100 * W ≤ X ^ N)
    (hH : E * X ^ N ≤ ε) : E * W ≤ ε / 100 := by
  have := mul_le_mul_of_nonneg_left hW hE
  linarith

end OneIncNum

open OneIncNum in
/-- (C15) the numerical consequences of (gap): one exponent `C₁` for all of them.
`Q₀` is a polynomial dominating `log R`: `X^(D+1) ≤ Q₀ ≤ X^D'`. -/
theorem gap_consequences (D D' : ℕ) : ∃ C₁ : ℝ, ∀ (p p' ε Q₀ R Tp1 : ℝ), 0 < ε → ε < 1 / 2 →
    4 ≤ 2 * p' → 2 * p' ≤ p → Real.exp (-p') * (2 + p + ε⁻¹) ^ C₁ ≤ ε →
    (2 + p + ε⁻¹) ^ (D + 1) ≤ Q₀ → Q₀ ≤ (2 + p + ε⁻¹) ^ D' → 1 ≤ R → R ≤ (2 + p + ε⁻¹) ^ D →
    1 ≤ Tp1 → Tp1 ≤ (2 + p + ε⁻¹) ^ D →
      Real.exp (-p') * (1 + Q₀ / Real.log 2) ≤ ε / 100 ∧
      8 * Real.exp (-p') * (⌈Tp1 / (ε / 100)⌉₊ : ℝ) * R * Tp1 ≤ ε / 100 ∧
      Real.exp (p' - p) * Tp1 ≤ ε / 100 ∧ Real.exp (-p') ≤ 1 / R ∧ R ≤ Real.exp Q₀ := by
  refine ⟨((3 * D + D' + 8 : ℕ) : ℝ), fun p p' ε Q₀ R Tp1 hε hε2 hp' hpp' hH hQ1 hQ2 hR1 hR2 hT1
    hT2 => ?_⟩
  set X : ℝ := 2 + p + ε⁻¹ with hXdef
  rw [Real.rpow_natCast] at hH
  have hεinv : 2 < ε⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hε]; linarith
  have hX8 : 8 ≤ X := by rw [hXdef]; linarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hE : 0 ≤ Real.exp (-p') := (Real.exp_pos _).le
  have hXk : ∀ k l : ℕ, k ≤ l → X ^ k ≤ X ^ l := fun k l h => pow_le_pow_right₀ hX1 h
  have hXc : ∀ (c : ℝ) (k : ℕ), c ≤ 8 ^ k → c ≤ X ^ k := fun c k h =>
    h.trans (pow_le_pow_left₀ (by norm_num) hX8 k)
  have hεX : ε⁻¹ ≤ X := by rw [hXdef]; linarith
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hQpos : 0 < Q₀ := lt_of_lt_of_le (by positivity) hQ1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine gen_step hE ?_ hH
    have h1 : Q₀ / Real.log 2 ≤ 2 * Q₀ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : (300 : ℝ) ≤ X ^ 5 := hXc 300 5 (by norm_num)
    have h3 : X ^ D' ≤ X ^ D' := le_rfl
    calc 100 * (1 + Q₀ / Real.log 2) ≤ 100 + 200 * X ^ D' := by nlinarith
      _ ≤ 300 * X ^ D' := by nlinarith [one_le_pow₀ (M₀ := ℝ) hX1 (n := D')]
      _ ≤ X ^ 5 * X ^ D' := by gcongr
      _ = X ^ (5 + D') := (pow_add _ _ _).symm
      _ ≤ X ^ (3 * D + D' + 8) := hXk _ _ (by omega)
  · have hT0 : 0 ≤ Tp1 := by linarith
    have hc : (⌈Tp1 / (ε / 100)⌉₊ : ℝ) ≤ 101 * Tp1 * X := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ Tp1 / (ε / 100) by positivity)
      have h2 : Tp1 / (ε / 100) = 100 * (Tp1 * ε⁻¹) := by field_simp
      have h3 : 1 ≤ Tp1 * ε⁻¹ := by nlinarith
      have h4 : Tp1 * ε⁻¹ ≤ Tp1 * X := by gcongr
      nlinarith
    have hR0 : 0 ≤ R := by linarith
    have hXD : 0 ≤ X ^ D := by positivity
    have e1 : 8 * Real.exp (-p') * (⌈Tp1 / (ε / 100)⌉₊ : ℝ) * R * Tp1 =
        Real.exp (-p') * (8 * (⌈Tp1 / (ε / 100)⌉₊ : ℝ) * R * Tp1) := by ring
    rw [e1]
    refine gen_step hE ?_ hH
    have h2 : (80800 : ℝ) ≤ X ^ 7 := hXc 80800 7 (by norm_num)
    have hW : 8 * (⌈Tp1 / (ε / 100)⌉₊ : ℝ) * R * Tp1 ≤ 808 * (X ^ D * X ^ D * X ^ D * X) := by
      have hcn : (0 : ℝ) ≤ (⌈Tp1 / (ε / 100)⌉₊ : ℝ) := Nat.cast_nonneg _
      calc 8 * (⌈Tp1 / (ε / 100)⌉₊ : ℝ) * R * Tp1
          ≤ 8 * (101 * Tp1 * X) * X ^ D * X ^ D := by gcongr
        _ ≤ 8 * (101 * X ^ D * X) * X ^ D * X ^ D := by gcongr
        _ = 808 * (X ^ D * X ^ D * X ^ D * X) := by ring
    calc 100 * (8 * (⌈Tp1 / (ε / 100)⌉₊ : ℝ) * R * Tp1)
        ≤ 100 * (808 * (X ^ D * X ^ D * X ^ D * X)) := by gcongr
      _ = 80800 * X ^ (3 * D + 1) := by
          have : X ^ D * X ^ D * X ^ D * X = X ^ (3 * D + 1) := by
            rw [show 3 * D + 1 = D + D + D + 1 by ring, pow_succ, pow_add, pow_add]
          rw [← this]; ring
      _ ≤ X ^ 7 * X ^ (3 * D + 1) := by gcongr
      _ = X ^ (7 + (3 * D + 1)) := (pow_add _ _ _).symm
      _ ≤ X ^ (3 * D + D' + 8) := hXk _ _ (by omega)
  · have h1 : Real.exp (p' - p) ≤ Real.exp (-p') := Real.exp_le_exp.2 (by linarith)
    have hT0 : 0 ≤ Tp1 := by linarith
    refine le_trans (mul_le_mul_of_nonneg_right h1 hT0) ?_
    refine gen_step hE ?_ hH
    have h2 : (100 : ℝ) ≤ X ^ 3 := hXc 100 3 (by norm_num)
    calc 100 * Tp1 ≤ X ^ 3 * X ^ D := by gcongr
      _ = X ^ (3 + D) := (pow_add _ _ _).symm
      _ ≤ X ^ (3 * D + D' + 8) := hXk _ _ (by omega)
  · have hR0 : 0 < R := by linarith
    rw [le_div_iff₀ hR0]
    have h1 : Real.exp (-p') * R ≤ Real.exp (-p') * X ^ (3 * D + D' + 8) := by
      gcongr
      exact hR2.trans (hXk _ _ (by omega))
    linarith
  · have h1 : R ≤ Q₀ := by
      calc R ≤ X ^ D := hR2
        _ ≤ X ^ (D + 1) := hXk _ _ (by omega)
        _ ≤ Q₀ := hQ1
    have := Real.add_one_le_exp Q₀
    linarith

end MultilinearJumps

end
