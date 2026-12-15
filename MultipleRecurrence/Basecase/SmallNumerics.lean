module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Basecase.Local

/-! # Numerics of the base-case constants

`Kc_spec` and `c1_le_dropFactor`. -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]

theorem Kc_spec : 2 < CellPair.theta * Kc ^ (1 - CellPair.theta) ∧
    (c0 * Kc) ^ CellPair.theta ≤ 1 / 2 := by
  have hth : CellPair.theta = 1 / 4 := rfl
  have hKc : Kc = 20 := rfl
  have hc0 : c0 = 1 / 400 := rfl
  rw [hth, hKc, hc0]
  have hx4 : ((20 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 20 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hx0 : 0 ≤ (20 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hx2 : 2 < (20 : ℝ) ^ (1 / 4 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 4 hx0 ?_
    rw [hx4]; norm_num
  constructor
  · have : (20 : ℝ) ^ (1 - 1 / 4 : ℝ) = ((20 : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [this]
    nlinarith [pow_lt_pow_left₀ hx2 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)]
  · have h1 : ((1 / 400 : ℝ) * 20) ≤ (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    have h2 : ((1 / 400 : ℝ) * 20) ^ (1 / 4 : ℝ) ≤ (((1 / 2 : ℝ) ^ (4 : ℕ))) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    refine h2.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num

theorem c1_le_dropFactor (par : Par) : c1 * par.ε ^ 2 ≤ dropFactor par / 2 := by
  refine le_of_eq ?_
  have hs : (0 : ℝ) < (1 + Real.sqrt (Kc / c0)) ^ 2 := by positivity
  unfold c1 dropFactor
  rw [par.hc₂, par.hδ]
  field_simp
  ring

end BasecaseSetup
end MultilinearJumps

end
