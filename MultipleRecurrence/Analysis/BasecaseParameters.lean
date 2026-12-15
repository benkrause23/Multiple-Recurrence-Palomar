module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Parameter arithmetic of the stopping estimate
The numerical bound `(d1)` for the choice of `b`, `η`, `R`, and the pointwise tail bound
`x - min x (e^b) ≤ e^{-βb} x^{1+β}`. -/

@[expose] public section


namespace MultilinearJumps

universe u

theorem basecase_parameters_bound {p β γ B₀ : ℝ} (hp : 1 ≤ p) (hβ : 0 < β) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hB₀ : 1 ≤ B₀) (R : ℕ) (hR : 12 * p / γ ≤ R) :
    Real.exp p * (1 - γ) ^ R + γ * Real.exp (-(10 * p)) / γ +
      2 * B₀ * Real.exp ((1 + β) * p -
        β * (2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p))) ≤
      Real.exp (-(4 * p)) := by
  have hγR : 12 * p ≤ γ * R := by
    have := (div_le_iff₀ hγ0).1 hR
    linarith
  have h1 : (1 - γ) ^ R ≤ Real.exp (-(12 * p)) := by
    calc (1 - γ) ^ R ≤ (Real.exp (-γ)) ^ R := by
          apply pow_le_pow_left₀ (by linarith)
          have := Real.add_one_le_exp (-γ)
          linarith
      _ = Real.exp (-(γ * R)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(12 * p)) := Real.exp_le_exp.2 (by linarith)
  have hA : Real.exp p * (1 - γ) ^ R ≤ Real.exp (-(10 * p)) := by
    calc Real.exp p * (1 - γ) ^ R ≤ Real.exp p * Real.exp (-(12 * p)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (p + -(12 * p)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(10 * p)) := Real.exp_le_exp.2 (by linarith)
  have hB : γ * Real.exp (-(10 * p)) / γ = Real.exp (-(10 * p)) := by
    field_simp
  have hC : 2 * B₀ * Real.exp ((1 + β) * p -
        β * (2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p))) ≤
      Real.exp (-(10 * p)) := by
    have hpos : 0 < 2 * B₀ := by linarith
    have hE : (1 + β) * p -
        β * (2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p)) =
        -Real.log (2 * B₀) + (-(2 * β * p) - 10 * p) := by
      field_simp
      ring
    rw [hE, Real.exp_add, Real.exp_neg, Real.exp_log hpos]
    have : 2 * B₀ * ((2 * B₀)⁻¹ * Real.exp (-(2 * β * p) - 10 * p)) =
        Real.exp (-(2 * β * p) - 10 * p) := by
      field_simp
    rw [this]
    apply Real.exp_le_exp.2
    nlinarith
  have hD : 3 * Real.exp (-(10 * p)) ≤ Real.exp (-(4 * p)) := by
    have : Real.exp (-(4 * p)) = Real.exp (-(10 * p)) * Real.exp (6 * p) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    have h6 := Real.add_one_le_exp (6 * p)
    have := Real.exp_pos (-(10 * p))
    nlinarith
  linarith

theorem tail_le_moment {b β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    x - min x (Real.exp b) ≤ Real.exp (-(β * b)) * x ^ (1 + β) := by
  rcases le_total x (Real.exp b) with h | h
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right h]
    have hE := Real.exp_pos b
    have hxb : 0 < x := lt_of_lt_of_le hE h
    have h1 : 1 ≤ x / Real.exp b := (one_le_div hE).2 h
    have h2 : 1 ≤ (x / Real.exp b) ^ β := Real.one_le_rpow h1 hβ.le
    have h3 : Real.exp (-(β * b)) * x ^ (1 + β) = x * (x / Real.exp b) ^ β := by
      rw [Real.rpow_add hxb, Real.rpow_one, Real.div_rpow hx hE.le,
        ← Real.exp_mul, Real.exp_neg]
      field_simp
    rw [h3]
    nlinarith [Real.exp_pos b]

end MultilinearJumps

end
