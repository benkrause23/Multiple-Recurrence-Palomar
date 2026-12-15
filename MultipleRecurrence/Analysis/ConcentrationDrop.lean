module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The tangent inequality for removing concentrations
Concavity of `t ↦ t ^ θ` gives the tangent inequality, and the resulting potential drop
estimate for removing a concentration (Appendix A, `basecase`). -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

theorem rpow_sub_rpow_ge_tangent {θ u x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : 0 < u)
    (hx0 : 0 ≤ x) (hxu : x ≤ u) : θ * x * u ^ (θ - 1) ≤ u ^ θ - (u - x) ^ θ := by
  have _ := hx0
  have hs : (-1 : ℝ) ≤ -(x / u) := by
    have : x / u ≤ 1 := (div_le_one hu).2 hxu
    linarith
  have h := rpow_one_add_le_one_add_mul_self hs hθ0.le hθ1.le
  have h1 : (1 + -(x / u)) = (u - x) / u := by field_simp; ring
  rw [h1, Real.div_rpow (by linarith) hu.le] at h
  have hup : 0 < u ^ θ := Real.rpow_pos_of_pos hu θ
  have h2 : (u - x) ^ θ ≤ u ^ θ * (1 + θ * -(x / u)) := by
    rwa [div_le_iff₀ hup, mul_comm] at h
  have h3 : u ^ θ * (θ * (x / u)) = θ * x * u ^ (θ - 1) := by
    rw [Real.rpow_sub_one hu.ne']
    field_simp
  nlinarith [h2, h3]

theorem concentration_potential_drop {θ K u u₁ v bC : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hK : 2 < θ * K ^ (1 - θ)) (hK1 : 1 ≤ K) (hu : 0 < u) (hu₁ : K * u < u₁) (hv : 0 < v)
    (hbC : 0 < bC) :
    2 * bC * (u₁ * v) ^ θ < θ * bC * (u₁ / u) ^ (1 - θ) * (u₁ * v) ^ θ := by
  have hu₁0 : 0 < u₁ := lt_of_le_of_lt (by positivity) hu₁
  have hKu : K < u₁ / u := by rw [lt_div_iff₀ hu]; linarith
  have hK0 : 0 < K := by linarith
  have h1 : K ^ (1 - θ) < (u₁ / u) ^ (1 - θ) :=
    Real.rpow_lt_rpow hK0.le hKu (by linarith)
  have hp : 0 < bC * (u₁ * v) ^ θ := mul_pos hbC (Real.rpow_pos_of_pos (by positivity) θ)
  have h2 : 2 < θ * (u₁ / u) ^ (1 - θ) := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right h2 hp]

end MultilinearJumps

end
