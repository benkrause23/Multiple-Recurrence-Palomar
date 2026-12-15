module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MultipleRecurrence.Analysis.ConcentrationDrop

/-! # Removing concentrations
One removal step drops the potential by at least twice the child potential created, and the
coefficients of all removals sum to at most `Φ_B / (2 κ^{2θ})`, bounding the total error. -/

@[expose] public section

namespace MultilinearJumps

namespace RemovalSteps

lemma rpow_identity {θ u u₁ v b : ℝ} (hu : 0 < u) (hu₁ : 0 < u₁) (hv : 0 < v) (hb : 0 < b) :
    θ * b * (u₁ / u) ^ (1 - θ) * (u₁ * v) ^ θ = (θ * (b * u₁) * u ^ (θ - 1)) * v ^ θ := by
  rw [Real.mul_rpow hu₁.le hv.le, Real.div_rpow hu₁.le hu.le,
    show u ^ (θ - 1) = (u ^ (1 - θ))⁻¹ by rw [← Real.rpow_neg hu.le]; congr 1; ring]
  have h : u₁ ^ (1 - θ) * u₁ ^ θ = u₁ := by
    rw [← Real.rpow_add hu₁]; simp
  have hp : 0 < u ^ (1 - θ) := Real.rpow_pos_of_pos hu _
  field_simp
  linear_combination θ * h

lemma telescope_drop (n : ℕ) (Φ b x : ℕ → ℝ)
    (hdrop : ∀ k < n, Φ (k + 1) + 2 * (b k * x k) ≤ Φ k) :
    ∀ m ≤ n, 2 * ∑ k ∈ Finset.range m, b k * x k + Φ m ≤ Φ 0 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have := ih (by omega)
    have h2 := hdrop m (by omega)
    rw [Finset.sum_range_succ]
    linarith

end RemovalSteps

theorem removal_step_potential_drop {θ K u u₁ v b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hK : 2 < θ * K ^ (1 - θ)) (hK1 : 1 ≤ K) (hu : 0 < u) (hu₁ : K * u < u₁) (hv : 0 < v)
    (hb : 0 < b) (hbu : b * u₁ ≤ u) :
    ((u - b * u₁) * v) ^ θ + 2 * (b * (u₁ * v) ^ θ) ≤ (u * v) ^ θ := by
  have hu₁0 : 0 < u₁ := lt_of_le_of_lt (by positivity) hu₁
  have h1 := rpow_sub_rpow_ge_tangent hθ0 hθ1 hu (x := b * u₁) (by positivity) hbu
  have h2 := concentration_potential_drop hθ0 hθ1 hK hK1 hu hu₁ hv hb
  rw [RemovalSteps.rpow_identity hu hu₁0 hv hb] at h2
  have hvθ : 0 < v ^ θ := Real.rpow_pos_of_pos hv _
  have h3 := mul_le_mul_of_nonneg_right h1 hvθ.le
  rw [Real.mul_rpow hu.le hv.le, Real.mul_rpow (by linarith) hv.le]
  nlinarith

/-- Target 1b: bookkeeping over a finite sequence of removals. `κθ = κ^(2θ)`, `E = e^b`. -/
theorem removal_bookkeeping (n : ℕ) (Φ b x err : ℕ → ℝ) {κθ C₀ E ζ η c₃ : ℝ}
    (hκθ : 0 < κθ) (hΦ : ∀ k ≤ n, 0 ≤ Φ k) (hb : ∀ k < n, 0 ≤ b k)
    (hx : ∀ k < n, κθ ≤ x k)
    (hdrop : ∀ k < n, Φ (k + 1) + 2 * (b k * x k) ≤ Φ k)
    (herr : ∀ k < n, err k ≤ C₀ * (b k * (E * ζ)))
    (hC₀ : 0 ≤ C₀) (hE : 0 ≤ E * ζ) (hη : 0 ≤ η) (hc₃ : 0 ≤ c₃) (hCc : C₀ * c₃ ≤ 1 / 5)
    (hsmall : E * ζ / κθ ≤ c₃ * η) :
    ∑ k ∈ Finset.range n, b k ≤ Φ 0 / (2 * κθ) ∧
    2 * ∑ k ∈ Finset.range n, b k * x k + Φ n ≤ Φ 0 ∧
    ∑ k ∈ Finset.range n, err k ≤ η * Φ 0 / 10 := by
  have h2 := RemovalSteps.telescope_drop n Φ b x hdrop n le_rfl
  have hΦn := hΦ n le_rfl
  have hΦ0 := hΦ 0 (Nat.zero_le _)
  have hsum : κθ * ∑ k ∈ Finset.range n, b k ≤ ∑ k ∈ Finset.range n, b k * x k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    nlinarith [hb k hk', hx k hk']
  have h1 : ∑ k ∈ Finset.range n, b k ≤ Φ 0 / (2 * κθ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨h1, h2, ?_⟩
  have herrsum : ∑ k ∈ Finset.range n, err k ≤ C₀ * (E * ζ) * ∑ k ∈ Finset.range n, b k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := herr k (Finset.mem_range.1 hk)
    linarith
  have hEz : E * ζ ≤ c₃ * η * κθ := by
    rwa [div_le_iff₀ hκθ] at hsmall
  have _ := hc₃
  have hB : 0 ≤ ∑ k ∈ Finset.range n, b k :=
    Finset.sum_nonneg fun k hk => hb k (Finset.mem_range.1 hk)
  have h3 : C₀ * (E * ζ) * ∑ k ∈ Finset.range n, b k ≤ C₀ * (E * ζ) * (Φ 0 / (2 * κθ)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : C₀ * (E * ζ) * (Φ 0 / (2 * κθ)) ≤ C₀ * (c₃ * η * κθ) * (Φ 0 / (2 * κθ)) := by
    have : 0 ≤ Φ 0 / (2 * κθ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEz hC₀) this
  have h5 : C₀ * (c₃ * η * κθ) * (Φ 0 / (2 * κθ)) = (C₀ * c₃) * (η * Φ 0) / 2 := by
    field_simp
  have h6 : (C₀ * c₃) * (η * Φ 0) / 2 ≤ η * Φ 0 / 10 := by
    have : 0 ≤ η * Φ 0 := by positivity
    nlinarith
  linarith

end MultilinearJumps

end
