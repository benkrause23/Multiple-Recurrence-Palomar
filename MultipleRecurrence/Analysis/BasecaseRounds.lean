module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Field.GeomSum

/-! # Summing the rounds of the stopping estimate
Summation of the per-round inequalities in the proof of Lemma `basecase`. -/

@[expose] public section


universe u

namespace MultilinearJumps

namespace BasecaseRounds

private lemma telescope (R : ℕ) (i φ : ℕ → ℝ) (S : ℕ → ℝ) {η : ℝ}
    (h : ∀ r < R, i r ≤ i (r + 1) + η * φ r + 2 * S r) :
    ∀ k ≤ R, i 0 ≤ i k + η * ∑ r ∈ Finset.range k, φ r + 2 * ∑ r ∈ Finset.range k, S r := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have := ih (by omega)
    have := h k (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

private lemma phi_bound (R : ℕ) (φ : ℕ → ℝ) {γ : ℝ} (hφ0 : φ 0 ≤ 1)
    (hγ1 : γ ≤ 1)
    (h : ∀ r < R, φ (r + 1) ≤ (1 - γ) * φ r) :
    ∀ k ≤ R, φ k ≤ (1 - γ) ^ k := by
  intro k
  induction k with
  | zero => intro _; simpa using hφ0
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := h k (by omega)
    calc φ (k + 1) ≤ (1 - γ) * φ k := h2
      _ ≤ (1 - γ) * (1 - γ) ^ k := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (1 - γ) ^ (k + 1) := by ring

private lemma geom_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (R : ℕ) :
    ∑ r ∈ Finset.range R, (1 - γ) ^ r ≤ 1 / γ := by
  have h := mul_neg_geom_sum (1 - γ) R
  have hp : 0 ≤ (1 - γ) ^ R := pow_nonneg (by linarith) _
  rw [le_div_iff₀ hγ0]
  have : (1 - (1 - γ)) = γ := by ring
  rw [this] at h
  nlinarith

end BasecaseRounds

/-- Summing the round inequalities of the stopping estimate (proof of Lemma `basecase`). -/
theorem basecase_rounds_sum {G : Type u} [Fintype G] (R : ℕ) (i φ : ℕ → ℝ)
    (σ Λ : ℕ → G → ℝ) (G₁ : G → ℝ) {η γ p c : ℝ}
    (hη : 0 ≤ η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 1 ≤ c)
    (hφ : ∀ r, 0 ≤ φ r) (hφ0 : φ 0 ≤ 1) (hG₁ : ∀ y, 0 ≤ G₁ y)
    (hσ : ∀ r y, 0 ≤ σ r y) (hΛ : ∀ r y, 0 ≤ Λ r y)
    (hstepI : ∀ r < R, i r ≤ i (r + 1) + η * φ r + 2 * ∑ y, G₁ y * σ r y)
    (hstepP : ∀ r < R, φ (r + 1) ≤ (1 - γ) * φ r)
    (hstepL : ∀ r < R, ∀ y, σ r y + Λ (r + 1) y ≤ c * Λ r y)
    (hfinal : i R ≤ Real.exp p * φ R) :
    i 0 ≤ Real.exp p * (1 - γ) ^ R + η / γ + 2 * ((R + 1) * c ^ R) * ∑ y, G₁ y * Λ 0 y := by
  have _ := hφ
  have hc0 : 0 < c := by linarith
  have hT := BasecaseRounds.telescope R i φ (fun r => ∑ y, G₁ y * σ r y) hstepI R le_rfl
  have hφb := BasecaseRounds.phi_bound R φ hφ0 hγ1 hstepP
  -- Λ bound
  have hΛb : ∀ k ≤ R, ∀ y, Λ k y ≤ c ^ k * Λ 0 y := by
    intro k
    induction k with
    | zero => intro _ y; simp
    | succ k ih =>
      intro hk y
      have h1 := ih (by omega) y
      have h2 := hstepL k (by omega) y
      have h3 := hσ k y
      calc Λ (k + 1) y ≤ c * Λ k y := by linarith
        _ ≤ c * (c ^ k * Λ 0 y) := mul_le_mul_of_nonneg_left h1 hc0.le
        _ = c ^ (k + 1) * Λ 0 y := by ring
  have hσb : ∀ r < R, ∀ y, σ r y ≤ c ^ R * Λ 0 y := by
    intro r hr y
    have h1 := hΛb r hr.le y
    have h2 := hstepL r hr y
    have h3 := hΛ (r + 1) y
    have h4 : c ^ (r + 1) ≤ c ^ R := pow_le_pow_right₀ hc hr
    have h5 := hΛ 0 y
    calc σ r y ≤ c * Λ r y := by linarith
      _ ≤ c * (c ^ r * Λ 0 y) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = c ^ (r + 1) * Λ 0 y := by ring
      _ ≤ c ^ R * Λ 0 y := mul_le_mul_of_nonneg_right h4 h5
  set T := ∑ y, G₁ y * Λ 0 y with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun y _ => mul_nonneg (hG₁ y) (hΛ 0 y)
  have hSb : ∀ r < R, ∑ y, G₁ y * σ r y ≤ c ^ R * T := by
    intro r hr
    rw [hTdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    calc G₁ y * σ r y ≤ G₁ y * (c ^ R * Λ 0 y) :=
          mul_le_mul_of_nonneg_left (hσb r hr y) (hG₁ y)
      _ = c ^ R * (G₁ y * Λ 0 y) := by ring
  have hSsum : ∑ r ∈ Finset.range R, ∑ y, G₁ y * σ r y ≤ R * (c ^ R * T) := by
    calc _ ≤ ∑ r ∈ Finset.range R, (c ^ R * T) :=
          Finset.sum_le_sum fun r hr => hSb r (Finset.mem_range.mp hr)
      _ = R * (c ^ R * T) := by simp
  have hφsum : ∑ r ∈ Finset.range R, φ r ≤ ∑ r ∈ Finset.range R, (1 - γ) ^ r :=
    Finset.sum_le_sum fun r hr => hφb r (Finset.mem_range.mp hr).le
  have hgeom := BasecaseRounds.geom_bound hγ0 hγ1 R
  have hfin : i R ≤ Real.exp p * (1 - γ) ^ R :=
    hfinal.trans (mul_le_mul_of_nonneg_left (hφb R le_rfl) (Real.exp_pos p).le)
  have hηs : η * ∑ r ∈ Finset.range R, φ r ≤ η / γ := by
    calc _ ≤ η * (1 / γ) := mul_le_mul_of_nonneg_left (hφsum.trans hgeom) hη
      _ = η / γ := by ring
  have hcT : 0 ≤ c ^ R * T := mul_nonneg (pow_nonneg hc0.le _) hT0
  have : 2 * ((R + 1) * c ^ R) * T = 2 * (R * (c ^ R * T)) + 2 * (c ^ R * T) := by ring
  nlinarith

end MultilinearJumps

end
