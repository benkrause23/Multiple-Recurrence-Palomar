module

public import MultipleRecurrence.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Basic

/-! # Almost everywhere convergence from a jump bound

A sequence with finite jump counts at all positive rational heights converges, and a jump
bound `μ {J_λ ≥ k} ≤ C λ⁻¹ k^{-c}` gives finite jump counts almost everywhere. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace Convergence

/-- If `z` is not Cauchy at scale `ε`, then for each `N` there is an admissible pair after `N`. -/
private lemma exists_pair {z : ℕ → ℂ} {ε : ℝ}
    (hz : ∀ N, ∃ a ≥ N, ∃ b ≥ N, ε ≤ dist (z a) (z b)) (hε : 0 < ε) (N : ℕ) :
    ∃ u v : ℕ, N ≤ u ∧ 0 < u ∧ u < v ∧ ε ≤ ‖z v - z u‖ := by
  obtain ⟨a, ha, b, hb, h⟩ := hz (N + 1)
  rcases lt_trichotomy a b with hab | rfl | hab
  · refine ⟨a, b, by omega, by omega, hab, ?_⟩
    rw [dist_eq_norm, ← norm_neg, neg_sub] at h
    exact h
  · simp at h; linarith
  · exact ⟨b, a, by omega, by omega, hab, by rwa [dist_eq_norm] at h⟩

private lemma exists_chain {z : ℕ → ℂ} {ε : ℝ}
    (hz : ∀ N, ∃ a ≥ N, ∃ b ≥ N, ε ≤ dist (z a) (z b)) (hε : 0 < ε) (q : ℝ) (hq : q < ε)
    (k : ℕ) : ∀ N : ℕ, ∃ u v : ℕ → ℕ,
      (∀ j < k, 0 < u j ∧ u j < v j ∧ q < ‖z (v j) - z (u j)‖) ∧
      (∀ j, j + 1 < k → v j ≤ u (j + 1)) ∧ (0 < k → N ≤ u 0) := by
  induction k with
  | zero => intro N; exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp⟩
  | succ k ih =>
    intro N
    obtain ⟨u0, v0, hN, h0, h1, h2⟩ := exists_pair hz hε N
    obtain ⟨u', v', hp, hc, hs⟩ := ih v0
    refine ⟨fun j => Nat.casesOn j u0 (fun i => u' i), fun j => Nat.casesOn j v0 (fun i => v' i),
      ?_, ?_, fun _ => hN⟩
    · intro j hj
      cases j with
      | zero => exact ⟨h0, h1, lt_of_lt_of_le hq h2⟩
      | succ i => exact hp i (by omega)
    · intro j hj
      cases j with
      | zero => exact hs (by omega)
      | succ i => exact hc i (by omega)

private lemma jumpCount_eq_top_of_not_cauchy {z : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ N, ∃ a ≥ N, ∃ b ≥ N, ε ≤ dist (z a) (z b)) {q : ℚ}
    (hqε : (q : ℝ) < ε) : jumpCount q z = ⊤ := by
  rw [ENat.eq_top_iff_forall_ge]
  intro k
  obtain ⟨u, v, hp, hc, -⟩ := exists_chain hz hε q hqε k 0
  unfold jumpCount
  exact le_iSup₂_of_le k ⟨u, v, hp, hc⟩ le_rfl

theorem _root_.MultilinearJumps.exists_tendsto_of_jumpCount_ne_top {z : ℕ → ℂ}
    (h : ∀ q : ℚ, 0 < q → jumpCount q z ≠ ⊤) : ∃ L : ℂ, Tendsto z atTop (𝓝 L) := by
  have hc : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hz : ∀ N, ∃ a ≥ N, ∃ b ≥ N, ε ≤ dist (z a) (z b) := fun N => by
      obtain ⟨a, ha, b, hb, hab⟩ := hcon N
      exact ⟨a, ha, b, hb, hab⟩
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    have hq : (0 : ℚ) < q := by exact_mod_cast hq0
    exact h q hq (jumpCount_eq_top_of_not_cauchy hε hz hqε)
  exact cauchySeq_tendsto_of_complete hc

private lemma jumpCount_anti {a b : ℝ} (hab : a ≤ b) (z : ℕ → ℂ) :
    jumpCount b z ≤ jumpCount a z := by
  unfold jumpCount
  refine iSup₂_le fun k ⟨u, v, hp, hc⟩ => le_iSup₂_of_le k ⟨u, v, fun j hj => ?_, hc⟩ le_rfl
  obtain ⟨h1, h2, h3⟩ := hp j hj
  exact ⟨h1, h2, lt_of_le_of_lt hab h3⟩

/-- Almost surely finite jump count at a fixed positive rational height. -/
private lemma ae_jumpCount_ne_top {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (z : X → ℕ → ℂ) {C c : ℝ} (hc : 0 < c)
    (hjump : ∀ (q : ℚ) (k : ℕ), 0 < q → q ≤ 2 → 1 ≤ k →
      μ {y | (k : ℕ∞) ≤ jumpCount q (z y)} ≤ ENNReal.ofReal (C * (q : ℝ)⁻¹ * (k : ℝ) ^ (-c)))
    (q : ℚ) (hq : 0 < q) : ∀ᵐ y ∂μ, jumpCount q (z y) ≠ ⊤ := by
  set q' : ℚ := min q 2 with hq'
  have hq'0 : 0 < q' := lt_min hq (by norm_num)
  have hq'2 : q' ≤ 2 := min_le_right _ _
  have hmono : ∀ y, jumpCount q (z y) ≤ jumpCount q' (z y) := fun y => by
    have : (q' : ℝ) ≤ q := by exact_mod_cast min_le_left _ _
    exact jumpCount_anti this (z y)
  rw [ae_iff]
  simp only [not_not]
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (C * (q' : ℝ)⁻¹ * (k : ℝ) ^ (-c))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ (-c)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
    have h2 := (h1.const_mul (C * (q' : ℝ)⁻¹))
    rw [mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  have hle : μ {y | jumpCount q (z y) = ⊤} ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine le_trans (measure_mono ?_) (hjump q' k hq'0 hq'2 hk)
    intro y hy
    have : jumpCount q (z y) = ⊤ := hy
    have h2 := hmono y
    rw [this, top_le_iff] at h2
    simp [h2]
  exact nonpos_iff_eq_zero.mp hle

end Convergence

theorem ae_exists_tendsto_of_jump_bound {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (z : X → ℕ → ℂ) {C c : ℝ} (hc : 0 < c)
    (hjump : ∀ (q : ℚ) (k : ℕ), 0 < q → q ≤ 2 → 1 ≤ k →
      μ {y | (k : ℕ∞) ≤ jumpCount q (z y)} ≤ ENNReal.ofReal (C * (q : ℝ)⁻¹ * (k : ℝ) ^ (-c))) :
    ∀ᵐ y ∂μ, ∃ L : ℂ, Tendsto (z y) atTop (𝓝 L) := by
  have h : ∀ᵐ y ∂μ, ∀ q : ℚ, 0 < q → jumpCount q (z y) ≠ ⊤ := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < q
    · filter_upwards [Convergence.ae_jumpCount_ne_top μ z hc hjump q hq] with y hy _ using hy
    · exact Filter.Eventually.of_forall fun y h => absurd h hq
  filter_upwards [h] with y hy
  exact exists_tendsto_of_jumpCount_ne_top hy

end MultilinearJumps

end
