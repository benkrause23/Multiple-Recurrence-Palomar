module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Edge masses of the pruning stage
Attaching `(x, n)` to each positive record preserves its mass, keeps the mass at each
`(x, n, τ)` below `D 𝔞`, and the label and site reference masses sum to `2m`. -/

@[expose] public section

namespace MultilinearJumps

theorem edge_mass_properties {m : ℕ} (b : Fin m → ℤ) (Ω : Fin m → Type)
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (q : ℕ) [NeZero q]
    (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y)
    (hh1 : ∀ i y, ∑ u, h i u y = 1)
    (R : Type) [Fintype R] (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    {D : ℝ} (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n)) :
    let 𝔞 : ZMod q → ZMod q → ((i : Fin m) → Ω i) → ℝ := fun x n τ ↦
      (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n)
    let ν : ((i : Fin m) → Ω i) → ℝ := fun τ ↦ ∑ x, ∑ n, 𝔞 x n τ
    let πt : R → ZMod q → ZMod q → ℝ := fun e x n ↦ π e * 𝔞 x n (T e) / ν (T e)
    (∀ e, ∑ x, ∑ n, πt e x n = π e) ∧
    (∀ x n τ, ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), πt e x n ≤ D * 𝔞 x n τ) ∧
    (∑ i, ∑ u, (q : ℝ)⁻¹ * ∑ y : ZMod q, h i u y +
      ∑ i, ∑ y : ZMod q, ∑ u, (q : ℝ)⁻¹ * h i u y = 2 * m) := by
  intro 𝔞 ν πt
  have h𝔞 : ∀ x n τ, 0 ≤ 𝔞 x n τ := fun x n τ => by
    simp only [𝔞]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hh0 _ _ _)
  have hν : ∀ τ, 0 ≤ ν τ := fun τ =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun n _ => h𝔞 x n τ
  have hπD' : ∀ τ, ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤ D * ν τ := hπD
  refine ⟨?_, ?_, ?_⟩
  · intro e
    by_cases h0 : ν (T e) = 0
    · have hle := hπD' (T e)
      rw [h0, mul_zero] at hle
      have hz : ∑ e' ∈ Finset.univ.filter (fun e' ↦ T e' = T e), π e' = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun e' _ => hπ0 e')
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => hπ0 e')).1 hz e
        (by simp)
      have hs : ∑ x, ∑ n, πt e x n = 0 := by
        simp [πt, h0]
      rw [hs, this]
    · have : ∑ x, ∑ n, πt e x n = π e * (∑ x, ∑ n, 𝔞 x n (T e)) / ν (T e) := by
        simp only [πt, Finset.mul_sum, Finset.sum_div]
      rw [this]
      change π e * ν (T e) / ν (T e) = π e
      field_simp
  · intro x n τ
    have hsum : ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), πt e x n
        = (∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e) * 𝔞 x n τ / ν τ := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun e he => ?_
      have : T e = τ := (Finset.mem_filter.1 he).2
      simp only [πt, this]
    rw [hsum]
    rcases (hν τ).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; exact mul_nonneg hD (h𝔞 x n τ)
    · rw [div_le_iff₀ hpos]
      calc _ ≤ (D * ν τ) * 𝔞 x n τ := mul_le_mul_of_nonneg_right (hπD' τ) (h𝔞 x n τ)
        _ = _ := by ring
  · have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have h1 : ∀ i, ∑ y : ZMod q, ∑ u, (q : ℝ)⁻¹ * h i u y = 1 := by
      intro i
      simp only [← Finset.mul_sum, hh1]
      simp [ZMod.card, hq]
    have h2 : ∀ i, ∑ u, (q : ℝ)⁻¹ * ∑ y : ZMod q, h i u y = 1 := by
      intro i
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact h1 i
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp; ring

end MultilinearJumps

end
