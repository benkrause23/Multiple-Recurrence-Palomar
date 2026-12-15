module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! # Site sampling probabilities
The conditional probability of generating `(x,n,T)` at a marked site, and the escape probability
of a sampled vector from a proper subspace. -/

@[expose] public section

namespace MultilinearJumps

universe u v

theorem site_generation_probability {m : ℕ} (b : Fin m → ℤ) (Ω : Fin m → Type) (q : ℕ) [NeZero q]
    (h : (i : Fin m) → Ω i → ZMod q → ℝ) (i : Fin m) (τ : (a : Fin m) → Ω a) (x n : ZMod q)
    (hpos : 0 < h i (τ i) (x + (b i : ZMod q) * n)) :
    (q : ℝ)⁻¹ * ∏ a ∈ Finset.univ.erase i, h a (τ a) (x + (b a : ZMod q) * n) =
      ((q : ℝ)⁻¹ ^ 2 * ∏ a, h a (τ a) (x + (b a : ZMod q) * n)) /
        ((q : ℝ)⁻¹ * h i (τ i) (x + (b i : ZMod q) * n)) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun a => h a (τ a) (x + (b a : ZMod q) * n))
    (Finset.mem_univ i)]
  have hq : (q : ℝ) ≠ 0 := by
    have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    exact this
  have := hpos.ne'
  field_simp

set_option linter.unusedDecidableInType false in
open Classical in
theorem escape_probability_ge {E : Type u} {V : Type v} [AddCommGroup V] [Module ℝ V]
    [DecidableEq V] (s : Finset E) (πt : E → ℝ) (hπt : ∀ e ∈ s, 0 ≤ πt e) (basis : E → Finset V)
    {d : ℕ} (hd : 1 ≤ d) (hcard : ∀ e ∈ s, (basis e).card ≤ d) (W : Submodule ℝ V)
    {γ D r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hmass : γ * r ≤ ∑ e ∈ s.filter (fun e ↦ ¬ Submodule.span ℝ (basis e : Set V) ≤ W), πt e) :
    γ / (d * D) ≤
      ∑ e ∈ s, πt e / (D * r) * (((basis e).filter (fun v ↦ v ∉ W)).card / (basis e).card) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hterm : ∀ e ∈ s, ∀ _ : ¬ Submodule.span ℝ (basis e : Set V) ≤ W,
      πt e / (D * r) * (1 / d) ≤
        πt e / (D * r) * ((((basis e).filter (fun v ↦ v ∉ W)).card : ℝ) / (basis e).card) := by
    intro e he hbad
    have hne : ((basis e).filter (fun v ↦ v ∉ W)).Nonempty := by
      by_contra hemp
      apply hbad
      rw [Submodule.span_le]
      intro v hv
      by_contra hvW
      exact hemp ⟨v, Finset.mem_filter.mpr ⟨hv, hvW⟩⟩
    have h1 : (1 : ℝ) ≤ (((basis e).filter (fun v ↦ v ∉ W)).card : ℝ) := by
      exact_mod_cast hne.card_pos
    have hc : (0 : ℝ) < ((basis e).card : ℝ) := by
      have : 0 < (basis e).card :=
        lt_of_lt_of_le hne.card_pos (Finset.card_le_card (Finset.filter_subset _ _))
      exact_mod_cast this
    have hcd : ((basis e).card : ℝ) ≤ d := by exact_mod_cast hcard e he
    have hratio : 1 / (d : ℝ) ≤ (((basis e).filter (fun v ↦ v ∉ W)).card : ℝ) / (basis e).card := by
      rw [div_le_div_iff₀ hd' hc]
      nlinarith
    have hnn : 0 ≤ πt e / (D * r) := div_nonneg (hπt e he) (by positivity)
    exact mul_le_mul_of_nonneg_left hratio hnn
  calc γ / (d * D)
      ≤ ∑ e ∈ s.filter (fun e ↦ ¬ Submodule.span ℝ (basis e : Set V) ≤ W),
          πt e / (D * r) * (1 / d) := by
        have hsum : ∑ e ∈ s.filter (fun e ↦ ¬ Submodule.span ℝ (basis e : Set V) ≤ W),
            πt e / (D * r) * (1 / d) =
            (∑ e ∈ s.filter (fun e ↦ ¬ Submodule.span ℝ (basis e : Set V) ≤ W), πt e) /
              (D * r * d) := by
          rw [eq_div_iff (by positivity), Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          field_simp
        rw [hsum]
        calc γ / (d * D) = (γ * r) / (D * r * d) := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_right hmass (by positivity)
    _ ≤ ∑ e ∈ s.filter (fun e ↦ ¬ Submodule.span ℝ (basis e : Set V) ≤ W),
          πt e / (D * r) * ((((basis e).filter (fun v ↦ v ∉ W)).card : ℝ) / (basis e).card) :=
        Finset.sum_le_sum fun e he =>
          hterm e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro e he _
        have hnn : 0 ≤ πt e / (D * r) := div_nonneg (hπt e he) (by positivity)
        exact mul_nonneg hnn (by positivity)

end MultilinearJumps

end
