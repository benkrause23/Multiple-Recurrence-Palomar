module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.BigOperators.Field

/-! # Escape probability for label requests, and the number of starts
Escape probability of a requested label from a proper subspace, and the choice of the number
of rounds `t` in the formal-site-and-starts step of Theorem 8.1. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u v w

namespace LabelEscape

lemma ratio_ge {a b d : ℕ} (ha : 1 ≤ a) (hb : b ≤ d) (hb0 : 0 < b) :
    (1 : ℝ) / d ≤ (a : ℝ) / b := by
  have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
  have hd : (b : ℝ) ≤ d := by exact_mod_cast hb
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rw [div_le_div_iff₀ (lt_of_lt_of_le hb0' hd) hb0']
  nlinarith

end LabelEscape

set_option linter.unusedDecidableInType false in
open Classical in
theorem label_escape_probability {Y : Type u} [Fintype Y] {E : Type v} {V : Type w}
    [AddCommGroup V] [Module ℝ V] [DecidableEq V] (siteSpan : Y → Submodule ℝ V)
    (basis : Y → Finset V) (hbasis : ∀ y, Submodule.span ℝ (basis y : Set V) = siteSpan y)
    {d : ℕ} (hd : 1 ≤ d) (hcard : ∀ y, (basis y).card ≤ d) (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y)
    (edges : Finset E) (πt : E → ℝ) (hπt : ∀ e ∈ edges, 0 ≤ πt e) (site : E → Y)
    (dir : E → Submodule ℝ V) (hdir : ∀ e ∈ edges, dir e ≤ siteSpan (site e)) {D γ ρ τ : ℝ}
    (hD : 0 < D) (hγ : 0 ≤ γ) (hρτ : τ ≤ ρ)
    (hinc : ∀ y, ∑ e ∈ edges.filter (fun e ↦ site e = y), πt e ≤ D * r y)
    (W : Submodule ℝ V) :
    γ * ρ ≤ ∑ e ∈ edges.filter (fun e ↦ ¬ dir e ≤ W), πt e →
      γ * τ / (d * D) ≤
        ∑ y, r y * (((basis y).filter (fun x ↦ x ∉ W)).card / (basis y).card) := by
  intro h
  set Yb : Finset Y := Finset.univ.filter (fun y ↦ ¬ siteSpan y ≤ W) with hYb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- bad edges lie at bad sites
  have hmaps : ∀ e ∈ edges.filter (fun e ↦ ¬ dir e ≤ W), site e ∈ Yb := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [hYb, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun hle ↦ he.2 (le_trans (hdir e he.1) hle)⟩
  have h1 : ∑ e ∈ edges.filter (fun e ↦ ¬ dir e ≤ W), πt e
      = ∑ y ∈ Yb, ∑ e ∈ (edges.filter (fun e ↦ ¬ dir e ≤ W)).filter (fun e ↦ site e = y), πt e :=
    (Finset.sum_fiberwise_of_maps_to hmaps πt).symm
  have h2 : ∀ y ∈ Yb, ∑ e ∈ (edges.filter (fun e ↦ ¬ dir e ≤ W)).filter (fun e ↦ site e = y), πt e
      ≤ D * r y := by
    intro y _
    refine le_trans ?_ (hinc y)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1.1, he.2⟩
    · intro e he _
      exact hπt e (Finset.mem_filter.1 he).1
  have h3 : ∑ e ∈ edges.filter (fun e ↦ ¬ dir e ≤ W), πt e ≤ D * ∑ y ∈ Yb, r y := by
    rw [h1, Finset.mul_sum]
    exact Finset.sum_le_sum h2
  have h4 : γ * τ ≤ D * ∑ y ∈ Yb, r y := by
    have : γ * τ ≤ γ * ρ := mul_le_mul_of_nonneg_left hρτ hγ
    linarith
  have h5 : ∑ y ∈ Yb, r y / d ≤
      ∑ y, r y * (((basis y).filter (fun x ↦ x ∉ W)).card / (basis y).card) := by
    calc ∑ y ∈ Yb, r y / d
        ≤ ∑ y ∈ Yb, r y * (((basis y).filter (fun x ↦ x ∉ W)).card / (basis y).card) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hy' : ¬ siteSpan y ≤ W := (Finset.mem_filter.1 hy).2
          have hex : ∃ x ∈ basis y, x ∉ W := by
            by_contra hcon
            push Not at hcon
            apply hy'
            rw [← hbasis y]
            exact Submodule.span_le.2 (fun x hx ↦ hcon x hx)
          obtain ⟨x, hx, hxW⟩ := hex
          have ha : 1 ≤ ((basis y).filter (fun x ↦ x ∉ W)).card :=
            Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hxW⟩⟩
          have hb0 : 0 < (basis y).card := Finset.card_pos.2 ⟨x, hx⟩
          have := LabelEscape.ratio_ge ha (hcard y) hb0
          calc r y / d = r y * (1 / d) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this (hr y)
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
          intro y _ _
          exact mul_nonneg (hr y) (by positivity)
  have h6 : γ * τ / (d * D) ≤ ∑ y ∈ Yb, r y / d := by
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) hd0]
    nlinarith
  exact le_trans h6 h5

theorem exists_start_count {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) {p κ τ : ℝ} (hp : 0 ≤ p)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ t : ℕ, 1 ≤ t ∧ 4 * m * Real.exp p * d ^ 2 / (2 ^ t * κ ^ 2 * τ ^ 2) < 1 / 4 ∧
      (t : ℝ) ≤ Real.logb 2 (16 * m * Real.exp p * d ^ 2 / (κ ^ 2 * τ ^ 2)) + 1 := by
  set X : ℝ := 16 * m * Real.exp p * d ^ 2 / (κ ^ 2 * τ ^ 2) with hX
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hep : 1 ≤ Real.exp p := Real.one_le_exp hp
  have hkt : 0 < κ ^ 2 * τ ^ 2 := by positivity
  have hkt1 : κ ^ 2 * τ ^ 2 ≤ 1 := by
    have : κ ^ 2 ≤ 1 := by nlinarith
    have : τ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg κ, sq_nonneg τ]
  have hnum : 16 ≤ 16 * (m : ℝ) * Real.exp p * d ^ 2 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) * Real.exp p := by nlinarith
    have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hX16 : 16 ≤ X := by
    rw [hX, le_div_iff₀ hkt]
    nlinarith
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) (by linarith)
  refine ⟨⌊Real.logb 2 X⌋₊ + 1, by omega, ?_, ?_⟩
  · have hlt : Real.logb 2 X < ((⌊Real.logb 2 X⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hX2 : X < (2 : ℝ) ^ (⌊Real.logb 2 X⌋₊ + 1) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hX0] at hlt
      rwa [← Real.rpow_natCast]
    have hpos : (0 : ℝ) < 2 ^ (⌊Real.logb 2 X⌋₊ + 1) * (κ ^ 2 * τ ^ 2) := by positivity
    have heq : 4 * (m : ℝ) * Real.exp p * d ^ 2 / (2 ^ (⌊Real.logb 2 X⌋₊ + 1) * κ ^ 2 * τ ^ 2)
        = (X / 4) / 2 ^ (⌊Real.logb 2 X⌋₊ + 1) := by
      rw [hX]; field_simp; ring
    rw [heq, div_lt_iff₀ (by positivity)]
    linarith
  · push_cast
    linarith [Nat.floor_le hlog]

end MultilinearJumps

end
