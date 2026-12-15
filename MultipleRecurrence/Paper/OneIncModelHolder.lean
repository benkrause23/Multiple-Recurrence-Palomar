module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Lemma 4.1, Step 3: Hölder's inequality for finitely many factors
A discrete Hölder inequality with a finite family of exponents whose reciprocals sum to at most
one, against a measure of total mass at most one. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

namespace OneIncModel

/-- Hölder's inequality for a finite family, against a sub-probability weight. -/
theorem holder_fam {κ ι : Type*} (T : Finset κ) (μ : κ → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (hμ1 : ∑ k ∈ T, μ k ≤ 1) (s : Finset ι) (f : ι → κ → ℝ) (hf : ∀ l k, 0 ≤ f l k)
    (p : ι → ℝ) (hp : ∀ l ∈ s, 1 ≤ p l) (hsum : ∑ l ∈ s, (p l)⁻¹ ≤ 1) :
    ∑ k ∈ T, μ k * ∏ l ∈ s, f l k ≤ ∏ l ∈ s, (∑ k ∈ T, μ k * f l k ^ p l) ^ (p l)⁻¹ := by
  classical
  have hp0 : ∀ l ∈ s, 0 < p l := fun l hl => lt_of_lt_of_le one_pos (hp l hl)
  set N : ι → ℝ := fun l => (∑ k ∈ T, μ k * f l k ^ p l) ^ (p l)⁻¹ with hN
  have hS0 : ∀ l, 0 ≤ ∑ k ∈ T, μ k * f l k ^ p l := fun l =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hμ k) (Real.rpow_nonneg (hf l k) _)
  have hN0 : ∀ l, 0 ≤ N l := fun l => Real.rpow_nonneg (hS0 l) _
  have hRHS0 : 0 ≤ ∏ l ∈ s, N l := Finset.prod_nonneg fun l _ => hN0 l
  by_cases hz : ∃ l ∈ s, N l = 0
  · obtain ⟨l, hl, hl0⟩ := hz
    have hS : ∑ k ∈ T, μ k * f l k ^ p l = 0 := by
      have := (Real.rpow_eq_zero (hS0 l) (inv_ne_zero (hp0 l hl).ne')).1 hl0
      exact this
    have hk : ∀ k ∈ T, μ k * f l k ^ p l = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hμ k) (Real.rpow_nonneg (hf l k) _)).1 hS
    have : ∑ k ∈ T, μ k * ∏ l ∈ s, f l k = 0 := by
      refine Finset.sum_eq_zero fun k hkT => ?_
      have h1 := hk k hkT
      rcases mul_eq_zero.1 h1 with h | h
      · rw [h, zero_mul]
      · have : f l k = 0 := by
          rcases (Real.rpow_eq_zero (hf l k) (hp0 l hl).ne').1 h with h'
          exact h'
        rw [Finset.prod_eq_zero hl this, mul_zero]
    rw [this]; exact hRHS0
  · simp only [not_exists, not_and] at hz
    have hNpos : ∀ l ∈ s, 0 < N l := fun l hl => lt_of_le_of_ne (hN0 l) (Ne.symm (hz l hl))
    set S : ℝ := ∑ l ∈ s, (p l)⁻¹ with hSdef
    have hS0' : 0 ≤ S := Finset.sum_nonneg fun l hl => inv_nonneg.2 (hp0 l hl).le
    -- the weighted AM-GM, pointwise
    have hamgm : ∀ k, ∏ l ∈ s, (f l k / N l) ≤
        (1 - S) + ∑ l ∈ s, (p l)⁻¹ * (f l k / N l) ^ p l := by
      intro k
      let w' : Option ι → ℝ := fun o => o.elim (1 - S) (fun l => (p l)⁻¹)
      let z' : Option ι → ℝ := fun o => o.elim 1 (fun l => (f l k / N l) ^ p l)
      have hw'0 : ∀ o ∈ Finset.insertNone s, 0 ≤ w' o := by
        intro o ho
        cases o with
        | none => change (0 : ℝ) ≤ 1 - S; linarith
        | some l => exact inv_nonneg.2 (hp0 l (by simpa using ho)).le
      have hw'1 : ∑ o ∈ Finset.insertNone s, w' o = 1 := by
        rw [Finset.sum_insertNone]
        change (1 - S) + ∑ l ∈ s, (p l)⁻¹ = 1
        rw [← hSdef]; ring
      have hz'0 : ∀ o ∈ Finset.insertNone s, 0 ≤ z' o := by
        intro o ho
        cases o with
        | none => simp [z']
        | some l =>
          exact Real.rpow_nonneg (div_nonneg (hf l k) (hN0 l)) _
      have := Real.geom_mean_le_arith_mean_weighted (Finset.insertNone s) w' z' hw'0 hw'1 hz'0
      rw [Finset.prod_insertNone, Finset.sum_insertNone] at this
      simp only [w', z', Option.elim, Real.one_rpow, one_mul] at this
      calc ∏ l ∈ s, (f l k / N l)
          = ∏ l ∈ s, ((f l k / N l) ^ p l) ^ (p l)⁻¹ := by
            refine Finset.prod_congr rfl fun l hl => ?_
            rw [← Real.rpow_mul (div_nonneg (hf l k) (hN0 l)), mul_inv_cancel₀ (hp0 l hl).ne',
              Real.rpow_one]
        _ ≤ _ := by rw [mul_one] at this; exact this
    have hnorm : ∀ l ∈ s, ∑ k ∈ T, μ k * (f l k / N l) ^ p l = 1 := by
      intro l hl
      have h1 : N l ^ p l = ∑ k ∈ T, μ k * f l k ^ p l := by
        rw [hN]; simp only
        rw [← Real.rpow_mul (hS0 l), inv_mul_cancel₀ (hp0 l hl).ne', Real.rpow_one]
      have h2 : 0 < N l ^ p l := Real.rpow_pos_of_pos (hNpos l hl) _
      have : ∀ k, μ k * (f l k / N l) ^ p l = μ k * f l k ^ p l / N l ^ p l := fun k => by
        rw [Real.div_rpow (hf l k) (hN0 l)]; ring
      simp only [this]
      rw [← Finset.sum_div, ← h1, div_self h2.ne']
    have hmain : ∑ k ∈ T, μ k * ∏ l ∈ s, (f l k / N l) ≤ 1 := by
      calc ∑ k ∈ T, μ k * ∏ l ∈ s, (f l k / N l)
          ≤ ∑ k ∈ T, μ k * ((1 - S) + ∑ l ∈ s, (p l)⁻¹ * (f l k / N l) ^ p l) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hamgm k) (hμ k)
        _ = (1 - S) * ∑ k ∈ T, μ k + ∑ l ∈ s, (p l)⁻¹ * ∑ k ∈ T, μ k * (f l k / N l) ^ p l := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun k _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
        _ = (1 - S) * ∑ k ∈ T, μ k + S := by
            congr 1
            rw [hSdef]
            exact Finset.sum_congr rfl fun l hl => by rw [hnorm l hl, mul_one]
        _ ≤ (1 - S) * 1 + S := by
            have : 0 ≤ 1 - S := by linarith
            gcongr
        _ = 1 := by ring
    have hPpos : 0 < ∏ l ∈ s, N l := Finset.prod_pos hNpos
    calc ∑ k ∈ T, μ k * ∏ l ∈ s, f l k
        = (∏ l ∈ s, N l) * ∑ k ∈ T, μ k * ∏ l ∈ s, (f l k / N l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have : ∏ l ∈ s, f l k = (∏ l ∈ s, N l) * ∏ l ∈ s, (f l k / N l) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun l hl => by field_simp [(hNpos l hl).ne']
          rw [this]; ring
      _ ≤ (∏ l ∈ s, N l) * 1 := by gcongr
      _ = _ := mul_one _

/-- Hölder for one function and a product of several others. -/
theorem holder_two {κ ι : Type*} (T : Finset κ) (μ : κ → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (hμ1 : ∑ k ∈ T, μ k ≤ 1) (E : κ → ℝ) (hE : ∀ k, 0 ≤ E k) (S : Finset ι) (H : ι → κ → ℝ)
    (hH : ∀ j k, 0 ≤ H j k) {u q : ℝ} (hu : 1 ≤ u) (hq : 1 ≤ q)
    (hsum : u⁻¹ + S.card * q⁻¹ ≤ 1) :
    ∑ k ∈ T, μ k * (E k * ∏ j ∈ S, H j k) ≤
      (∑ k ∈ T, μ k * E k ^ u) ^ u⁻¹ * ∏ j ∈ S, (∑ k ∈ T, μ k * H j k ^ q) ^ q⁻¹ := by
  classical
  have := holder_fam T μ hμ hμ1 (Finset.insertNone S)
    (fun o k => o.elim (E k) (fun j => H j k)) (fun o k => by cases o <;> simp [hE, hH])
    (fun o => o.elim u (fun _ => q)) (fun o ho => by cases o <;> simp [hu, hq]) (by
      rw [Finset.sum_insertNone]
      simpa using hsum)
  simp only [Finset.prod_insertNone, Option.elim] at this
  exact this

end OneIncModel

end MultilinearJumps

end
