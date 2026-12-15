module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.CyclicApproxNorms
public import MultipleRecurrence.Paper.CyclicApproxMain

/-! # Lemma `cyclicapprox` from Lemma `unboundeddual`
Paper `sources/Multilinear_Jumps_Standalone.tex`, lines 661–681. With `δ = ρ/3` and `a, Q` from
`unboundeddual`, the explicit-parameter statement `CyclicApprox.approx_main` is applied; this file
only checks that the parameters are polynomial in `2 + p + r + ρ⁻¹` for one exponent `C`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace CyclicApprox

lemma exponent_arith {X Qp dinv r : ℝ} {C₁ : ℕ} (hX : 3 ≤ X) (hQp : 0 ≤ Qp)
    (hQ : Qp ≤ (3 * X) ^ C₁) (hd : dinv ≤ 3 * X) (hr0 : 0 ≤ r) (hr : r ≤ X) :
    2 + (Qp + dinv) * r ≤ X ^ (2 * C₁ + 4) := by
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have h3X : 3 * X ≤ X ^ 2 := by nlinarith
  have hQ' : Qp ≤ X ^ (2 * C₁) := by
    refine hQ.trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h3X C₁
  have hd' : dinv ≤ X ^ 2 := hd.trans h3X
  have e1 : X ^ (2 * C₁) ≤ X ^ (2 * C₁ + 2) := pow_le_pow_right₀ hX1 (by omega)
  have e2 : X ^ 2 ≤ X ^ (2 * C₁ + 2) := pow_le_pow_right₀ hX1 (by omega)
  have hsum : Qp + dinv ≤ 2 * X ^ (2 * C₁ + 2) := by linarith
  have h5 : (Qp + dinv) * r ≤ 2 * X ^ (2 * C₁ + 2) * X := by
    apply mul_le_mul hsum hr hr0 (by positivity)
  have h6 : 2 ≤ X ^ (2 * C₁ + 3) := by
    have : (1 : ℝ) ≤ X ^ (2 * C₁ + 2) := one_le_pow₀ hX1
    calc (2 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (2 * C₁ + 3) := pow_le_pow_right₀ hX1 (by omega)
  have h7 : X ^ (2 * C₁ + 3) = X ^ (2 * C₁ + 2) * X := by rw [pow_succ]
  have h8 : X ^ (2 * C₁ + 4) = X ^ (2 * C₁ + 3) * X := by rw [pow_succ]
  nlinarith

end CyclicApprox

/-- Lemma `cyclicapprox` follows from Lemma `unboundeddual`. -/
theorem cyclicApprox_of_unboundedDual (m d : ℕ) (w : ℝ) (h : UnboundedDualStatement m d w) :
    CyclicApproxStatement m d w := by
  intro hw1 hw2 hconj hd
  obtain ⟨C₁, hC₁⟩ := h hw1 hw2 hconj hd
  refine ⟨2 * C₁ + 4, ?_⟩
  intro p r ρ hp hr hρ0 hρ1 n _ hnp hnodd hn c hc hcd μ χ hμ hμavg hχ u hu
  have hρinv : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ1
  have hρinv0 : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hX3 : (3 : ℝ) ≤ 2 + p + r + ρ⁻¹ := by linarith
  have hδ0 : 0 < ρ / 3 := by positivity
  have hδ1 : ρ / 3 < 1 := by linarith
  have hδinv : (ρ / 3)⁻¹ = 3 * ρ⁻¹ := by rw [inv_div, div_eq_mul_inv]
  obtain ⟨a, Q, ha, haQ, hQ, hU⟩ := hC₁ p r (ρ / 3) hp hr hδ0 hδ1
  rw [hδinv] at haQ hQ
  set X := 2 + p + r + ρ⁻¹ with hXdef
  set q := X ^ (2 * C₁ + 4) with hqdef
  have hQ3 : Q ≤ (3 * X) ^ C₁ :=
    hQ.trans (pow_le_pow_left₀ (by positivity) (by rw [hXdef]; linarith) C₁)
  have hmax : max Q 0 ≤ (3 * X) ^ C₁ := max_le hQ3 (by positivity)
  have hKarith : 2 + (max Q 0 + (ρ / 3)⁻¹) * r ≤ q := by
    rw [hδinv]
    exact CyclicApprox.exponent_arith (C₁ := C₁) hX3 (le_max_right _ _) hmax
      (by rw [hXdef]; linarith) (by linarith) (by rw [hXdef]; linarith)
  have hq2 : 2 ≤ q := by
    have h1 : (0 : ℝ) ≤ (max Q 0 + (ρ / 3)⁻¹) * r := by
      have : 0 ≤ (ρ / 3)⁻¹ := by positivity
      have := le_max_right Q 0
      positivity
    have h2 : 0 ≤ max Q 0 := le_max_right _ _
    have h3 : (0 : ℝ) < (ρ / 3)⁻¹ := by positivity
    nlinarith
  have hQq : Q ≤ q := by
    have h1 : 0 ≤ ((ρ / 3)⁻¹) * r := by positivity
    have h2 : 0 ≤ max Q 0 := le_max_right _ _
    have h3 : Q ≤ max Q 0 := le_max_left _ _
    nlinarith
  have hKq := CyclicApprox.K_bound hδ0 hδ1.le hr hKarith
  have hBq : max (Real.exp Q) 1 ≤ Real.exp q :=
    max_le (Real.exp_le_exp.2 hQq) (by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith))
  have hexpQ : Real.exp Q ≤ n := (Real.exp_le_exp.2 hQq).trans hn
  have hD : ∀ y, |cycD c μ χ u y| ≤ 1 :=
    abs_cycD_le c μ χ u (fun x => (hμ x).1) hμavg hχ hu
  have hU' : ∀ F W : ZMod n → ℝ, (∀ y, 0 ≤ W y) →
      avgNorm Finset.univ (Real.conjExponent r) W ≤ 1 →
      avgNorm Finset.univ (Real.conjExponent w) F ≤ 1 →
      (∀ ψ ∈ Nils d Q, |CyclicApprox.ex fun y : ZMod n => F y * ψ (y.val : ℤ)| ≤
        a * CyclicApprox.ex (fun y : ZMod n => W y * ψ (y.val : ℤ)) + (Real.exp Q)⁻¹) →
      |CyclicApprox.ex fun y => F y * cycD c μ χ u y| ≤ ρ / 3 := by
    intro F W hW hWn hFn htest
    have := hU n hnp hnodd hexpQ c hc hcd μ χ hμ hμavg hχ u hu W F hW hWn hFn (by
      intro ψ hψ
      have h1 := htest ψ hψ
      rw [CyclicApprox.ex_eq_expect, CyclicApprox.ex_eq_expect, Real.exp_neg]
      exact h1)
    rwa [CyclicApprox.ex_eq_expect] at this
  obtain ⟨K, cf, ψ, hK, hψ, hsum, hE1, hE2⟩ :=
    CyclicApprox.approx_main d hw1 hw2 hr ha hδ0 hδ1.le hq2 hQq hKq hBq (cycD c μ χ u) hD hU'
  refine ⟨K, cf, ψ, hK, hψ, hsum, by linarith, ?_⟩
  refine hE2.trans ?_
  set Y := 2 + ρ⁻¹ with hY
  have hY3 : 3 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have h3Y : 3 * Y ≤ Y ^ 2 := by nlinarith
  have h1 : a⁻¹ ≤ Y ^ (2 * C₁) := by
    refine haQ.trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [hY]; nlinarith) C₁
  have h2 : (1 : ℝ) ≤ Y ^ (2 * C₁) := one_le_pow₀ hY1
  have h3 : 2 * (ρ / 3) ≤ 1 := by linarith
  have h4 : Y ^ (2 * C₁ + 1) ≤ Y ^ (2 * C₁ + 4) := pow_le_pow_right₀ hY1 (by omega)
  have h5 : Y ^ (2 * C₁ + 1) = Y ^ (2 * C₁) * Y := by rw [pow_succ]
  nlinarith

end MultilinearJumps

end
