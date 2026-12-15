module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.BasecaseOfD1
public import MultipleRecurrence.Analysis.Elementary
public import MultipleRecurrence.Tests.Products

/-! # Positive comparison, induction step: auxiliary estimates
Parameter bookkeeping for the constants, the norm bound for a damped majorant, the range of the
reconstruction `S_h`, the clipping tail estimate in expectation form, and the expansion of the
reconstruction error (proof of the induction step of Proposition `ad:comparison`, paper
lines 512-576). -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace PositiveComparison

theorem V_facts {p β ε : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hβ1 : β ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) :
    1 ≤ ε⁻¹ ∧ 1 ≤ β⁻¹ ∧ 6 ≤ 2 + p + ε⁻¹ + β⁻¹ := by
  have h1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε1.le
  have h2 : 1 ≤ β⁻¹ := one_le_inv₀ hβ |>.2 hβ1
  exact ⟨h1, h2, by linarith⟩

theorem sum_le_prod {X Y V : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hV : 6 ≤ V) :
    4 + X + Y ≤ X * Y * V := by
  have h1 : X ≤ X * Y := by nlinarith
  have h2 : Y ≤ X * Y := by nlinarith
  have h3 : 1 ≤ X * Y := by nlinarith
  nlinarith

theorem small_le {X V : ℝ} (hX : 1 ≤ X) (hV : 6 ≤ V) {R : ℝ} (hR : R ≤ X) :
    4 * R + 2 * V + 8 ≤ X * V * V ^ 2 := by
  have h36 : 36 ≤ V ^ 2 := by nlinarith
  have h1 : V ≤ X * V := by nlinarith
  have h3 : 1 ≤ X * V := by nlinarith
  have : 18 * (X * V) ≤ X * V * V ^ 2 := by nlinarith
  nlinarith

/-- `2 + v ≤ V ^ 4`. -/
theorem two_add_v_le {p β ε : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    (hε1 : ε < 1) :
    2 + (10 * (p + 1) / β + 3) ≤ (2 + p + ε⁻¹ + β⁻¹) ^ 4 := by
  obtain ⟨h1, h2, h3⟩ := V_facts hp hβ hβ1 hε hε1
  set V := 2 + p + ε⁻¹ + β⁻¹ with hV
  have e : 10 * (p + 1) / β = 10 * (p + 1) * β⁻¹ := by rw [div_eq_mul_inv]
  have hb : β⁻¹ ≤ V := by linarith
  have hp1 : p + 1 ≤ V := by linarith
  have : 10 * (p + 1) * β⁻¹ ≤ 10 * V * V := by
    have h0 : 0 ≤ p + 1 := by linarith
    calc 10 * (p + 1) * β⁻¹ ≤ 10 * V * β⁻¹ := by gcongr
      _ ≤ 10 * V * V := by gcongr
  rw [e]
  have h6 : (0:ℝ) ≤ V := by linarith
  have hV2 : 36 ≤ V ^ 2 := by nlinarith
  have h4 : V ^ 4 = V ^ 2 * V ^ 2 := by ring
  have h5 : 36 * V ^ 2 ≤ V ^ 2 * V ^ 2 := by nlinarith [sq_nonneg V]
  nlinarith

theorem exists_const (C3 D0 Cp : ℕ) : ∃ Cd : ℕ, ∀ p β ε : ℝ, 2 ≤ p → 0 < β → β ≤ 1 → 0 < ε →
    ε < 1 → ∀ v R q V' : ℝ, v = 10 * (p + 1) / β + 3 → R = (2 + v) ^ C3 → q = 4 * R + 2 * p + 10 →
    V' = 2 + q + ε⁻¹ + β⁻¹ →
    (2 + v) ^ C3 ≤ (2 + p + ε⁻¹ + β⁻¹) ^ Cd ∧ V' ^ D0 ≤ (2 + p + ε⁻¹ + β⁻¹) ^ Cd ∧
      (2 + (R + V' ^ D0 + 2)) ^ Cp ≤ (2 + p + ε⁻¹ + β⁻¹) ^ Cd := by
  refine ⟨4 * C3 + (4 * C3 + 3) * D0 + (4 * C3 + (4 * C3 + 3) * D0 + 1) * Cp, ?_⟩
  intro p β ε hp hβ hβ1 hε hε1 v R q V' hv hR hq hV'
  obtain ⟨h1, h2, h3⟩ := V_facts hp hβ hβ1 hε hε1
  set V := 2 + p + ε⁻¹ + β⁻¹ with hV
  have hV1 : 1 ≤ V := by linarith
  have hv4 : 2 + v ≤ V ^ 4 := hv ▸ two_add_v_le hp hβ hβ1 hε hε1
  have hv0 : 0 ≤ 2 + v := by
    have : 0 ≤ 10 * (p + 1) / β := by positivity
    linarith
  have hRX : R ≤ V ^ (4 * C3) := by
    rw [hR, pow_mul]; exact pow_le_pow_left₀ hv0 hv4 _
  have hX1 : 1 ≤ V ^ (4 * C3) := one_le_pow₀ hV1
  have hR0 : 0 ≤ R := by rw [hR]; exact pow_nonneg hv0 _
  have hV'a : V' ≤ V ^ (4 * C3 + 3) := by
    have e1 : V ^ (4 * C3 + 3) = V ^ (4 * C3) * V * V ^ 2 := by ring
    rw [e1]
    have : V' ≤ 4 * R + 2 * V + 8 := by rw [hV', hq]; linarith
    exact this.trans (small_le hX1 h3 hRX)
  have hV'0 : 0 ≤ V' := by rw [hV', hq]; linarith
  have hY : V' ^ D0 ≤ V ^ ((4 * C3 + 3) * D0) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hV'0 hV'a _
  have hY1 : 1 ≤ V ^ ((4 * C3 + 3) * D0) := one_le_pow₀ hV1
  refine ⟨?_, ?_, ?_⟩
  · calc (2 + v) ^ C3 = R := hR.symm
      _ ≤ V ^ (4 * C3) := hRX
      _ ≤ _ := pow_le_pow_right₀ hV1 (by omega)
  · exact hY.trans (pow_le_pow_right₀ hV1 (by omega))
  · have hb : 2 + (R + V' ^ D0 + 2) ≤ V ^ (4 * C3 + (4 * C3 + 3) * D0 + 1) := by
      rw [pow_succ, pow_add]
      set X := V ^ (4 * C3)
      set Y := V ^ ((4 * C3 + 3) * D0)
      have hV'D : 0 ≤ V' ^ D0 := pow_nonneg hV'0 _
      have := sum_le_prod hX1 hY1 h3
      linarith
    calc (2 + (R + V' ^ D0 + 2)) ^ Cp ≤ (V ^ (4 * C3 + (4 * C3 + 3) * D0 + 1)) ^ Cp := by
          apply pow_le_pow_left₀ (by positivity) hb
      _ = V ^ ((4 * C3 + (4 * C3 + 3) * D0 + 1) * Cp) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hV1 (by omega)

/-- A majorant damped by a function with values in `[0,1]` keeps its norm bound. -/
theorem avgNorm_mul_le {N : ℕ} [NeZero N] {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (g A : ZMod N → ℝ) (hA0 : ∀ y, 0 ≤ A y) (hA1 : ∀ y, A y ≤ 1)
    (hg : avgNorm Finset.univ s g ≤ B) :
    avgNorm Finset.univ s (fun y => g y * A y) ≤ B := by
  refine Elementary.avgNorm_le_of _ hs hB _ ?_
  refine le_trans ?_ (Elementary.pow_avg_le _ hs hB g hg)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hs.le
  rw [abs_mul, abs_of_nonneg (hA0 y)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hA1 y)

/-- The reconstruction `S_h` takes values in `[0,1]`. -/
theorem mix_mem_Icc {N : ℕ} [NeZero N] {I K : ℕ} (Ai : Fin I → ℤ → ℝ) (Bj : Fin K → ℤ → ℝ)
    (Cc : Fin I → Fin K → ℤ → ℝ) (hA : ∀ i n, 0 ≤ Ai i n ∧ Ai i n ≤ 1)
    (hB : ∀ j n, 0 ≤ Bj j n ∧ Bj j n ≤ 1) (hC : ∀ i j n, 0 ≤ Cc i j n ∧ Cc i j n ≤ 1)
    (hsA : ∀ y : ZMod N, ∑ i, Ai i (y.val : ℤ) = 1) (hsB : ∀ y : ZMod N, ∑ j, Bj j (y.val : ℤ) = 1)
    (h y : ZMod N) :
    0 ≤ ∑ i, ∑ j, Ai i (y.val : ℤ) * Bj j ((y + h).val : ℤ) * Cc i j (y.val : ℤ) ∧
      ∑ i, ∑ j, Ai i (y.val : ℤ) * Bj j ((y + h).val : ℤ) * Cc i j (y.val : ℤ) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hA i _).1 (hB j _).1) (hC i j _).1
  · calc _ ≤ ∑ i, ∑ j, Ai i (y.val : ℤ) * Bj j ((y + h).val : ℤ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_of_le_one_right (mul_nonneg (hA i _).1 (hB j _).1) (hC i j _).2
      _ = (∑ i, Ai i (y.val : ℤ)) * ∑ j, Bj j ((y + h).val : ℤ) := by
          rw [Finset.sum_mul_sum]
      _ = 1 := by rw [hsA, hsB, mul_one]

/-- The clipped function `a₁ = f - (1+ε) min(g, e^{h₁})`, `h₁ = 10(p+1)/β`. -/
noncomputable def clip {N : ℕ} (p β ε : ℝ) (f g : ZMod N → ℝ) (y : ZMod N) : ℝ :=
  f y - (1 + ε) * min (g y) (Real.exp (10 * (p + 1) / β))

/-- The clipping tail estimate in expectation form. -/
theorem tail_expect {N : ℕ} [NeZero N] {p β ε : ℝ} (hp : 2 ≤ p) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (f g J S : ZMod N → ℝ) (hJ0 : ∀ y, 0 ≤ J y)
    (hJ : ∀ y, J y ≤ Real.exp p) (hg0 : ∀ y, 0 ≤ g y)
    (hg : avgNorm Finset.univ (1 + β) g ≤ Real.exp p) (hS0 : ∀ y, 0 ≤ S y) (hS1 : ∀ y, S y ≤ 1)
    (h : ZMod N) :
    0 ≤ 𝔼 y, (clip p β ε f g y - (f y - (1 + ε) * g y)) * J (y + h) * S y ∧
      𝔼 y, (clip p β ε f g y - (f y - (1 + ε) * g y)) * J (y + h) * S y ≤ Real.exp (-p) / 10 := by
  have := clipping_tail_bound (G := ZMod N) (p := p) (β := β) (ε := ε) (by linarith) hβ0 hβ1
    hε0.le hε1.le f J g S hJ0 hJ hg0 hg hS0 hS1 h
  simp only [ZMod.card] at this
  rw [E_eq]
  exact ⟨this.1, this.2.1.trans this.2.2⟩

/-- Linearity of the correlation of a reconstruction over its pieces. -/
theorem expect_mix {N : ℕ} [NeZero N] {I K : ℕ} (F : ZMod N → ℝ)
    (X : Fin I → Fin K → ZMod N → ℝ) :
    𝔼 y, F y * ∑ i, ∑ j, X i j y = ∑ i, ∑ j, 𝔼 y, F y * X i j y := by
  simp_rw [Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.expect_sum_comm]

end PositiveComparison

end MultilinearJumps

end
