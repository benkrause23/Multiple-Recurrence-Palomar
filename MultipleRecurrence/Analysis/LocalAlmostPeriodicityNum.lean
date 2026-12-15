module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import MultipleRecurrence.Analysis.Sampling

/-! # Numerical lemmas for local almost-periodicity
Parameter choices and the final polynomial bounds for Lemma `localap`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps
namespace LocalAlmostPeriodicity

lemma eta_bound {p₀ : ℕ} (hp : 1 ≤ p₀) {ε K A : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hA : 0 < A)
    (h : K ≤ 2 ^ p₀ * A) :
    2 * ε * K ^ (1 / (p₀ : ℝ)) * A ^ (-(1 : ℝ) / p₀) ≤ 4 * ε := by
  have hp0 : p₀ ≠ 0 := by omega
  have hpR : (0 : ℝ) < p₀ := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have e1 : A ^ (-(1 : ℝ) / p₀) = (A ^ (1 / (p₀ : ℝ)))⁻¹ := by
    rw [← Real.rpow_neg hA.le]; congr 1; ring
  have hApos : 0 < A ^ (1 / (p₀ : ℝ)) := Real.rpow_pos_of_pos hA _
  have h2 : K ^ (1 / (p₀ : ℝ)) ≤ 2 * A ^ (1 / (p₀ : ℝ)) := by
    calc K ^ (1 / (p₀ : ℝ)) ≤ (2 ^ p₀ * A) ^ (1 / (p₀ : ℝ)) :=
          Real.rpow_le_rpow hK h (by positivity)
      _ = 2 * A ^ (1 / (p₀ : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hA.le, one_div,
            Real.pow_rpow_inv_natCast (by norm_num) hp0]
  rw [e1, mul_assoc, mul_assoc, ← div_eq_mul_inv]
  have : K ^ (1 / (p₀ : ℝ)) / A ^ (1 / (p₀ : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ hApos]; linarith
  nlinarith

lemma sqrt_bound {K A E : ℝ} (hA : 0 < A) (hE : 1 ≤ E) (h : K ≤ E * A) :
    Real.sqrt (K / A) ≤ E := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have : K / A ≤ E := by rw [div_le_iff₀ hA]; exact h
  nlinarith

lemma tail_bound {q α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {l : ℕ}
    (hl : 3 + q + Real.log α⁻¹ ≤ l) :
    4 * Real.exp q * (4 : ℝ)⁻¹ ^ l ≤ α / 2 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have he2 : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9; linarith
  have h4 : (4 : ℝ)⁻¹ ≤ Real.exp (-1) := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) he2
  have h5 : (4 : ℝ)⁻¹ ^ l ≤ Real.exp (-(l : ℝ)) := by
    calc (4 : ℝ)⁻¹ ^ l ≤ (Real.exp (-1)) ^ l := pow_le_pow_left₀ (by positivity) h4 l
      _ = Real.exp (-(l : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hlog : 0 ≤ Real.log α⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨hα0, hα1.le⟩)
  have h6 : Real.exp (-(l : ℝ)) ≤ Real.exp (-3) * Real.exp (-q) * α := by
    have : Real.exp (-(l : ℝ)) ≤ Real.exp (-(3 + q + Real.log α⁻¹)) :=
      Real.exp_le_exp.2 (by linarith)
    refine this.trans (le_of_eq ?_)
    rw [show -(3 + q + Real.log α⁻¹) = -3 + -q + -Real.log α⁻¹ by ring, Real.exp_add, Real.exp_add,
      Real.exp_neg (Real.log α⁻¹), Real.exp_log (by positivity), inv_inv]
  have h7 : Real.exp (-3) ≤ 1 / 8 := by
    rw [Real.exp_neg, ← inv_eq_one_div]
    refine inv_anti₀ (by norm_num) ?_
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he1 3]
  have hq' : Real.exp q * Real.exp (-q) = 1 := by rw [← Real.exp_add]; simp
  calc 4 * Real.exp q * (4 : ℝ)⁻¹ ^ l ≤ 4 * Real.exp q * (Real.exp (-3) * Real.exp (-q) * α) := by
        gcongr
        exact h5.trans h6
    _ = 4 * Real.exp (-3) * α * (Real.exp q * Real.exp (-q)) := by ring
    _ ≤ α / 2 := by
        rw [hq']
        nlinarith

lemma absorb {M : ℝ} (hM : 2 ≤ M) {C x : ℝ} (hx : x ≤ C * M ^ 7) :
    x ≤ M ^ ((7 : ℝ) + ⌈C⌉₊) := by
  have hM0 : 0 < M := by linarith
  have h1 : M ^ ((7 : ℝ) + ⌈C⌉₊) = M ^ 7 * M ^ ⌈C⌉₊ := by
    have h7 : M ^ (7 : ℝ) = M ^ 7 := by exact_mod_cast Real.rpow_natCast M 7
    rw [Real.rpow_add hM0, Real.rpow_natCast, h7]
  rw [h1]
  have h2 : C ≤ M ^ ⌈C⌉₊ := by
    calc C ≤ ⌈C⌉₊ := Nat.le_ceil C
      _ ≤ (2 : ℝ) ^ ⌈C⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ M ^ ⌈C⌉₊ := pow_le_pow_left₀ (by norm_num) hM _
  calc x ≤ C * M ^ 7 := hx
    _ ≤ M ^ ⌈C⌉₊ * M ^ 7 := by gcongr
    _ = _ := by ring


lemma param_facts {q α : ℝ} (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ (p₀ l k : ℕ) (ε : ℝ), 2 ≤ p₀ ∧ Even p₀ ∧ 2 * Real.exp q ≤ 2 ^ p₀ ∧ 1 ≤ l ∧
      3 + q + Real.log α⁻¹ ≤ l ∧ 0 < ε ∧ (l : ℝ) * ε = α / 100 ∧
      samplingConst * p₀ ^ 2 / ε ^ 2 ≤ k ∧ 1 ≤ k ∧
      (k : ℝ) ≤ 10 ^ 8 * (2 + q + α⁻¹) ^ 6 := by
  have hαinv : 2 < α⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hα0]; linarith
  have hlogle : Real.log α⁻¹ ≤ α⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hα0); linarith
  have hlog0 : 0 ≤ Real.log α⁻¹ := Real.log_nonneg (by linarith)
  set M : ℝ := 2 + q + α⁻¹ with hM
  have hM2 : 2 ≤ M := by rw [hM]; linarith
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈q⌉₊ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌈10 * (2 + q + Real.log α⁻¹)⌉₊ := ⟨_, rfl⟩
  have hlge : 10 * (2 + q + Real.log α⁻¹) ≤ l := by rw [hl]; exact Nat.le_ceil _
  have hllt : (l : ℝ) < 10 * (2 + q + Real.log α⁻¹) + 1 := by
    rw [hl]; exact Nat.ceil_lt_add_one (by linarith)
  have hl3 : 3 + q + Real.log α⁻¹ ≤ l := by linarith
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have hl1' : 1 ≤ l := by exact_mod_cast hl1
  have hlM : (l : ℝ) ≤ 11 * M := by rw [hM]; linarith
  have hlpos : (0 : ℝ) < l := by linarith
  have hnge : q ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hnlt : (n : ℝ) < q + 1 := by rw [hn]; exact Nat.ceil_lt_add_one (by linarith)
  have hnpos : 1 ≤ n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  set ε : ℝ := α / (100 * l) with hε
  have hεpos : 0 < ε := by positivity
  have hlε : (l : ℝ) * ε = α / 100 := by rw [hε]; field_simp
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℕ, p₀ = 2 * n + 2 := ⟨_, rfl⟩
  have hp₀R : (p₀ : ℝ) = 2 * n + 2 := by rw [hp₀]; push_cast; ring
  have hp₀M : (p₀ : ℝ) ≤ 2 * M := by rw [hp₀R, hM]; linarith
  have hpexp : 2 * Real.exp q ≤ 2 ^ p₀ := by
    have h1 : Real.exp q ≤ Real.exp 1 ^ n := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
    have h3 : Real.exp 1 ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by positivity) h2 n
    have h4 : (2 : ℝ) ^ p₀ = 2 * 4 ^ n * 2 := by
      rw [hp₀, pow_add, pow_mul]; norm_num; ring
    rw [h4]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈samplingConst * (p₀ : ℝ) ^ 2 / ε ^ 2⌉₊ := ⟨_, rfl⟩
  have hkge : samplingConst * (p₀ : ℝ) ^ 2 / ε ^ 2 ≤ k := by rw [hk]; exact Nat.le_ceil _
  have hargpos : 0 < samplingConst * (p₀ : ℝ) ^ 2 / ε ^ 2 := by
    unfold samplingConst
    have : (0 : ℝ) < p₀ := by rw [hp₀R]; positivity
    positivity
  have hk1 : 1 ≤ k := by
    rw [hk]; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hargpos).ne'
  have hklt : (k : ℝ) < samplingConst * (p₀ : ℝ) ^ 2 / ε ^ 2 + 1 := by
    rw [hk]; exact Nat.ceil_lt_add_one hargpos.le
  have harg : samplingConst * (p₀ : ℝ) ^ 2 / ε ^ 2 =
      16 * ((p₀ : ℝ) * (100 * l * α⁻¹)) ^ 2 := by
    unfold samplingConst; rw [hε]; field_simp
  have hP : (p₀ : ℝ) * (100 * l * α⁻¹) ≤ 2200 * M ^ 3 := by
    have h1 : (100 * (l : ℝ) * α⁻¹) ≤ 100 * (11 * M) * M := by
      have : (l : ℝ) * α⁻¹ ≤ (11 * M) * M := mul_le_mul hlM (by rw [hM]; linarith) (by positivity)
        (by positivity)
      nlinarith
    calc (p₀ : ℝ) * (100 * l * α⁻¹) ≤ (2 * M) * (100 * (11 * M) * M) :=
          mul_le_mul hp₀M h1 (by positivity) (by positivity)
      _ = 2200 * M ^ 3 := by ring
  have hP0 : 0 ≤ (p₀ : ℝ) * (100 * l * α⁻¹) := by positivity
  have hP2 : ((p₀ : ℝ) * (100 * l * α⁻¹)) ^ 2 ≤ (2200 * M ^ 3) ^ 2 := pow_le_pow_left₀ hP0 hP 2
  have hM6 : 1 ≤ M ^ 6 := one_le_pow₀ hM1
  refine ⟨p₀, l, k, ε, by omega, ⟨n + 1, by omega⟩, hpexp, hl1', hl3, hεpos, hlε, hkge, hk1, ?_⟩
  rw [harg] at hklt
  have : (2200 * M ^ 3) ^ 2 = 4840000 * M ^ 6 := by ring
  nlinarith


lemma c0_ge {E c Cr : ℝ} (hE : 23 ≤ E) (hc : 0 ≤ c) (hC : 0 ≤ Cr) :
    5 * E * c + 2 * (1 + Cr) ≤ 10 * E * (1 + c) * (1 + Cr) := by
  nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ E), mul_nonneg (mul_nonneg hc hC)
    (by linarith : (0 : ℝ) ≤ E), mul_nonneg (sub_nonneg.2 hE) hC]

/-- The exponent `c₀`. -/
noncomputable def expo (Creg c₁ : ℝ) : ℝ := 7 + ⌈10 ^ 9 * (1 + |c₁|) * (1 + Creg)⌉₊

lemma lam_bound {E q α Λ : ℝ} {k : ℕ} (hq : 1 ≤ q) (hα0 : 0 < α) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) ≤ E * (2 + q + α⁻¹) ^ 6) (hΛ : Λ ≤ 3 + k * (1 + q)) :
    Λ ≤ 4 * (E * (2 + q + α⁻¹) ^ 7) := by
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hαi : 0 < α⁻¹ := inv_pos.2 hα0
  set M : ℝ := 2 + q + α⁻¹ with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hkM : (k : ℝ) * M ≤ E * M ^ 7 := by
    calc (k : ℝ) * M ≤ (E * M ^ 6) * M := by gcongr
      _ = E * M ^ 7 := by ring
  have h1 : (k : ℝ) * (1 + q) ≤ k * M := by gcongr; rw [hM]; linarith
  have h2 : (3 : ℝ) ≤ 3 * (k * M) := by nlinarith
  have h3 : Λ ≤ 4 * ((k : ℝ) * M) := by linarith
  linarith

lemma card_core (Creg c₁ : ℝ) {E M Λ a D : ℝ} (hE : 23 ≤ E) (hM2 : 2 ≤ M) (hΛ0 : 0 ≤ Λ)
    (hΛM : Λ ≤ 4 * (E * M ^ 7)) (hcard : a ≤ D + c₁ * (1 + Λ)) (hCreg : 0 < Creg) :
    a ≤ D + M ^ ((7 : ℝ) + ⌈10 * E * (1 + |c₁|) * (1 + Creg)⌉₊) := by
  have hc0 : 0 ≤ |c₁| := abs_nonneg _
  have hM7 : 1 ≤ M ^ 7 := one_le_pow₀ (by linarith)
  have hC0a := c0_ge hE hc0 hCreg.le
  apply (hcard.trans ?_)
  have h1 : c₁ * (1 + Λ) ≤ |c₁| * (1 + Λ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hEM1 : E ≤ E * M ^ 7 := le_mul_of_one_le_right (by linarith) hM7
  have h3 : 1 + Λ ≤ 5 * E * M ^ 7 := by linarith
  have h2 : |c₁| * (1 + Λ) ≤ (10 * E * (1 + |c₁|) * (1 + Creg)) * M ^ 7 := by
    calc |c₁| * (1 + Λ) ≤ |c₁| * (5 * E * M ^ 7) := by gcongr
      _ = (5 * E * |c₁|) * M ^ 7 := by ring
      _ ≤ (10 * E * (1 + |c₁|) * (1 + Creg)) * M ^ 7 := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
  have := absorb hM2 (h2.trans' h1)
  linarith

lemma width_core (Creg c₁ : ℝ) {E M m Λ L D w w₁ w₂ : ℝ} (hE : 23 ≤ E) (hCreg : 0 < Creg)
    (hMm : M ≤ m) (hM2 : 2 ≤ M) (hDm : D ≤ m) (hD1 : 1 ≤ D) (hΛ0 : 0 ≤ Λ)
    (hΛM : Λ ≤ 4 * (E * M ^ 7)) (hL0 : 0 ≤ L) (hLM : L ≤ 20 * M)
    (hw : w = w₁ + w₂) (hA : w₁ ≤ 2 * (1 + Creg * D)) (hw₂ : w₂ ≤ c₁ * (2 + D + Λ + L)) :
    w ≤ m ^ ((7 : ℝ) + ⌈10 * E * (1 + |c₁|) * (1 + Creg)⌉₊) := by
  have hc0 : 0 ≤ |c₁| := abs_nonneg _
  have hm2 : 2 ≤ m := hM2.trans hMm
  have hm7 : 1 ≤ m ^ 7 := one_le_pow₀ (by linarith)
  have hMm7 : M ^ 7 ≤ m ^ 7 := pow_le_pow_left₀ (by linarith) hMm 7
  have hmm7 : m ≤ m ^ 7 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hC0a := c0_ge hE hc0 hCreg.le
  have hB : 2 + D + Λ + L ≤ 5 * E * m ^ 7 := by
    have h4 : E * M ^ 7 ≤ E * m ^ 7 := by gcongr
    have h5 : 23 * m ^ 7 ≤ E * m ^ 7 := mul_le_mul_of_nonneg_right hE (by linarith)
    linarith
  have h1 : c₁ * (2 + D + Λ + L) ≤ |c₁| * (5 * E * m ^ 7) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hB hc0)
  have h2 : 2 * (1 + Creg * D) ≤ 2 * (1 + Creg) * m ^ 7 := by
    have h4 : Creg * D ≤ Creg * m := by gcongr
    have h5 : Creg * m ≤ Creg * m ^ 7 := mul_le_mul_of_nonneg_left hmm7 hCreg.le
    linarith
  have h3 : w ≤ (10 * E * (1 + |c₁|) * (1 + Creg)) * m ^ 7 := by
    have : (5 * E * |c₁| + 2 * (1 + Creg)) * m ^ 7 ≤
        (10 * E * (1 + |c₁|) * (1 + Creg)) * m ^ 7 :=
      mul_le_mul_of_nonneg_right hC0a (by linarith)
    have h6 : |c₁| * (5 * E * m ^ 7) = 5 * E * |c₁| * m ^ 7 := by ring
    linarith
  exact absorb hm2 h3

lemma final_bounds (Creg c₁ : ℝ) (hCreg : 0 < Creg) {D k : ℕ} (hD : 1 ≤ D)
    {q α Λ ωB ωC ω' a : ℝ} (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α < 1 / 2) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) ≤ 10 ^ 8 * (2 + q + α⁻¹) ^ 6) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 3 + k * (1 + q))
    (hω'0 : 0 < ω') (hωB0 : 0 < ωB) (hωC0 : 0 < ωC) (hr : ω' ≤ 2 * (1 + Creg * D) * ωB)
    (hw : Real.log (ωB / ωC) ≤
      c₁ * (2 + D + Λ + Real.log (α * Real.exp (-q) / 20)⁻¹))
    (hcard : a ≤ D + c₁ * (1 + Λ)) :
    a ≤ D + (2 + q + α⁻¹) ^ expo Creg c₁ ∧
      Real.log (ω' / ωC) ≤ (2 + D + q + α⁻¹) ^ expo Creg c₁ := by
  have hαinv : 2 < α⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hα0]; linarith
  have hlog0 : 0 ≤ Real.log α⁻¹ := Real.log_nonneg (by linarith)
  have hlogle : Real.log α⁻¹ ≤ α⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hα0); linarith
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h9 : (10 : ℝ) ^ 9 = 10 * 10 ^ 8 := by norm_num
  have hE : (23 : ℝ) ≤ 10 ^ 8 := by norm_num
  unfold expo
  rw [h9]
  generalize (10 : ℝ) ^ 8 = E at hk hE ⊢
  have hM2 : 2 ≤ 2 + q + α⁻¹ := by linarith
  have hΛM := lam_bound hq hα0 hk1 hk hΛ
  constructor
  · exact card_core Creg c₁ hE hM2 hΛ0 hΛM hcard hCreg
  · have hlogsplit : Real.log (ω' / ωC) = Real.log (ω' / ωB) + Real.log (ωB / ωC) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hA : Real.log (ω' / ωB) ≤ 2 * (1 + Creg * D) := by
      have h1 : ω' / ωB ≤ 2 * (1 + Creg * D) := by rw [div_le_iff₀ hωB0]; exact hr
      have := Real.log_le_sub_one_of_pos (div_pos hω'0 hωB0)
      linarith
    have hδeq : Real.log (α * Real.exp (-q) / 20)⁻¹ = Real.log α⁻¹ + q + Real.log 20 := by
      rw [Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_mul hα0.ne'
        (Real.exp_pos _).ne', Real.log_exp, Real.log_inv]
      ring
    have h20 : Real.log 20 ≤ 19 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num); linarith
    have h20' : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
    have hLM : Real.log (α * Real.exp (-q) / 20)⁻¹ ≤ 20 * (2 + q + α⁻¹) := by
      rw [hδeq]; linarith
    have hL0 : 0 ≤ Real.log (α * Real.exp (-q) / 20)⁻¹ := by
      rw [hδeq]; linarith
    exact width_core Creg c₁ hE hCreg (by linarith) hM2 (by linarith) hD1 hΛ0 hΛM hL0 hLM
      hlogsplit hA hw

end LocalAlmostPeriodicity
end MultilinearJumps

end
