module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import MultipleRecurrence.Paper.SignedTesting
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.SignCoeff
public import MultipleRecurrence.Paper.StoppedDiscard
public import MultipleRecurrence.Paper.SignedTestingStepPair
public import MultipleRecurrence.Analysis.CyclicDual
public import MultipleRecurrence.Tests.Basic

/-! # The induction step of Lemma `signlem`

Paper lines 602–637: the signed testing inequality at degree `d` and positive comparison at
degree `d + 1` give the signed testing inequality at degree `d + 1`. The pair correlation bound is
`SignedTestingStep.pair_bound`; here we classify the shifts `t` after the Cauchy–Schwarz step
`cycD_cauchy_schwarz` and assemble. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace SignedTestingStep

theorem abs_avg_le_one {n : ℕ} [NeZero n] (G : ZMod n → ℝ) (hG : ∀ y, |G y| ≤ 1) :
    |(n : ℝ)⁻¹ * ∑ y, G y| ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [abs_mul, abs_of_pos (inv_pos.2 hn)]
  calc (n : ℝ)⁻¹ * |∑ y, G y| ≤ (n : ℝ)⁻¹ * ∑ _y : ZMod n, (1 : ℝ) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hG y)
    _ = 1 := by simp [ZMod.card, hn.ne']

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The classification of the shifts `t`: pointwise `V t ≤ δ₁ + M 1_S(t) + δ₁ m t`. -/
theorem sum_classify {n : ℕ} [NeZero n] (m V : ZMod n → ℝ) (δ₁ M : ℝ) (S : Finset (ZMod n))
    (hδ₁ : 0 ≤ δ₁) (hm0 : ∀ t, 0 ≤ m t) (hmean : (n : ℝ)⁻¹ * ∑ t, m t = 1)
    (hmM : ∀ t, m t ≤ M) (hVm : ∀ t, V t ≤ m t)
    (hgood : ∀ t, δ₁ ≤ m t → t ∉ S → V t ≤ δ₁ * m t) :
    (n : ℝ)⁻¹ * ∑ t, V t ≤ δ₁ + M * ((S.card : ℝ) / n) + δ₁ := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hM : 0 ≤ M := (hm0 0).trans (hmM 0)
  have hpt : ∀ t, V t ≤ δ₁ + (if t ∈ S then M else 0) + δ₁ * m t := by
    intro t
    have h0 := hm0 t
    have h1 : 0 ≤ δ₁ * m t := mul_nonneg hδ₁ h0
    by_cases hlt : m t < δ₁
    · have := hVm t
      split_ifs <;> linarith
    · by_cases hS : t ∈ S
      · have := hVm t
        have := hmM t
        simp only [hS, ite_true]
        linarith
      · have := hgood t (not_lt.1 hlt) hS
        simp only [hS, ite_false]
        linarith
  have hsum : ∑ t, V t ≤ ∑ t, (δ₁ + (if t ∈ S then M else 0) + δ₁ * m t) :=
    Finset.sum_le_sum fun t _ => hpt t
  have hite : ∑ t : ZMod n, (if t ∈ S then M else 0) = S.card * M := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hexp : ∑ t : ZMod n, (δ₁ + (if t ∈ S then M else 0) + δ₁ * m t) =
      n * δ₁ + S.card * M + δ₁ * ∑ t, m t := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hite, ← Finset.mul_sum]
    simp [ZMod.card]
  have hmean' : ∑ t, m t = n := by
    have := hmean
    field_simp at this
    exact this
  calc (n : ℝ)⁻¹ * ∑ t, V t ≤ (n : ℝ)⁻¹ * ∑ t, (δ₁ + (if t ∈ S then M else 0) + δ₁ * m t) :=
        mul_le_mul_of_nonneg_left hsum (inv_pos.2 hn).le
    _ = (n : ℝ)⁻¹ * (n * δ₁ + S.card * M + δ₁ * n) := by rw [hexp, hmean']
    _ = δ₁ + M * ((S.card : ℝ) / n) + δ₁ := by field_simp

/-- The body of `SignedTestingStatement` for a fixed constant. -/
def SignedBody (d Cd : ℕ) : Prop :=
  ∀ p δ β : ℝ, 2 ≤ p → 0 < δ → δ < 1 → 0 < β → β ≤ 1 →
  ∀ (n : ℕ) [NeZero n], n.Prime → Odd n → Real.exp ((2 + p + δ⁻¹ + β⁻¹) ^ Cd) ≤ n →
  ∀ c : Fin d → ℤ, (∀ j, ((c j : ℤ) : ZMod n) ≠ 0) →
    (∀ i j, i ≠ j → ((c i : ℤ) : ZMod n) ≠ ((c j : ℤ) : ZMod n)) →
  ∀ μ χ : ZMod n → ℝ, (∀ x, 0 ≤ μ x ∧ μ x ≤ Real.exp p) → (n : ℝ)⁻¹ * ∑ x, μ x = 1 →
    (∀ x, |χ x| ≤ 1) →
  ∀ u : Fin d → ZMod n → ℝ, (∀ j x, |u j x| ≤ 1) →
  ∀ W F : ZMod n → ℝ, (∀ y, 0 ≤ W y) → avgNorm Finset.univ (1 + β) W ≤ 1 → (∀ y, |F y| ≤ 1) →
  (∀ ψ ∈ Nils d ((2 + p + δ⁻¹ + β⁻¹) ^ Cd),
      |(n : ℝ)⁻¹ * ∑ y, F y * ψ (y.val : ℤ)| ≤
        signCoeff d δ * ((n : ℝ)⁻¹ * ∑ y, (1 + W y) * ψ (y.val : ℤ)) +
          Real.exp (-((2 + p + δ⁻¹ + β⁻¹) ^ Cd))) →
  |(n : ℝ)⁻¹ * ∑ y, F y * cycD c μ χ u y| ≤ δ

theorem signedTestingStatement_iff (d : ℕ) :
    SignedTestingStatement d ↔ ∃ Cd, SignedBody d Cd := Iff.rfl

/-- Elementary facts about the autocorrelation `m_t = 𝔼ₓ μ(x) μ(x + t)`. -/
theorem mean_facts {n : ℕ} [NeZero n] {p : ℝ} (μ : ZMod n → ℝ) (m : ZMod n → ℝ)
    (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ Real.exp p) (hEμ : (n : ℝ)⁻¹ * ∑ x, μ x = 1)
    (hmt : ∀ t, m t = (n : ℝ)⁻¹ * ∑ x, μ x * μ (x + t)) :
    (∀ t, 0 ≤ m t) ∧ (n : ℝ)⁻¹ * ∑ t, m t = 1 ∧ ∀ t, m t ≤ Real.exp p := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => (hμ x).1
  refine ⟨fun t => ?_, ?_, fun t => ?_⟩
  · rw [hmt]
    exact mul_nonneg (inv_pos.2 hnpos).le (Finset.sum_nonneg fun x _ => mul_nonneg (hμ0 x) (hμ0 _))
  · have hS : ∀ x, ∑ t, μ (x + t) = ∑ t, μ t := fun x =>
      Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    have h1 : ∑ t, ∑ x, μ x * μ (x + t) = (∑ x, μ x) * (∑ x, μ x) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hS]
      rw [← Finset.sum_mul]
    simp only [hmt]
    rw [← Finset.mul_sum, h1]
    calc (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ((∑ x, μ x) * ∑ x, μ x))
        = ((n : ℝ)⁻¹ * ∑ x, μ x) * ((n : ℝ)⁻¹ * ∑ x, μ x) := by ring
      _ = 1 := by rw [hEμ]; norm_num
  · rw [hmt]
    calc (n : ℝ)⁻¹ * ∑ x, μ x * μ (x + t) ≤ (n : ℝ)⁻¹ * ∑ x, μ x * Real.exp p := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_pos.2 hnpos).le
          exact mul_le_mul_of_nonneg_left (hμ _).2 (hμ0 x)
      _ = Real.exp p := by rw [← Finset.sum_mul, ← mul_assoc, hEμ, one_mul]

/-- The reduced density is a density. -/
theorem dens_mean {n : ℕ} [NeZero n] {p : ℝ} (μ : ZMod n → ℝ) (m : ZMod n → ℝ)
    (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ Real.exp p)
    (hmt : ∀ t, m t = (n : ℝ)⁻¹ * ∑ x, μ x * μ (x + t)) (t : ZMod n) (hpos : 0 < m t) :
    (∀ x, 0 ≤ μ x * μ (x + t) / m t) ∧ (n : ℝ)⁻¹ * ∑ x, μ x * μ (x + t) / m t = 1 :=
  ⟨fun x => div_nonneg (mul_nonneg (hμ x).1 (hμ _).1) hpos.le, by
    rw [← Finset.sum_div, ← mul_div_assoc, ← hmt t, div_self hpos.ne']⟩

/-- The reduced density is bounded by `e^{p₁}` once `m_t ≥ δ₁`. -/
theorem dens_upper {n : ℕ} [NeZero n] {p p₁ δ₁ : ℝ} (μ : ZMod n → ℝ) (m : ZMod n → ℝ)
    (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ Real.exp p) (hδ₁0 : 0 < δ₁)
    (hp₁ : p₁ = 2 * p + Real.log (1 / δ₁)) (t : ZMod n) (ht : δ₁ ≤ m t) (x : ZMod n) :
    μ x * μ (x + t) / m t ≤ Real.exp p₁ := by
  have hpos : 0 < m t := lt_of_lt_of_le hδ₁0 ht
  have he : Real.exp p₁ = Real.exp p * Real.exp p / δ₁ := by
    rw [hp₁, Real.exp_add, Real.exp_log (by positivity),
      show 2 * p = p + p by ring, Real.exp_add]
    field_simp
  rw [he]
  calc μ x * μ (x + t) / m t ≤ Real.exp p * Real.exp p / m t := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hμ _).2 (hμ _).2 (hμ _).1 (Real.exp_pos p).le) hpos.le
    _ ≤ Real.exp p * Real.exp p / δ₁ :=
        div_le_div_of_nonneg_left (by positivity) hδ₁0 ht

/-- Transfer of the test inequality. -/
theorem test_transfer {a q Q' S E L : ℝ} (hE : 0 ≤ E) (hcoef : 2 * a + a ^ 2 ≤ S)
    (hq : Q' + 2 ≤ q) (hb : L ≤ (2 * a + a ^ 2) * E + 2 * Real.exp (-q)) :
    L ≤ S * E + Real.exp (-Q') := by
  have hexp : 2 * Real.exp (-q) ≤ Real.exp (-Q') := by
    have e : Real.exp (-Q') = Real.exp (-q) * Real.exp (q - Q') := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (3 : ℝ) ≤ Real.exp (q - Q') := by
      have := Real.add_one_le_exp (q - Q')
      linarith
    nlinarith [Real.exp_pos (-q)]
  have := mul_le_mul_of_nonneg_right hcoef hE
  linarith

/-- The multiplication `t ↦ -(c • t)` is injective for a nonzero residue. -/
theorem neg_smul_injective {n : ℕ} [NeZero n] [Fact n.Prime] (c : ℤ) (hc : ((c : ℤ) : ZMod n) ≠ 0) :
    Function.Injective (fun t : ZMod n => -(c • t)) := by
  intro t₁ t₂ h
  simp only [neg_inj, zsmul_eq_mul] at h
  exact mul_left_cancel₀ hc h

/-- The choice of parameters in the induction step (paper lines 603–609). -/
theorem params (d C₀ Cc : ℕ) : ∃ Cd : ℕ, ∀ p δ β : ℝ, 2 ≤ p → 0 < δ → δ < 1 → 0 < β → β ≤ 1 →
    ∃ δ₁ p₁ a q : ℝ, δ₁ = δ ^ 2 / 3 ∧ 0 < δ₁ ∧ δ₁ < 1 ∧ p₁ = 2 * p + Real.log (1 / δ₁) ∧
      2 ≤ p₁ ∧ a = signCoeff (d + 1) δ ∧ 0 < a ∧ a < 1 ∧
      (2 + p₁ + δ₁⁻¹ + β⁻¹) ^ C₀ + 2 ≤ q ∧ 4 * Real.exp (p - q) ≤ δ₁ ∧
      q ≤ (2 + p + δ⁻¹ + β⁻¹) ^ Cd ∧
      (2 + q + a⁻¹ + β⁻¹) ^ Cc ≤ (2 + p + δ⁻¹ + β⁻¹) ^ Cd := by
  obtain ⟨C, hC⟩ := signlem_parameter_choices (d + 1) (C₀ : ℝ) (Nat.cast_nonneg _)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, max C 1 ≤ K := ⟨⌈max C 1⌉₊, Nat.le_ceil _⟩
  refine ⟨(K + 1) * Cc + K, ?_⟩
  intro p δ β hp hδ0 hδ1 hβ0 hβ1
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := (le_max_right _ _).trans hK
    exact_mod_cast this
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 + p + δ⁻¹ + β⁻¹ := ⟨_, rfl⟩
  have hδi : 1 < δ⁻¹ := (one_lt_inv₀ hδ0).2 hδ1
  have hβi : 1 ≤ β⁻¹ := one_le_inv_iff₀.2 ⟨hβ0, hβ1⟩
  have hX6 : 6 ≤ X := by rw [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have hβX : β⁻¹ ≤ X := by rw [hX]; linarith [inv_pos.2 hδ0]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = signCoeff (d + 1) δ := ⟨_, rfl⟩
  obtain ⟨ha0, ha8, -⟩ := signCoeff_bounds (d + 1) hδ0 hδ1
  rw [← ha] at ha0 ha8
  have ha1 : a < 1 := by linarith
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = δ ^ 2 / 3 := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; positivity
  have hδ₁1 : δ₁ < 1 := by rw [hδ₁]; nlinarith
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : ℝ, p₁ = 2 * p + Real.log (1 / δ₁) := ⟨_, rfl⟩
  have hlog : 0 ≤ Real.log (1 / δ₁) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ₁0]; linarith)
  have hp₁2 : 2 ≤ p₁ := by linarith
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℝ, Q' = (2 + p₁ + δ₁⁻¹ + β⁻¹) ^ C₀ := ⟨_, rfl⟩
  have hQ'0 : 0 ≤ Q' := by
    rw [hQ']
    refine pow_nonneg ?_ _
    have := inv_pos.2 hδ₁0
    have := inv_pos.2 hβ0
    linarith
  have hQ'b : Q' ≤ (2 + (2 * p + Real.log (1 / (δ ^ 2 / 3))) + (δ ^ 2 / 3)⁻¹ + β⁻¹) ^
      (C₀ : ℝ) := by
    rw [hQ', Real.rpow_natCast, hp₁, hδ₁]
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hC p δ β Q' (by linarith) hδ0 hδ1 hβ0 hβ1 hQ'b
  rw [← hδ₁] at hq2
  rw [← hX] at hq3 hq4 ⊢
  rw [← ha] at hq4
  have hCK : C ≤ (K : ℝ) := (le_max_left _ _).trans hK
  have hqK : q ≤ X ^ K := by
    refine hq3.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX1 hCK
  have haK : a⁻¹ ≤ X ^ K := by
    refine hq4.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX1 hCK
  have hXK : X ≤ X ^ K := le_self_pow₀ hX1 (by omega)
  have hq2' : 2 ≤ q := by linarith
  have hXKle : X ^ K ≤ X ^ ((K + 1) * Cc + K) := pow_le_pow_right₀ hX1 (by omega)
  refine ⟨δ₁, p₁, a, q, hδ₁, hδ₁0, hδ₁1, hp₁, hp₁2, ha, ha0, ha1, by rw [← hQ']; exact hq1, hq2,
    hqK.trans hXKle, ?_⟩
  have hB : 2 + q + a⁻¹ + β⁻¹ ≤ X ^ (K + 1) := by
    rw [pow_succ]
    have : 4 * X ^ K ≤ X ^ K * X := by nlinarith
    nlinarith
  have hB0 : 0 ≤ 2 + q + a⁻¹ + β⁻¹ := by
    have := inv_pos.2 ha0
    have := inv_pos.2 hβ0
    linarith
  calc (2 + q + a⁻¹ + β⁻¹) ^ Cc ≤ (X ^ (K + 1)) ^ Cc := pow_le_pow_left₀ hB0 hB _
    _ = X ^ ((K + 1) * Cc) := (pow_mul X (K + 1) Cc).symm
    _ ≤ X ^ ((K + 1) * Cc + K) := pow_le_pow_right₀ hX1 (by omega)

/-- The assembly of the induction step (paper lines 622–637). -/
theorem assemble (d C₀ : ℕ) (hC₀ : SignedBody d C₀) {n : ℕ} [NeZero n] (hnp : n.Prime)
    (hno : Odd n) {p δ β δ₁ p₁ a q Q' : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hδ₁ : δ₁ = δ ^ 2 / 3) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hp₁ : p₁ = 2 * p + Real.log (1 / δ₁)) (hp₁2 : 2 ≤ p₁)
    (hQ' : Q' = (2 + p₁ + δ₁⁻¹ + β⁻¹) ^ C₀) (hq : Q' + 2 ≤ q)
    (hq2 : 4 * Real.exp (p - q) ≤ δ₁) (hn₁ : Real.exp Q' ≤ n)
    (hacoef : 2 * a + a ^ 2 ≤ signCoeff d δ₁)
    (c : Fin (d + 1) → ℤ) (hc0 : ∀ j, ((c j : ℤ) : ZMod n) ≠ 0)
    (hcd : ∀ i j, i ≠ j → ((c i : ℤ) : ZMod n) ≠ ((c j : ℤ) : ZMod n))
    (μ χ : ZMod n → ℝ) (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ Real.exp p) (hEμ : (n : ℝ)⁻¹ * ∑ x, μ x = 1)
    (hχ : ∀ x, |χ x| ≤ 1) (u : Fin (d + 1) → ZMod n → ℝ) (hu : ∀ j x, |u j x| ≤ 1)
    (W F : ZMod n → ℝ) (hW : ∀ y, 0 ≤ W y) (hWn : avgNorm Finset.univ (1 + β) W ≤ 1)
    (hF : ∀ y, |F y| ≤ 1) (Bad : Finset (ZMod n))
    (hBc : (Bad.card : ℝ) ≤ 4 * Real.exp (-q) * n)
    (hBad : ∀ h ∉ Bad, ∀ ψ' ∈ Nils d q,
        |(n : ℝ)⁻¹ * ∑ y, F y * F (y + h) * ψ' (y.val : ℤ)| ≤
          (2 * a + a ^ 2) * ((n : ℝ)⁻¹ * ∑ y, (1 + W y) * ψ' (y.val : ℤ)) +
            2 * Real.exp (-q)) :
    |(n : ℝ)⁻¹ * ∑ y, F y * cycD c μ χ u y| ≤ δ := by
  classical
  have : Fact n.Prime := ⟨hnp⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => (hμ x).1
  obtain ⟨m, hm⟩ : ∃ m : ZMod n → ℝ, m = fun t => (n : ℝ)⁻¹ * ∑ x, μ x * μ (x + t) := ⟨_, rfl⟩
  obtain ⟨Dt, hDt⟩ : ∃ Dt : ZMod n → ZMod n → ℝ, Dt = fun t =>
      cycD (fun j : Fin d => c j.castSucc) (fun x => μ x * μ (x + t) / m t)
        (fun x => χ x * χ (x + t))
        (fun j z => u j.castSucc z * u j.castSucc (z + (c j.castSucc - c (Fin.last d)) • t)) :=
    ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ZMod n → ℝ, V = fun t => if m t = 0 then 0 else
      m t * |(n : ℝ)⁻¹ * ∑ y, F y * F (y - c (Fin.last d) • t) * Dt t y| := ⟨_, rfl⟩
  have hcs : ((n : ℝ)⁻¹ * ∑ y, F y * cycD c μ χ u y) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ t, V t := by
    subst hm hDt hV
    exact cycD_cauchy_schwarz c μ χ u F hμ0 hχ hu
  have hmt : ∀ t, m t = (n : ℝ)⁻¹ * ∑ x, μ x * μ (x + t) := fun t => by rw [hm]
  obtain ⟨hm0, hmean, hmM⟩ := mean_facts μ m hμ hEμ hmt
  have hFF : ∀ (t : ZMod n) y, |F y * F (y - c (Fin.last d) • t)| ≤ 1 := by
    intro t y
    exact abs_mul_le_one (hF _) (hF _)
  have hDbound : ∀ t, 0 < m t → ∀ y, |Dt t y| ≤ 1 := by
    intro t hpos y
    obtain ⟨h1, h2⟩ := dens_mean μ m hμ hmt t hpos
    rw [hDt]
    refine abs_cycD_le _ _ _ _ h1 h2 ?_ ?_ y
    · intro x
      exact abs_mul_le_one (hχ x) (hχ _)
    · intro j x
      exact abs_mul_le_one (hu _ _) (hu _ _)
  -- the induction hypothesis applies to the good shifts
  have hIH : ∀ t, δ₁ ≤ m t → -(c (Fin.last d) • t) ∉ Bad →
      |(n : ℝ)⁻¹ * ∑ y, F y * F (y - c (Fin.last d) • t) * Dt t y| ≤ δ₁ := by
    intro t ht htB
    have hpos : 0 < m t := lt_of_lt_of_le hδ₁0 ht
    obtain ⟨h1, h2⟩ := dens_mean μ m hμ hmt t hpos
    have hn₁' : Real.exp ((2 + p₁ + δ₁⁻¹ + β⁻¹) ^ C₀) ≤ n := by rw [← hQ']; exact hn₁
    have hTest : ∀ ψ ∈ Nils d ((2 + p₁ + δ₁⁻¹ + β⁻¹) ^ C₀),
        |(n : ℝ)⁻¹ * ∑ y, (fun y => F y * F (y - c (Fin.last d) • t)) y * ψ (y.val : ℤ)| ≤
          signCoeff d δ₁ * ((n : ℝ)⁻¹ * ∑ y, (1 + W y) * ψ (y.val : ℤ)) +
            Real.exp (-((2 + p₁ + δ₁⁻¹ + β⁻¹) ^ C₀)) := by
      intro ψ hψ
      rw [← hQ'] at hψ ⊢
      have hψq : ψ ∈ Nils d q := Nils.mono hψ le_rfl (by linarith)
      have hb := hBad (-(c (Fin.last d) • t)) htB ψ hψq
      simp only [← sub_eq_add_neg] at hb
      have hE : 0 ≤ (n : ℝ)⁻¹ * ∑ y, (1 + W y) * ψ (y.val : ℤ) := by
        refine mul_nonneg (inv_pos.2 hnpos).le (Finset.sum_nonneg fun y _ => ?_)
        exact mul_nonneg (by linarith [hW y]) (Nils.mem_Icc hψ _).1
      exact test_transfer hE hacoef hq hb
    have key := hC₀ p₁ δ₁ β hp₁2 hδ₁0 hδ₁1 hβ0 hβ1 n hnp hno hn₁'
      (fun j : Fin d => c j.castSucc) (fun j => hc0 _)
      (fun i j hij => hcd _ _ (fun h => hij (Fin.castSucc_injective _ h)))
      (fun x => μ x * μ (x + t) / m t) (fun x => χ x * χ (x + t))
      (fun x => ⟨h1 x, dens_upper μ m hμ hδ₁0 hp₁ t ht x⟩) h2
      (fun x => by exact abs_mul_le_one (hχ x) (hχ _))
      (fun j z => u j.castSucc z * u j.castSucc (z + (c j.castSucc - c (Fin.last d)) • t))
      (fun j x => by exact abs_mul_le_one (hu _ _) (hu _ _))
      W (fun y => F y * F (y - c (Fin.last d) • t)) hW hWn (hFF t) hTest
    simp only [hDt]
    exact key
  have hVt : ∀ t, V t = if m t = 0 then 0 else
      m t * |(n : ℝ)⁻¹ * ∑ y, F y * F (y - c (Fin.last d) • t) * Dt t y| := fun t => by rw [hV]
  have hVm : ∀ t, V t ≤ m t := by
    intro t
    rw [hVt]
    split_ifs with h0
    · exact hm0 t
    · have hpos : 0 < m t := lt_of_le_of_ne (hm0 t) (Ne.symm h0)
      have hA := abs_avg_le_one (fun y => F y * F (y - c (Fin.last d) • t) * Dt t y) (fun y => by
        exact abs_mul_le_one (hFF t y) (hDbound t hpos y))
      calc m t * _ ≤ m t * 1 := mul_le_mul_of_nonneg_left hA hpos.le
        _ = m t := mul_one _
  have hgood : ∀ t, δ₁ ≤ m t → t ∉ Finset.univ.filter
      (fun t : ZMod n => -(c (Fin.last d) • t) ∈ Bad) → V t ≤ δ₁ * m t := by
    intro t ht htS
    have hpos : 0 < m t := lt_of_lt_of_le hδ₁0 ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htS
    rw [hVt]
    simp only [hpos.ne', ↓reduceIte]
    calc _ ≤ m t * δ₁ := mul_le_mul_of_nonneg_left (hIH t ht htS) hpos.le
      _ = _ := mul_comm _ _
  have hcls := sum_classify m V δ₁ (Real.exp p) (Finset.univ.filter
      (fun t : ZMod n => -(c (Fin.last d) • t) ∈ Bad)) hδ₁0.le hm0 hmean hmM hVm hgood
  -- the exceptional shifts
  have hScard : ((Finset.univ.filter (fun t : ZMod n => -(c (Fin.last d) • t) ∈ Bad)).card : ℝ)
      ≤ Bad.card := by
    have : (Finset.univ.filter (fun t : ZMod n => -(c (Fin.last d) • t) ∈ Bad)).card ≤
        Bad.card := by
      refine Finset.card_le_card_of_injOn (fun t : ZMod n => -(c (Fin.last d) • t))
        (fun t ht => ?_) ((neg_smul_injective (c (Fin.last d)) (hc0 _)).injOn)
      simpa using ht
    exact_mod_cast this
  have hexc : Real.exp p * (((Finset.univ.filter
      (fun t : ZMod n => -(c (Fin.last d) • t) ∈ Bad)).card : ℝ) / n) ≤ δ₁ := by
    have h1 : (((Finset.univ.filter
        (fun t : ZMod n => -(c (Fin.last d) • t) ∈ Bad)).card : ℝ) / n) ≤
        4 * Real.exp (-q) := by
      rw [div_le_iff₀ hnpos]
      exact hScard.trans hBc
    calc _ ≤ Real.exp p * (4 * Real.exp (-q)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos p).le
      _ = 4 * Real.exp (p - q) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ δ₁ := hq2
  have hsq : ((n : ℝ)⁻¹ * ∑ y, F y * cycD c μ χ u y) ^ 2 ≤ δ ^ 2 := by
    have : δ ^ 2 = 3 * δ₁ := by rw [hδ₁]; ring
    linarith
  exact abs_le.2 (abs_le_of_sq_le_sq' hsq hδ0.le)

end SignedTestingStep

open SignedTestingStep in
theorem signedTesting_succ (d : ℕ) (h : SignedTestingStatement d)
    (hc : PositiveComparisonStatement (d + 1)) : SignedTestingStatement (d + 1) := by
  obtain ⟨C₀, hC₀⟩ := h
  obtain ⟨Cc, hCc⟩ := SignedTestingStep.pair_bound d hc
  obtain ⟨Cd, hCd⟩ := SignedTestingStep.params d C₀ Cc
  refine ⟨Cd, ?_⟩
  intro p δ β hp hδ0 hδ1 hβ0 hβ1 n _ hnp hno hn c hc0 hcd μ χ hμ hEμ hχ u hu W F hW hWn hF hT
  obtain ⟨δ₁, p₁, a, q, hδ₁, hδ₁0, hδ₁1, hp₁, hp₁2, ha, ha0, ha1, hq, hq2, hqX, hTX⟩ :=
    hCd p δ β hp hδ0 hδ1 hβ0 hβ1
  have hq2' : 2 ≤ q := by
    have : 0 ≤ (2 + p₁ + δ₁⁻¹ + β⁻¹) ^ C₀ := by
      refine pow_nonneg ?_ _
      have := inv_pos.2 hδ₁0
      have := inv_pos.2 hβ0
      linarith
    linarith
  have hTn : Real.exp ((2 + q + a⁻¹ + β⁻¹) ^ Cc) ≤ n := (Real.exp_le_exp.2 hTX).trans hn
  rw [← ha] at hT
  obtain ⟨Bad, hBc, hBad⟩ := hCc q β a hq2' hβ0 hβ1 ha0 ha1 n hnp hno hTn W F hW hWn hF (by
    intro ψ hψ
    have h1 := hT ψ (Nils.mono hψ le_rfl hTX)
    have h2 : Real.exp (-((2 + p + δ⁻¹ + β⁻¹) ^ Cd)) ≤
        Real.exp (-((2 + q + a⁻¹ + β⁻¹) ^ Cc)) := Real.exp_le_exp.2 (neg_le_neg hTX)
    linarith)
  have hcoef : 2 * a + a ^ 2 ≤ signCoeff d δ₁ := by
    obtain ⟨hs1, hs2⟩ := signCoeff_step d hδ0 hδ1
    rw [← ha] at hs1 hs2
    rw [hδ₁, ← hs2]
    exact hs1
  have hQq : (2 + p₁ + δ₁⁻¹ + β⁻¹) ^ C₀ ≤ q := by linarith
  exact assemble d C₀ hC₀ hnp hno hδ0 hβ0 hβ1 hδ₁ hδ₁0 hδ₁1 hp₁ hp₁2 rfl hq hq2
    ((Real.exp_le_exp.2 (hQq.trans hqX)).trans hn) hcoef c hc0 hcd μ χ hμ hEμ hχ u hu W F hW hWn hF
    Bad hBc hBad

end MultilinearJumps

end
