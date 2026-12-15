module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Tactic
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.SignedTesting
public import MultipleRecurrence.Paper.SignCoeff
public import MultipleRecurrence.Paper.BasecaseOfD1
public import MultipleRecurrence.Analysis.Elementary
public import MultipleRecurrence.Analysis.CyclicDual
public import MultipleRecurrence.Basic.Norms
public import MultipleRecurrence.Tests.Basic

/-! # Lemma `unboundeddual` from the signed testing inequality
Paper `sources/Multilinear_Jumps_Standalone.tex`, lines 639–658: truncating the function `F` at
height `M` reduces the unbounded dual statement to the signed testing inequality at accuracy
`δ / (2M)`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace UnboundedDual

/-- The choice of the truncation height `M`, polynomial in `2 + δ⁻¹`. -/
lemma exists_M (d : ℕ) {w' δ : ℝ} (hw : 2 * ((2 : ℝ) ^ d) + 4 < w') (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ M : ℝ, 1 ≤ M ∧ M ≤ (2 + δ⁻¹) ^ (10 * 2 ^ d) ∧ M ^ (1 - w') ≤ δ / 2 ∧
      M ^ (-w' / 2) ≤ signCoeff d (δ / (2 * M)) / 2 := by
  have hK1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hdK : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hδinv : 1 < δ⁻¹ := one_lt_inv₀ hδ0 |>.2 hδ1
  have hX2 : (2 : ℝ) ≤ 2 + δ⁻¹ := by linarith
  have hX1 : (1 : ℝ) ≤ 2 + δ⁻¹ := by linarith
  have h400 : (1 : ℝ) ≤ 400 * (2 + δ⁻¹) := by linarith
  set K := 2 ^ d with hK
  set X : ℝ := 2 + δ⁻¹ with hX
  have hwK : (K : ℝ) + 2 ≤ w' / 2 := by
    have : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by push_cast; rfl
    rw [hK, this]; linarith
  have hM1 : 1 ≤ (400 * X) ^ K := one_le_pow₀ h400
  have hMge : 400 * X ≤ (400 * X) ^ K := by
    simpa using pow_le_pow_right₀ h400 hK1
  refine ⟨(400 * X) ^ K, hM1, ?_, ?_, ?_⟩
  · have h1 : 400 * X ≤ X ^ 10 := by
      have : X ^ 10 = X * X ^ 9 := by ring
      have h9 : (2 : ℝ) ^ 9 ≤ X ^ 9 := pow_le_pow_left₀ (by norm_num) hX2 9
      nlinarith
    calc (400 * X) ^ K ≤ (X ^ 10) ^ K := pow_le_pow_left₀ (by positivity) h1 K
      _ = X ^ (10 * K) := by rw [← pow_mul]
  · set M := (400 * X) ^ K with hMdef
    have hMpos : 0 < M := by linarith
    have h2 : 2 / δ ≤ M := by
      have : 2 / δ = 2 * δ⁻¹ := by ring
      rw [this]; linarith
    calc M ^ (1 - w') ≤ M ^ (-1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hM1
          linarith
      _ = M⁻¹ := Real.rpow_neg_one M
      _ ≤ (2 / δ)⁻¹ := inv_anti₀ (by positivity) h2
      _ = δ / 2 := inv_div _ _
  · set M := (400 * X) ^ K with hMdef
    have hMpos : 0 < M := by linarith
    have hδ'0 : 0 < δ / (2 * M) := by positivity
    have hδ'1 : δ / (2 * M) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    obtain ⟨hA0, -, hAinv⟩ := signCoeff_bounds d hδ'0 hδ'1
    set A := signCoeff d (δ / (2 * M)) with hAdef
    have e1 : 24 / (δ / (2 * M)) = 48 * M * δ⁻¹ := by field_simp; ring
    rw [e1] at hAinv
    have hδX : δ⁻¹ ≤ X := by linarith
    have h48 : (48 * M * δ⁻¹) ^ K ≤ (48 * X) ^ K * M ^ K := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    have h4d : (4 : ℝ) ^ d ≤ 4 ^ K := pow_le_pow_right₀ (by norm_num) hdK
    have h2K : (2 : ℝ) ≤ 2 ^ K := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK1
    have hchain : 2 * A⁻¹ ≤ M ^ (K + 2) := by
      calc 2 * A⁻¹ ≤ 2 * ((48 * M * δ⁻¹) ^ K * 4 ^ d) := by linarith
        _ ≤ 2 ^ K * ((48 * X) ^ K * M ^ K * 4 ^ K) := by
            apply mul_le_mul h2K _ (by positivity) (by positivity)
            exact mul_le_mul h48 h4d (by positivity) (by positivity)
        _ = (384 * X) ^ K * M ^ K := by
            rw [show (384 : ℝ) * X = 2 * (48 * X) * 4 by ring]
            simp only [mul_pow]; ring
        _ ≤ M * M ^ K := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc (384 * X) ^ K ≤ (400 * X) ^ K :=
                  pow_le_pow_left₀ (by positivity) (by linarith) K
              _ = M := rfl
        _ ≤ M ^ 2 * M ^ K := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
        _ = M ^ (K + 2) := by ring
    have hexp : M ^ (-w' / 2) ≤ M ^ (-((K + 2 : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hM1
      push_cast; linarith
    rw [Real.rpow_neg hMpos.le, Real.rpow_natCast] at hexp
    calc M ^ (-w' / 2) ≤ (M ^ (K + 2))⁻¹ := hexp
      _ ≤ (2 * A⁻¹)⁻¹ := inv_anti₀ (by positivity) hchain
      _ = A / 2 := by field_simp

/-- Pointwise truncation error. -/
lemma clip_err {M t : ℝ} (hM : 0 ≤ M) :
    |t - max (-M) (min t M)| ≤ (if M < |t| then |t| else 0) := by
  by_cases hx : M < |t|
  · simp only [hx, ↓reduceIte]
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at hx ⊢
      have : max (-M) (min t M) = M := by
        rw [min_eq_right hx.le]; exact max_eq_right (by linarith)
      rw [this, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg h] at hx ⊢
      have : max (-M) (min t M) = -M := by
        rw [min_eq_left (by linarith)]; exact max_eq_left (by linarith)
      rw [this, abs_of_nonpos (by linarith)]; linarith
  · simp only [hx, ↓reduceIte]
    have h := not_lt.1 hx
    have : max (-M) (min t M) = t := by
      rw [min_eq_left (le_of_abs_le h |>.trans' le_rfl)]
      exact max_eq_right (neg_le_of_abs_le h)
    simp [this]

lemma clip_abs {M t : ℝ} (hM : 0 ≤ M) : |max (-M) (min t M)| ≤ M := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The positivity step: the test inequality passes to the truncation. -/
lemma test_step {n : ℕ} [NeZero n] (F W ψ : ZMod n → ℝ) {M A a ε : ℝ} (hM : 1 ≤ M)
    (hA : 0 < A) (hψ : ∀ y, 0 ≤ ψ y)
    (h : |(n : ℝ)⁻¹ * ∑ y, F y * ψ y| ≤ a * ((n : ℝ)⁻¹ * ∑ y, W y * ψ y) + ε) :
    |(n : ℝ)⁻¹ * ∑ y, (M⁻¹ * max (-M) (min (F y) M)) * ψ y| ≤
      A * ((n : ℝ)⁻¹ * ∑ y, (A⁻¹ * ((a * W y + (if M < |F y| then |F y| else 0)) / M)) * ψ y) +
        ε / M := by
  have hM0 : 0 < M := by linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set Ei : ZMod n → ℝ := fun y => if M < |F y| then |F y| else 0 with hEi
  set cl : ZMod n → ℝ := fun y => max (-M) (min (F y) M) with hcl
  have e1 : (n : ℝ)⁻¹ * ∑ y, (M⁻¹ * cl y) * ψ y = M⁻¹ * ((n : ℝ)⁻¹ * ∑ y, cl y * ψ y) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _; ring
  have e2 : A * ((n : ℝ)⁻¹ * ∑ y, (A⁻¹ * ((a * W y + Ei y) / M)) * ψ y) =
      M⁻¹ * (a * ((n : ℝ)⁻¹ * ∑ y, W y * ψ y) + (n : ℝ)⁻¹ * ∑ y, Ei y * ψ y) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    field_simp
  rw [e1, e2, abs_mul, abs_of_pos (inv_pos.2 hM0), div_eq_inv_mul, ← mul_add,
    ← mul_le_mul_iff_of_pos_left hM0]
  rw [← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hM0.ne',
    one_mul]
  have hdiff : |(n : ℝ)⁻¹ * ∑ y, (F y - cl y) * ψ y| ≤ (n : ℝ)⁻¹ * ∑ y, Ei y * ψ y := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hn)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.2 hn).le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hψ y)]
    exact mul_le_mul_of_nonneg_right (clip_err hM0.le) (hψ y)
  have hsplit : (n : ℝ)⁻¹ * ∑ y, cl y * ψ y =
      (n : ℝ)⁻¹ * ∑ y, F y * ψ y - (n : ℝ)⁻¹ * ∑ y, (F y - cl y) * ψ y := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro y _; ring
  rw [hsplit]
  calc |(n : ℝ)⁻¹ * ∑ y, F y * ψ y - (n : ℝ)⁻¹ * ∑ y, (F y - cl y) * ψ y|
      ≤ |(n : ℝ)⁻¹ * ∑ y, F y * ψ y| + |(n : ℝ)⁻¹ * ∑ y, (F y - cl y) * ψ y| := abs_sub _ _
    _ ≤ _ := by linarith

end UnboundedDual

open UnboundedDual in
/-- Lemma `unboundeddual` (paper lines 639–658) from the signed testing inequality at the same
degree. -/
theorem unboundedDual_of_signedTesting (m d : ℕ) (w : ℝ) (h : SignedTestingStatement d) :
    UnboundedDualStatement m d w := by
  intro hw1 hw2 hwm hd
  obtain ⟨Cd, hCd⟩ := h
  have hw' : 2 * ((2 : ℝ) ^ d) + 4 < Real.conjExponent w := by
    have : (2 : ℝ) ^ d ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) hd
    linarith
  refine ⟨(2 ^ d) * (10 * 2 ^ d + 10) + (10 * 2 ^ d + 3) * Cd, ?_⟩
  intro p r δ hp hr hδ0 hδ1
  obtain ⟨M, hM1, hMle, hMw, hMA⟩ := exists_M d hw' hδ0 hδ1
  have hMpos : 0 < M := by linarith
  have hδ'0 : 0 < δ / (2 * M) := by positivity
  have hδ'1 : δ / (2 * M) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨hA0, -, hAinv⟩ := signCoeff_bounds d hδ'0 hδ'1
  set A := signCoeff d (δ / (2 * M)) with hAdef
  set a := M * A / 2 with hadef
  have ha0 : 0 < a := by positivity
  have hr1 : (1 : ℝ) ≤ r - 1 := by linarith
  have hδinv : 1 < δ⁻¹ := one_lt_inv₀ hδ0 |>.2 hδ1
  have hX2 : (2 : ℝ) ≤ 2 + δ⁻¹ := by linarith
  have hY2 : (2 : ℝ) ≤ 2 + p + r + δ⁻¹ := by linarith
  have hXY : 2 + δ⁻¹ ≤ 2 + p + r + δ⁻¹ := by linarith
  have hK1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hdK : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  set K := 2 ^ d with hK
  set X : ℝ := 2 + δ⁻¹ with hX
  set Y : ℝ := 2 + p + r + δ⁻¹ with hY
  have hMX : M ≤ X ^ (10 * K) := hMle
  refine ⟨a, (2 + p + (δ / (2 * M))⁻¹ + ((r - 1)⁻¹)⁻¹) ^ Cd, ha0, ?_, ?_, ?_⟩
  · -- the bound on `a⁻¹`
    have e1 : 24 / (δ / (2 * M)) = 48 * M * δ⁻¹ := by field_simp; ring
    rw [e1] at hAinv
    have hainv : a⁻¹ ≤ 2 * A⁻¹ := by
      have : a⁻¹ = 2 * A⁻¹ * M⁻¹ := by rw [hadef]; field_simp
      rw [this]
      have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
      have h0 : 0 ≤ 2 * A⁻¹ := by positivity
      nlinarith
    have h48 : 48 * M * δ⁻¹ ≤ X ^ (10 * K + 7) := by
      have h6 : (48 : ℝ) ≤ X ^ 6 := by
        calc (48 : ℝ) ≤ 2 ^ 6 := by norm_num
          _ ≤ X ^ 6 := pow_le_pow_left₀ (by norm_num) hX2 6
      have hδX : δ⁻¹ ≤ X := by linarith
      calc 48 * M * δ⁻¹ ≤ X ^ 6 * X ^ (10 * K) * X := by
            apply mul_le_mul (mul_le_mul h6 hMX hMpos.le (by positivity)) hδX (by positivity)
              (by positivity)
        _ = X ^ (10 * K + 7) := by ring
    have h4d : (4 : ℝ) ^ d ≤ 4 ^ K := pow_le_pow_right₀ (by norm_num) hdK
    have h2K : (2 : ℝ) ≤ 2 ^ K := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK1
    have h8 : (2 : ℝ) * 4 ^ d ≤ X ^ (3 * K) := by
      calc (2 : ℝ) * 4 ^ d ≤ 2 ^ K * 4 ^ K := mul_le_mul h2K h4d (by positivity) (by positivity)
        _ = 8 ^ K := by rw [← mul_pow]; norm_num
        _ ≤ (X ^ 3) ^ K := by
            apply pow_le_pow_left₀ (by norm_num)
            calc (8 : ℝ) = 2 ^ 3 := by norm_num
              _ ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX2 3
        _ = X ^ (3 * K) := by rw [← pow_mul]
    calc a⁻¹ ≤ 2 * A⁻¹ := hainv
      _ ≤ 2 * ((48 * M * δ⁻¹) ^ K * 4 ^ d) := by linarith
      _ = ((48 * M * δ⁻¹) ^ K) * (2 * 4 ^ d) := by ring
      _ ≤ (X ^ (10 * K + 7)) ^ K * X ^ (3 * K) := by
          apply mul_le_mul (pow_le_pow_left₀ (by positivity) h48 K) h8 (by positivity)
            (by positivity)
      _ = X ^ (K * (10 * K + 10)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ X ^ (K * (10 * K + 10) + (10 * K + 3) * Cd) :=
          pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)
  · -- the bound on `Q`
    have hδ2 : (δ / (2 * M))⁻¹ ≤ Y ^ (10 * K + 2) := by
      rw [inv_div]
      have : 2 * M / δ = 2 * M * δ⁻¹ := by ring
      rw [this]
      have hδX : δ⁻¹ ≤ Y := by linarith
      calc 2 * M * δ⁻¹ ≤ Y * Y ^ (10 * K) * Y := by
            apply mul_le_mul (mul_le_mul hY2 ((hMX).trans (pow_le_pow_left₀ (by linarith) hXY _))
              hMpos.le (by linarith)) hδX (by positivity) (by positivity)
        _ = Y ^ (10 * K + 2) := by ring
    have hb : 2 + p + (δ / (2 * M))⁻¹ + ((r - 1)⁻¹)⁻¹ ≤ Y ^ (10 * K + 3) := by
      rw [inv_inv]
      have h1 : 2 + p + (r - 1) ≤ Y := by linarith
      have h2 : Y ≤ Y ^ (10 * K + 2) := by
        simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Y) (by omega : 1 ≤ 10 * K + 2)
      have h3 : Y * Y ^ (10 * K + 2) ≤ Y ^ (10 * K + 3) := by
        rw [← pow_succ']
      have h4 : 2 * Y ^ (10 * K + 2) ≤ Y * Y ^ (10 * K + 2) :=
        mul_le_mul_of_nonneg_right hY2 (by positivity)
      linarith
    have hbpos : 0 ≤ 2 + p + (δ / (2 * M))⁻¹ + ((r - 1)⁻¹)⁻¹ := by positivity
    calc (2 + p + (δ / (2 * M))⁻¹ + ((r - 1)⁻¹)⁻¹) ^ Cd ≤ (Y ^ (10 * K + 3)) ^ Cd :=
          pow_le_pow_left₀ hbpos hb Cd
      _ = Y ^ ((10 * K + 3) * Cd) := by rw [← pow_mul]
      _ ≤ Y ^ (K * (10 * K + 10) + (10 * K + 3) * Cd) :=
          pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  · intro n _ hnp hno hexp c hc1 hc2 μ χ hμ hEμ hχ u hu W F hW hWn hFn htest
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hβ0 : 0 < (r - 1)⁻¹ := by positivity
    have hβ1 : (r - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
    have h1β : 1 + (r - 1)⁻¹ = Real.conjExponent r := by
      unfold Real.conjExponent; field_simp; ring
    have hr'2 : Real.conjExponent r ≤ 2 := by rw [← h1β]; linarith
    have hr'1 : 1 ≤ Real.conjExponent r := by rw [← h1β]; linarith
    have hww : Real.conjExponent r ≤ Real.conjExponent w := by
      linarith [(by positivity : (0 : ℝ) < 2 ^ d)]
    obtain ⟨hT1, hT2⟩ := truncation_estimates (Finset.univ : Finset (ZMod n))
      Finset.univ_nonempty hr'1 hww hM1 ha0.le F W hFn hWn
    set Ei : ZMod n → ℝ := fun y => if M < |F y| then |F y| else 0 with hEi
    have hEi0 : ∀ y, 0 ≤ Ei y := by
      intro y; simp only [hEi]; split_ifs <;> positivity
    set F₀ : ZMod n → ℝ := fun y => M⁻¹ * max (-M) (min (F y) M) with hF₀
    set W₀ : ZMod n → ℝ := fun y => A⁻¹ * ((a * W y + Ei y) / M) with hW₀
    have hW₀0 : ∀ y, 0 ≤ W₀ y := fun y => by
      have := hW y; have := hEi0 y; simp only [hW₀]; positivity
    have hF₀1 : ∀ y, |F₀ y| ≤ 1 := by
      intro y
      simp only [hF₀]
      rw [abs_mul, abs_of_pos (inv_pos.2 hMpos)]
      calc M⁻¹ * |max (-M) (min (F y) M)| ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left (clip_abs hMpos.le) (inv_pos.2 hMpos).le
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    have hW₀n : avgNorm Finset.univ (1 + (r - 1)⁻¹) W₀ ≤ 1 := by
      rw [h1β]
      have hs0 : 0 < Real.conjExponent r := by linarith
      have e : avgNorm Finset.univ (Real.conjExponent r) W₀ =
          |A⁻¹| * avgNorm Finset.univ (Real.conjExponent r)
            (fun x => (a * W x + Ei x) / M) :=
        Elementary.avgNorm_smul _ hs0 _ _
      rw [e, abs_of_pos (inv_pos.2 hA0)]
      have hexp2 : M ^ (-Real.conjExponent w / Real.conjExponent r) ≤
          M ^ (-Real.conjExponent w / 2) := by
        apply Real.rpow_le_rpow_of_exponent_le hM1
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by linarith) hs0 hr'2
      have haM : a / M = A / 2 := by rw [hadef]; field_simp
      calc A⁻¹ * avgNorm Finset.univ (Real.conjExponent r) (fun x => (a * W x + Ei x) / M)
          ≤ A⁻¹ * (a / M + M ^ (-Real.conjExponent w / Real.conjExponent r)) :=
            mul_le_mul_of_nonneg_left hT2 (inv_pos.2 hA0).le
        _ ≤ A⁻¹ * (A / 2 + A / 2) := by
            apply mul_le_mul_of_nonneg_left _ (inv_pos.2 hA0).le
            rw [haM]; linarith
        _ = 1 := by field_simp; ring
    have htestE : ∀ ψ ∈ Nils d ((2 + p + (δ / (2 * M))⁻¹ + ((r - 1)⁻¹)⁻¹) ^ Cd),
        |(n : ℝ)⁻¹ * ∑ y, F₀ y * ψ (y.val : ℤ)| ≤
          signCoeff d (δ / (2 * M)) * ((n : ℝ)⁻¹ * ∑ y, (1 + W₀ y) * ψ (y.val : ℤ)) +
            Real.exp (-((2 + p + (δ / (2 * M))⁻¹ + ((r - 1)⁻¹)⁻¹) ^ Cd)) := by
      intro ψ hψ
      have h0 := htest ψ hψ
      simp only [E_eq] at h0
      have hψ0 : ∀ y : ZMod n, 0 ≤ ψ (y.val : ℤ) := fun y => (Nils.mem_Icc hψ _).1
      have h2 := test_step F W (fun y => ψ (y.val : ℤ)) (M := M) (A := A) (a := a)
        hM1 hA0 hψ0 h0
      have h3 : A * ((n : ℝ)⁻¹ * ∑ y, W₀ y * ψ (y.val : ℤ)) ≤
          A * ((n : ℝ)⁻¹ * ∑ y, (1 + W₀ y) * ψ (y.val : ℤ)) := by
        apply mul_le_mul_of_nonneg_left _ hA0.le
        apply mul_le_mul_of_nonneg_left _ (inv_pos.2 hn).le
        apply Finset.sum_le_sum; intro y _
        nlinarith [hψ0 y]
      have h4 : Real.exp (-((2 + p + (δ / (2 * M))⁻¹ + ((r - 1)⁻¹)⁻¹) ^ Cd)) / M ≤
          Real.exp (-((2 + p + (δ / (2 * M))⁻¹ + ((r - 1)⁻¹)⁻¹) ^ Cd)) :=
        div_le_self (Real.exp_pos _).le hM1
      exact h2.trans (by linarith)
    have hmain := hCd p (δ / (2 * M)) (r - 1)⁻¹ hp hδ'0 hδ'1 hβ0 hβ1 n hnp hno hexp c hc1 hc2
      μ χ hμ hEμ hχ u hu W₀ F₀ hW₀0 hW₀n hF₀1 htestE
    rw [E_eq]
    set D := cycD c μ χ u with hD
    have hD1 : ∀ y, |D y| ≤ 1 := fun y =>
      abs_cycD_le c μ χ u (fun x => (hμ x).1) hEμ hχ hu y
    have hsplit : (n : ℝ)⁻¹ * ∑ y, F y * D y =
        M * ((n : ℝ)⁻¹ * ∑ y, F₀ y * D y) +
          (n : ℝ)⁻¹ * ∑ y, (F y - M * F₀ y) * D y := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _; ring
    have herr : |(n : ℝ)⁻¹ * ∑ y, (F y - M * F₀ y) * D y| ≤ δ / 2 := by
      have hnorm : (n : ℝ)⁻¹ * ∑ y, |F y - M * F₀ y| ≤ M ^ (1 - Real.conjExponent w) := by
        have := hT1
        unfold avgNorm at this
        simp only [Real.rpow_one, div_one, Finset.card_univ, ZMod.card] at this
        exact this
      rw [abs_mul, abs_of_pos (inv_pos.2 hn)]
      calc (n : ℝ)⁻¹ * |∑ y, (F y - M * F₀ y) * D y|
          ≤ (n : ℝ)⁻¹ * ∑ y, |F y - M * F₀ y| := by
            apply mul_le_mul_of_nonneg_left _ (inv_pos.2 hn).le
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            rw [abs_mul]
            calc |F y - M * F₀ y| * |D y| ≤ |F y - M * F₀ y| * 1 :=
                  mul_le_mul_of_nonneg_left (hD1 y) (abs_nonneg _)
              _ = _ := mul_one _
        _ ≤ δ / 2 := hnorm.trans hMw
    have hM0 : |M * ((n : ℝ)⁻¹ * ∑ y, F₀ y * D y)| ≤ δ / 2 := by
      rw [abs_mul, abs_of_pos hMpos]
      calc M * |(n : ℝ)⁻¹ * ∑ y, F₀ y * D y| ≤ M * (δ / (2 * M)) :=
            mul_le_mul_of_nonneg_left hmain hMpos.le
        _ = δ / 2 := by field_simp
    rw [hsplit]
    calc _ ≤ |M * ((n : ℝ)⁻¹ * ∑ y, F₀ y * D y)| +
          |(n : ℝ)⁻¹ * ∑ y, (F y - M * F₀ y) * D y| := abs_add_le _ _
      _ ≤ δ := by linarith

end MultilinearJumps

end
