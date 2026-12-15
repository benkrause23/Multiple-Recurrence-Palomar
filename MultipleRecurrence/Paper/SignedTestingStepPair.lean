module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
public import MultipleRecurrence.Paper.SignedTesting
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.BasecaseOfD1
public import MultipleRecurrence.Analysis.Elementary
public import MultipleRecurrence.Tests.Basic

/-! # The pair correlation bound in the induction step of Lemma `signlem`

Paper lines 612–621: applying Proposition `ad:comparison` (degree `d + 1`) at parameter `q` with
`ε = a`, `f = 1 ± F`, `g = 1 + a(1 + W)` and `J ∈ {F₊, F₋}`, then adding the four inequalities,
gives outside a set of shifts of density at most `4 e^{-q}`, for all `ψ' ∈ Nils_d(q)`,
`|𝔼 F(y) F(y + h) ψ'(y)| ≤ (2a + a²) 𝔼 (1 + W) ψ' + 2 e^{-q}`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace SignedTestingStep

/-- The probability norm of a constant. -/
theorem avgNorm_const {N : ℕ} [NeZero N] {s : ℝ} (hs : 0 < s) (c : ℝ) :
    avgNorm Finset.univ s (fun _ : ZMod N => c) = |c| := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold avgNorm
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul, ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Pointwise inequality combining the four comparison estimates. -/
theorem pointwise_combine (r b w ψ κ : ℝ) (hκ : 0 ≤ κ) (hw : 0 ≤ w) (hψ : 0 ≤ ψ)
    (hb : |b| ≤ 1) :
    r * b * ψ - κ * ((1 + w) * ψ) ≤
      (1 * r - κ * (1 + w)) * max b 0 * ψ + (-1 * r - κ * (1 + w)) * max (-b) 0 * ψ ∧
    -(r * b * ψ) - κ * ((1 + w) * ψ) ≤
      (-1 * r - κ * (1 + w)) * max b 0 * ψ + (1 * r - κ * (1 + w)) * max (-b) 0 * ψ := by
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hZ : 0 ≤ κ * (1 + w) * ψ := by positivity
  rcases le_total 0 b with h0 | h0
  · rw [max_eq_left h0, max_eq_right (by linarith)]
    have := mul_nonneg hZ (sub_nonneg.2 hb2)
    constructor <;> nlinarith
  · rw [max_eq_right h0, max_eq_left (by linarith)]
    have := mul_nonneg hZ (by linarith : 0 ≤ b + 1)
    constructor <;> nlinarith

theorem pair_bound (d : ℕ) (hc : PositiveComparisonStatement (d + 1)) :
    ∃ Cc : ℕ, ∀ (q β a : ℝ), 2 ≤ q → 0 < β → β ≤ 1 → 0 < a → a < 1 →
    ∀ (N : ℕ) [NeZero N], N.Prime → Odd N →
      Real.exp ((2 + q + a⁻¹ + β⁻¹) ^ Cc) ≤ N →
    ∀ W F : ZMod N → ℝ, (∀ y, 0 ≤ W y) → avgNorm Finset.univ (1 + β) W ≤ 1 →
      (∀ y, |F y| ≤ 1) →
    (∀ ψ ∈ Nils (d + 1) ((2 + q + a⁻¹ + β⁻¹) ^ Cc),
      |(N : ℝ)⁻¹ * ∑ y, F y * ψ (y.val : ℤ)| ≤
        a * ((N : ℝ)⁻¹ * ∑ y, (1 + W y) * ψ (y.val : ℤ)) +
          Real.exp (-((2 + q + a⁻¹ + β⁻¹) ^ Cc))) →
    ∃ Bad : Finset (ZMod N), (Bad.card : ℝ) ≤ 4 * Real.exp (-q) * N ∧
      ∀ h ∉ Bad, ∀ ψ' ∈ Nils d q,
        |(N : ℝ)⁻¹ * ∑ y, F y * F (y + h) * ψ' (y.val : ℤ)| ≤
          (2 * a + a ^ 2) * ((N : ℝ)⁻¹ * ∑ y, (1 + W y) * ψ' (y.val : ℤ)) +
            2 * Real.exp (-q) := by
  obtain ⟨Cc, hCc⟩ := hc (by omega)
  refine ⟨Cc, ?_⟩
  intro q β a hq hβ0 hβ1 ha0 ha1 N _ hNp hNo hN W F hW hWn hF hT
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hexp3 : (3 : ℝ) ≤ Real.exp q := by
    have := Real.add_one_le_exp q
    linarith
  have hκ : 0 ≤ 2 * a + a ^ 2 := by positivity
  -- linearity helpers
  have lin2 : ∀ (A B : ZMod N → ℝ) (k : ℝ),
      (N : ℝ)⁻¹ * ∑ y, (A y - k * B y) = (N : ℝ)⁻¹ * ∑ y, A y - k * ((N : ℝ)⁻¹ * ∑ y, B y) := by
    intro A B k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have add2 : ∀ (A B : ZMod N → ℝ),
      (N : ℝ)⁻¹ * ∑ y, (A y + B y) = (N : ℝ)⁻¹ * ∑ y, A y + (N : ℝ)⁻¹ * ∑ y, B y := by
    intro A B
    rw [Finset.sum_add_distrib]; ring
  have summono : ∀ A B : ZMod N → ℝ, (∀ y, A y ≤ B y) →
      (N : ℝ)⁻¹ * ∑ y, A y ≤ (N : ℝ)⁻¹ * ∑ y, B y := fun A B h =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) (inv_pos.2 hNpos).le
  -- the norm of `g`
  have hgn : avgNorm Finset.univ (1 + β) (fun y => 1 + a * (1 + W y)) ≤ Real.exp q := by
    have e : (fun y => 1 + a * (1 + W y)) = fun y => (1 + a) + a * W y := by
      funext y; ring
    rw [e]
    have h1 := Elementary.avgNorm_add_le (Finset.univ : Finset (ZMod N)) (s := 1 + β)
      (by linarith) (fun _ => 1 + a) (fun y => a * W y)
    rw [avgNorm_const (by linarith), Elementary.avgNorm_smul _ (by linarith)] at h1
    rw [abs_of_pos (by linarith), abs_of_pos ha0] at h1
    have : a * avgNorm Finset.univ (1 + β) W ≤ a * 1 := mul_le_mul_of_nonneg_left hWn ha0.le
    linarith
  -- one application of the comparison
  have comp : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ J : ZMod N → ℝ, (∀ y, 0 ≤ J y ∧ J y ≤ 1) →
      ∃ Bad : Finset (ZMod N), (Bad.card : ℝ) ≤ Real.exp (-q) * N ∧
        ∀ h ∉ Bad, ∀ ψ' ∈ Nils d q,
          (N : ℝ)⁻¹ * ∑ y, (s * F y - (2 * a + a ^ 2) * (1 + W y)) * J (y + h) *
            ψ' (y.val : ℤ) ≤ Real.exp (-q) := by
    intro s hs J hJ
    have hsF : ∀ y, |s * F y| ≤ 1 := by
      intro y; rcases hs with rfl | rfl <;> simp [hF y]
    have hf : ∀ y, 0 ≤ 1 + s * F y ∧ 1 + s * F y ≤ Real.exp q := by
      intro y
      obtain ⟨h1, h2⟩ := abs_le.1 (hsF y)
      exact ⟨by linarith, by linarith⟩
    have hJ' : ∀ y, 0 ≤ J y ∧ J y ≤ Real.exp q := fun y =>
      ⟨(hJ y).1, (hJ y).2.trans (by linarith)⟩
    have hg : ∀ y, 0 ≤ 1 + a * (1 + W y) := fun y => by have := hW y; positivity
    have hprem : ∀ ψ ∈ Nils (d + 1) ((2 + q + a⁻¹ + β⁻¹) ^ Cc),
        𝔼 y, ((1 + s * F y) - (1 + a * (1 + W y))) * ψ (y.val : ℤ) ≤
          Real.exp (-((2 + q + a⁻¹ + β⁻¹) ^ Cc)) := by
      intro ψ hψ
      have h := hT ψ hψ
      rw [E_eq]
      have e : ∀ y, ((1 + s * F y) - (1 + a * (1 + W y))) * ψ (y.val : ℤ) =
          s * (F y * ψ (y.val : ℤ)) - a * ((1 + W y) * ψ (y.val : ℤ)) := fun y => by ring
      simp_rw [e]
      rw [lin2 (fun y => s * (F y * ψ (y.val : ℤ))) (fun y => (1 + W y) * ψ (y.val : ℤ)) a]
      have e2 : (N : ℝ)⁻¹ * ∑ y, s * (F y * ψ (y.val : ℤ)) =
          s * ((N : ℝ)⁻¹ * ∑ y, F y * ψ (y.val : ℤ)) := by
        rw [← Finset.mul_sum]; ring
      simp only [e2]
      rcases hs with rfl | rfl
      · have := le_abs_self ((N : ℝ)⁻¹ * ∑ y, F y * ψ (y.val : ℤ)); linarith
      · have := neg_le_abs ((N : ℝ)⁻¹ * ∑ y, F y * ψ (y.val : ℤ)); linarith
    obtain ⟨Bad, hBc, hBad⟩ := hCc q β a hq hβ0 hβ1 ha0 ha1 N hNp hNo hN
      (fun y => 1 + s * F y) (fun y => 1 + a * (1 + W y)) J hf
      (fun y => hJ' y) hg (by simpa using hgn) hprem
    refine ⟨Bad, hBc, ?_⟩
    intro h hh ψ' hψ'
    have hψ'' : ψ' ∈ Nils (d + 1 - 1) q := by simpa using hψ'
    have key := hBad h hh ψ' hψ''
    rw [E_eq] at key
    refine le_trans (summono _ _ (fun y => ?_)) key
    have hpt : s * F y - (2 * a + a ^ 2) * (1 + W y) ≤
        (1 + s * F y) - (1 + a) * (1 + a * (1 + W y)) := by
      nlinarith [mul_nonneg ha0.le (hW y)]
    have hψ0 := (Nils.mem_Icc hψ' (y.val : ℤ)).1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpt (hJ (y + h)).1) hψ0
  -- the four applications
  have hFp : ∀ y, 0 ≤ max (F y) 0 ∧ max (F y) 0 ≤ 1 := fun y =>
    ⟨le_max_right _ _, max_le (abs_le.1 (hF y)).2 zero_le_one⟩
  have hFm : ∀ y, 0 ≤ max (-F y) 0 ∧ max (-F y) 0 ≤ 1 := fun y =>
    ⟨le_max_right _ _, max_le (by linarith [(abs_le.1 (hF y)).1]) zero_le_one⟩
  obtain ⟨B1, hB1c, hB1⟩ := comp 1 (Or.inl rfl) (fun y => max (F y) 0) hFp
  obtain ⟨B2, hB2c, hB2⟩ := comp (-1) (Or.inr rfl) (fun y => max (-F y) 0) hFm
  obtain ⟨B3, hB3c, hB3⟩ := comp (-1) (Or.inr rfl) (fun y => max (F y) 0) hFp
  obtain ⟨B4, hB4c, hB4⟩ := comp 1 (Or.inl rfl) (fun y => max (-F y) 0) hFm
  refine ⟨B1 ∪ B2 ∪ B3 ∪ B4, ?_, ?_⟩
  · have h1 := Finset.card_union_le (B1 ∪ B2 ∪ B3) B4
    have h2 := Finset.card_union_le (B1 ∪ B2) B3
    have h3 := Finset.card_union_le B1 B2
    have : ((B1 ∪ B2 ∪ B3 ∪ B4).card : ℝ) ≤ B1.card + B2.card + B3.card + B4.card := by
      exact_mod_cast (h1.trans (by omega))
    nlinarith
  · intro h hh ψ' hψ'
    simp only [Finset.mem_union, not_or] at hh
    obtain ⟨⟨⟨hh1, hh2⟩, hh3⟩, hh4⟩ := hh
    have I1 := hB1 h hh1 ψ' hψ'
    have I2 := hB2 h hh2 ψ' hψ'
    have I3 := hB3 h hh3 ψ' hψ'
    have I4 := hB4 h hh4 ψ' hψ'
    have hψ0 : ∀ y : ZMod N, 0 ≤ ψ' (y.val : ℤ) := fun y => (Nils.mem_Icc hψ' _).1
    have hb : ∀ y, |F (y + h)| ≤ 1 := fun y => hF _
    have pw := fun y : ZMod N => pointwise_combine (F y) (F (y + h)) (W y) (ψ' (y.val : ℤ))
      (2 * a + a ^ 2) hκ (hW y) (hψ0 y) (hb y)
    have L1 : (N : ℝ)⁻¹ * ∑ y, (F y * F (y + h) * ψ' (y.val : ℤ) -
        (2 * a + a ^ 2) * ((1 + W y) * ψ' (y.val : ℤ))) ≤ 2 * Real.exp (-q) := by
      have := add2 (fun y => (1 * F y - (2 * a + a ^ 2) * (1 + W y)) * max (F (y + h)) 0 *
          ψ' (y.val : ℤ)) (fun y => (-1 * F y - (2 * a + a ^ 2) * (1 + W y)) *
          max (-F (y + h)) 0 * ψ' (y.val : ℤ))
      have h2 := summono _ _ (fun y => (pw y).1)
      linarith
    have L2 : (N : ℝ)⁻¹ * ∑ y, (-(F y * F (y + h) * ψ' (y.val : ℤ)) -
        (2 * a + a ^ 2) * ((1 + W y) * ψ' (y.val : ℤ))) ≤ 2 * Real.exp (-q) := by
      have := add2 (fun y => (-1 * F y - (2 * a + a ^ 2) * (1 + W y)) * max (F (y + h)) 0 *
          ψ' (y.val : ℤ)) (fun y => (1 * F y - (2 * a + a ^ 2) * (1 + W y)) *
          max (-F (y + h)) 0 * ψ' (y.val : ℤ))
      have h2 := summono _ _ (fun y => (pw y).2)
      linarith
    rw [lin2 (fun y => F y * F (y + h) * ψ' (y.val : ℤ))
      (fun y => (1 + W y) * ψ' (y.val : ℤ))] at L1
    have L2' : (N : ℝ)⁻¹ * ∑ y, (-(F y * F (y + h) * ψ' (y.val : ℤ)) -
        (2 * a + a ^ 2) * ((1 + W y) * ψ' (y.val : ℤ))) =
        -((N : ℝ)⁻¹ * ∑ y, F y * F (y + h) * ψ' (y.val : ℤ)) -
          (2 * a + a ^ 2) * ((N : ℝ)⁻¹ * ∑ y, (1 + W y) * ψ' (y.val : ℤ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    rw [L2'] at L2
    rw [abs_le]
    constructor <;> linarith

end SignedTestingStep

end MultilinearJumps

end
