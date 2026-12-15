module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Recovery.BasisAdapted
public import MultipleRecurrence.Recovery.ExpansionMain
public import MultipleRecurrence.Tests.Basic

/-! # Property N3: recovery at two sites
Assembly of the paper-facing statement of Property N3 (`n:rec`, paper lines 239-256) from the
library-form basis lemma `exists_positive_basis_of_given_tests` and the expansion lemma
`exists_two_site_expansion`, transported to `Nils` by `positiveCyclicNiltest_iff`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace RecoveryAssembly

/-- The exponent of `2 + v` dominating the composite budget. -/
def budgetExp (C₁ C₂ : ℕ) : ℕ := ((2 + C₁ + 1) * C₁ + C₂ + 1) * C₂

theorem add_nat_le {x w : ℝ} (c m : ℕ) (hw : 2 ≤ w) (hx : x ≤ w ^ m) :
    x + c ≤ w ^ (m + c + 1) := by
  have h1w : 1 ≤ w := by linarith
  have hc : (c : ℝ) ≤ w ^ c :=
    calc (c : ℝ) ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := c)).le
      _ = 2 ^ c := by push_cast; rfl
      _ ≤ w ^ c := pow_le_pow_left₀ (by norm_num) hw c
  have h1 : w ^ m ≤ w ^ (m + c) := pow_le_pow_right₀ h1w (by omega)
  have h2 : w ^ c ≤ w ^ (m + c) := pow_le_pow_right₀ h1w (by omega)
  have h3 : 0 ≤ w ^ (m + c) := by positivity
  calc x + c ≤ 2 * w ^ (m + c) := by linarith
    _ ≤ w * w ^ (m + c) := by nlinarith
    _ = w ^ (m + c + 1) := by rw [pow_succ']

theorem pow_le_pow' {x w : ℝ} (k m : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ w ^ m) :
    x ^ k ≤ w ^ (m * k) :=
  (pow_le_pow_left₀ hx0 hx k).trans_eq (by rw [← pow_mul])

theorem budget_le (C₁ C₂ : ℕ) {v : ℝ} (hv : 2 ≤ v) :
    ((2 * v + 2 + C₁) ^ C₁ + C₂) ^ C₂ ≤ (2 + v) ^ budgetExp C₁ C₂ := by
  have hw : 2 ≤ 2 + v := by linarith
  have h0 : 2 * v + 2 ≤ (2 + v) ^ 2 := by nlinarith
  have h1 := add_nat_le C₁ 2 hw h0
  have h2 := pow_le_pow' C₁ _ (by positivity : (0 : ℝ) ≤ 2 * v + 2 + C₁) h1
  have h3 := add_nat_le C₂ _ hw h2
  exact pow_le_pow' C₂ _ (by positivity) h3

/-- Lifting a cyclic positive test (monotonically) to `Nils`. -/
theorem lift {t t' N : ℕ} [NeZero N] {p p' : ℝ} {f : ZMod N → ℝ}
    (h : PositiveCyclicNiltest.{0} t N p f) (ht : t ≤ t') (hp : p ≤ p') :
    ∃ F ∈ Nils t' p', ∀ x : ZMod N, f x = F (x.val : ℤ) := by
  obtain ⟨F, hF, hf⟩ := positiveCyclicNiltest_iff.1 h
  exact ⟨F, Nils.mono hF ht hp, hf⟩

theorem err_split {N : ℕ} [NeZero N] (a J' S Bt T : ZMod N → ℝ) (M : ℝ)
    (hM : ∀ y, |a y * J' y| ≤ M) :
    |𝔼 y, a y * J' y * (S y - T y)| ≤ M * (𝔼 y, |Bt y - S y|) +
      |(𝔼 y, a y * J' y * T y) - 𝔼 y, a y * J' y * Bt y| := by
  have key : (𝔼 y, a y * J' y * (S y - T y)) =
      (𝔼 y, a y * J' y * (S y - Bt y)) -
        ((𝔼 y, a y * J' y * T y) - 𝔼 y, a y * J' y * Bt y) := by
    simp only [← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl (fun y _ => by ring)
  have h1 : |𝔼 y, a y * J' y * (S y - Bt y)| ≤ M * (𝔼 y, |Bt y - S y|) := by
    rw [Finset.mul_expect]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun y _ => ?_)
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
  rw [key]
  exact (abs_sub _ _).trans (add_le_add h1 le_rfl)

theorem exp_small {v : ℝ} (hv : 2 ≤ v) {P : ℝ} (hP : 2 * v + 2 ≤ P) :
    Real.exp v * Real.exp v * Real.exp (-(2 * P)) + Real.exp (-(2 * v + 2)) / 2 ≤
      Real.exp (-v) := by
  have h1 : Real.exp v * Real.exp v * Real.exp (-(2 * P)) ≤ Real.exp (-(2 * v + 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-v) = Real.exp (-(2 * v + 4)) * Real.exp (v + 4) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 2 ≤ Real.exp (v + 4) := by
    have := Real.add_one_le_exp (v + 4); linarith
  have h4 : 0 < Real.exp (-(2 * v + 4)) := Real.exp_pos _
  have h5 : Real.exp (-(2 * v + 2)) ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith)
  nlinarith

end RecoveryAssembly

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

/-- Property N3 (`n:rec`, paper lines 239–256; [NS] Theorem A). -/
theorem recovery_at_two_sites (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cd : ℕ, ∀ v : ℝ, 2 ≤ v →
    ∀ (N : ℕ) [NeZero N], N.Prime → Odd N → Real.exp ((2 + v) ^ Cd) ≤ N →
    ∀ A J : ZMod N → ℝ, (∀ y, |A y| ≤ Real.exp v) → (∀ y, 0 ≤ J y ∧ J y ≤ Real.exp v) →
    ∀ H₀ : Finset (ZMod N), Real.exp (-v) * N ≤ H₀.card →
    ∀ T : ZMod N → ℤ → ℝ, (∀ h ∈ H₀, T h ∈ Nils (d - 1) v) →
      (∀ h ∈ H₀, Real.exp (-v) < 𝔼 y, A y * J (y + h) * T h (y.val : ℤ)) →
    ∃ H ⊆ H₀, Real.exp (-((2 + v) ^ Cd)) * N ≤ H.card ∧
    ∃ (I K : ℕ) (Ai : Fin I → ℤ → ℝ) (Bj : Fin K → ℤ → ℝ),
      (I : ℝ) ≤ Real.exp ((2 + v) ^ Cd) ∧ (K : ℝ) ≤ Real.exp ((2 + v) ^ Cd) ∧
      (∀ i, Ai i ∈ Nils d ((2 + v) ^ Cd)) ∧ (∀ j, Bj j ∈ Nils d ((2 + v) ^ Cd)) ∧
      (∀ y : ZMod N, ∑ i, Ai i (y.val : ℤ) = 1) ∧ (∀ y : ZMod N, ∑ j, Bj j (y.val : ℤ) = 1) ∧
      ∃ Cc : ZMod N → Fin I → Fin K → ℤ → ℝ,
        (∀ h ∈ H, ∀ i j, Cc h i j ∈ Nils (d - 2) ((2 + v) ^ Cd)) ∧
        ∀ h ∈ H, |𝔼 y, A y * J (y + h) *
          ((∑ i, ∑ j, Ai i (y.val : ℤ) * Bj j ((y + h).val : ℤ) * Cc h i j (y.val : ℤ)) -
            T h (y.val : ℤ))| ≤ Real.exp (-v) := by
  obtain ⟨s, rfl⟩ : ∃ s, d = s + 2 := ⟨d - 2, by omega⟩
  have e1 : s + 2 - 1 = s + 1 := by omega
  have e2 : s + 2 - 2 = s := by omega
  rw [e1, e2]
  obtain ⟨C₁, hC₁, hbasis⟩ := exists_positive_basis_of_given_tests (s + 1)
  obtain ⟨C₂, hC₂, hexp⟩ := exists_two_site_expansion s
  refine ⟨RecoveryAssembly.budgetExp C₁ C₂, ?_⟩
  intro v hv N _ hNp hodd hN A J hA hJ H₀ hH₀ T hT hviol
  have hp₀ : 2 ≤ 2 * v + 2 := by linarith
  have hbud := RecoveryAssembly.budget_le C₁ C₂ hv
  have hPge : 2 * v + 2 ≤ (2 * v + 2 + C₁) ^ C₁ :=
    (by linarith : 2 * v + 2 ≤ 2 * v + 2 + C₁).trans
      (le_self_pow₀ (by linarith [(Nat.cast_nonneg C₁ : (0 : ℝ) ≤ C₁)]) (by omega))
  have hP2 : 2 ≤ (2 * v + 2 + C₁) ^ C₁ := hp₀.trans hPge
  have hPR : (2 * v + 2 + C₁) ^ C₁ ≤ ((2 * v + 2 + C₁) ^ C₁ + C₂) ^ C₂ :=
    ((by linarith [(Nat.cast_nonneg C₂ : (0 : ℝ) ≤ C₂)] :
        (2 * v + 2 + C₁) ^ C₁ ≤ (2 * v + 2 + C₁) ^ C₁ + C₂)).trans
      (le_self_pow₀ (by linarith [(Nat.cast_nonneg C₂ : (0 : ℝ) ≤ C₂)]) (by omega))
  have hNexp : Real.exp (((2 * v + 2 + C₁) ^ C₁ + C₂) ^ C₂) ≤ N :=
    (Real.exp_le_exp.2 hbud).trans hN
  -- positive cyclic tests
  have hF : ∀ h ∈ H₀, PositiveCyclicNiltest.{0} (s + 1) N (2 * v + 2)
      (fun x : ZMod N => T h (x.val : ℤ)) := fun h hh =>
    positiveCyclicNiltest_iff.2 ⟨T h, Nils.mono (hT h hh) le_rfl (by linarith), fun x => rfl⟩
  have hA₀ : ∀ x, |A x| ≤ Real.exp (2 * v + 2) := fun x =>
    (hA x).trans (Real.exp_le_exp.2 (by linarith))
  have hJ₀ : ∀ x, 0 ≤ J x ∧ J x ≤ Real.exp (2 * v + 2) := fun x =>
    ⟨(hJ x).1, (hJ x).2.trans (Real.exp_le_exp.2 (by linarith))⟩
  have hcard₀ : Real.exp (-(2 * v + 2)) * N ≤ H₀.card :=
    le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Nat.cast_nonneg _))
      hH₀
  have hviol₀ : ∀ h ∈ H₀, Real.exp (-(2 * v + 2)) <
      𝔼 n, A n * J (n + h) * (fun x : ZMod N => T h (x.val : ℤ)) n := fun h hh =>
    lt_trans (Real.exp_lt_exp.2 (by linarith)) (hviol h hh)
  obtain ⟨B, hBsub, hw, hclose⟩ := hbasis hp₀ A J hA₀ hJ₀ H₀ hcard₀ _ hF hviol₀
  have hA₁ : ∀ x, |A x| ≤ Real.exp ((2 * v + 2 + C₁) ^ C₁) := fun x =>
    (hA₀ x).trans (Real.exp_le_exp.2 hPge)
  have hJ₁ : ∀ x, 0 ≤ J x ∧ J x ≤ Real.exp ((2 * v + 2 + C₁) ^ C₁) := fun x =>
    ⟨(hJ₀ x).1, (hJ₀ x).2.trans (Real.exp_le_exp.2 hPge)⟩
  obtain ⟨H, hHsub, hHcard, I, Q, hI, hQ, hQsum, U, hU, hdist⟩ :=
    hexp hP2 hodd hNexp A J hA₁ hJ₁ B hw
  refine ⟨H, hHsub.trans hBsub, ?_, I, I, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)) hHcard
    linarith
  choose Ai hAiN hAiEq using fun i => RecoveryAssembly.lift (hQ i) le_rfl hbud
  have hCc : ∀ (h : ZMod N) (i j : Fin I), ∃ F : ℤ → ℝ, h ∈ H →
      (F ∈ Nils s ((2 + v) ^ RecoveryAssembly.budgetExp C₁ C₂) ∧
        ∀ x : ZMod N, U h i j x = F (x.val : ℤ)) := by
    intro h i j
    by_cases hh : h ∈ H
    · obtain ⟨F, hF1, hF2⟩ := RecoveryAssembly.lift (hU h hh i j) le_rfl hbud
      exact ⟨F, fun _ => ⟨hF1, hF2⟩⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose Cc hCc using hCc
  refine ⟨Ai, Ai, ?_, ?_, hAiN, hAiN, ?_, ?_, Cc, fun h hh i j => (hCc h i j hh).1, ?_⟩
  · exact hI.trans (Real.exp_le_exp.2 hbud)
  · exact hI.trans (Real.exp_le_exp.2 hbud)
  · intro y
    rw [← hQsum y]
    exact Finset.sum_congr rfl fun i _ => (hAiEq i y).symm
  · intro y
    rw [← hQsum y]
    exact Finset.sum_congr rfl fun i _ => (hAiEq i y).symm
  · intro h hh
    have hsum : ∀ y : ZMod N, (∑ i, ∑ j, Ai i (y.val : ℤ) * Ai j ((y + h).val : ℤ) *
        Cc h i j (y.val : ℤ)) = ∑ i, ∑ j, Q i y * Q j (y + h) * U h i j y := fun y =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [← hAiEq i y, ← hAiEq j (y + h), ← (hCc h i j hh).2 y]
    have hE : (𝔼 y, A y * J (y + h) * ((∑ i, ∑ j, Ai i (y.val : ℤ) * Ai j ((y + h).val : ℤ) *
        Cc h i j (y.val : ℤ)) - T h (y.val : ℤ))) =
        𝔼 y, A y * J (y + h) * ((∑ i, ∑ j, Q i y * Q j (y + h) * U h i j y) -
          T h (y.val : ℤ)) :=
      Finset.expect_congr rfl fun y _ => by rw [hsum y]
    rw [hE]
    have hM : ∀ y : ZMod N, |A y * J (y + h)| ≤ Real.exp v * Real.exp v := fun y => by
      rw [abs_mul, abs_of_nonneg (hJ (y + h)).1]
      exact mul_le_mul (hA y) (hJ (y + h)).2 (hJ (y + h)).1 (Real.exp_pos _).le
    have hsplit := RecoveryAssembly.err_split A (fun y => J (y + h))
      (fun y => ∑ i, ∑ j, Q i y * Q j (y + h) * U h i j y)
      (fun y => ((B.test h).evalCyclic N (fun _ => y)).re) (fun y => T h (y.val : ℤ))
      _ hM
    have hc := hclose h (hHsub hh)
    have hd := hdist h hh
    have hfin := RecoveryAssembly.exp_small hv hPge
    refine hsplit.trans ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) ?_) hfin
    exact hc

end MultilinearJumps

end
