module

public import OAI.Combinatorics.Progressions.Linear.ShiftFailurePositiveBasis
public import OAI.Combinatorics.Progressions.Estimates.CommonPositivePartitionRefinement
public import MultipleRecurrence.Recovery.BasisCommon

/-! # A positive shift basis from given tests, keeping closeness to them

The library builds a `PositiveShiftBasis` only from the failure of a shift bound, forgetting how
close the projected tests are to the violating ones.  Here the tests `F h` are given, and the basis
is built by the same argument through `exists_common_model_positive_basis_close`, which keeps the
estimate `‖𝔼 weight·T - 𝔼 weight·S‖ ≤ exp (-p) / 2`. -/

@[expose] public section

open OAI.Erdos3
open scoped BigOperators TensorProduct

namespace MultilinearJumps

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

namespace RecoveryBasis

/-- Adapted from `OAI.Erdos3.exists_positive_basis_of_shift_failure` (vendor/openai-math,
Apache-2.0): the violating tests are given rather than chosen, and closeness is kept. -/
theorem exists_basis_given_tests (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
    ∀ a J : ZMod N → ℝ, (∀ x, |a x| ≤ Real.exp p) → (∀ x, 0 ≤ J x ∧ J x ≤ Real.exp p) →
    ∀ H : Finset (ZMod N), Real.exp (-p) * N ≤ H.card →
    ∀ F : ZMod N → ZMod N → ℝ, (∀ h ∈ H, PositiveCyclicNiltest.{0} s N p (F h)) →
      (∀ h ∈ H, Real.exp (-p) < 𝔼 n, a n * J (n + h) * F h n) →
    ∃ B : PositiveShiftBasis.{0} s N ((p + C) ^ C) a J, B.shifts ⊆ H ∧
      ∀ h ∈ B.shifts, |𝔼 n, a n * J (n + h) * F h n -
        𝔼 n, a n * J (n + h) * ((B.test h).evalCyclic N (fun _ => n)).re| ≤ Real.exp (-p) / 2 := by
  classical
  obtain ⟨c, _, hmodels⟩ := exists_common_model_positive_basis_close s
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + 2) ^ 2 + 3 + 2 * X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C c) ^ c + X + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp a J ha hJ H hHcard F hF hviolation
  have hHne : H.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < Real.exp (-p) * N := by
      have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      positivity
    exact_mod_cast this.trans_le hHcard
  obtain ⟨h₁, hh₁⟩ := hHne
  let pick (h : ZMod N) := if h ∈ H then h else h₁
  have hpick (h : ZMod N) : pick h ∈ H := by
    dsimp only [pick]
    split_ifs with hh
    · exact hh
    · exact hh₁
  let F' : ZMod N → ZMod N → ℝ := fun h => F (pick h)
  have hF' (h : ZMod N) : PositiveCyclicNiltest.{0} s N p (F' h) := hF _ (hpick h)
  have hpickh (h : ZMod N) (hh : h ∈ H) : pick h = h := ite_eq_left hh
  let R := fun h => Classical.choice ((hF' h).model_nonempty hp)
  let L := fun h => (R h).L
  let : ∀ h, LieRing (L h) := fun h => (R h).lie
  let : ∀ h, LieAlgebra ℚ (L h) := fun h => (R h).algebra
  let : ∀ h, TopologicalSpace (ℝ ⊗[ℚ] L h) := fun h => (R h).topology
  let : ∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L h) := fun h => (R h).topologicalAdd
  let : ∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L h) := fun h => (R h).continuousSMul
  let : ∀ h, T2Space (ℝ ⊗[ℚ] L h) := fun h => (R h).hausdorff
  let t := raisedNiltestBudget p + 2 * p + 2
  have hraised : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  have hrt : raisedNiltestBudget p ≤ t := by dsimp [t]; linarith
  have hwt : 2 * p ≤ t := by dsimp [t]; linarith
  have hpt : p ≤ t := (le_raisedNiltestBudget p).trans hrt
  have ht : 0 ≤ t := hp.trans hpt
  have hbud : t + (t + c) ^ c + p + 2 ≤ (p + C) ^ C := by
    simpa [T, X, t, raisedNiltestBudget, Polynomial.eval₂_pow] using hbudget p hp
  have hcomp : (t + c) ^ c ≤ (p + C) ^ C := by linarith
  have hloss : p + (t + c) ^ c ≤ (p + C) ^ C := by linarith
  have hhalf : Real.exp (-((p + C) ^ C)) ≤ Real.exp (-p) / 2 := by
    have hpow : 0 ≤ (t + c) ^ c := by positivity
    exact (Real.exp_le_exp.mpr (by linarith : -((p + C) ^ C) ≤ -p - 1)).trans
      (exp_sub_one_le_half_exp (-p))
  let weight : ZMod N → ZMod N → ℂ := fun h n => ((a n * J (n + h) : ℝ) : ℂ)
  have hw (h n : ZMod N) : ‖weight h n‖ ≤ Real.exp t := by
    dsimp only [weight]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ _).1]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul (ha n) (hJ _).2 (hJ _).1 (Real.exp_pos p).le
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp t := Real.exp_le_exp.mpr hwt
  have hv (h) (hh : h ∈ H) : Real.exp (-p) <
      (𝔼 n, weight h n * (R h).test.evalCyclic N (fun _ => n)).re := by
    change Real.exp (-p) < (𝔼 n, ((a n * J (n + h) : ℝ) : ℂ) *
      (R h).test.evalCyclic N (fun _ => n)).re
    rw [real_shift_weighted_mean]
    simpa only [← (R h).eval, F', hpickh h hh] using hviolation h hh
  obtain ⟨h₀, _, E, hE, m, H', eta, U, S, hm, hsubH, hH', hlarge', hresult⟩ :=
    hmodels (fun h => (R h).model) (fun h => (R h).test) H ⟨h₁, hh₁⟩ ht
      (Real.exp_le_exp.mpr (neg_le_neg hpt))
      (fun h => (R h).complexity.mono hrt) (fun h _ => (R h).positive) weight
      (fun h _ n => hw h n) hv
  have hdensity : Real.exp (-((p + C) ^ C)) * N ≤ (H'.card : ℝ) := by
    calc
      _ ≤ Real.exp (-(p + (t + c) ^ c)) * N :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hloss)) (Nat.cast_nonneg N)
      _ = Real.exp (-((t + c) ^ c)) * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((t + c) ^ c)) * H.card :=
        mul_le_mul_of_nonneg_left hHcard (Real.exp_pos _).le
      _ ≤ H'.card := hlarge'
  refine ⟨{
    L := L h₀
    lie := inferInstance
    algebra := inferInstance
    dim := (R h₀).dim
    topology := inferInstance
    topologicalAdd := inferInstance
    continuousSMul := inferInstance
    hausdorff := inferInstance
    model := E
    geometry := hE.mono E hcomp
    count := m
    count_le_dim := hm
    shifts := H'
    shifts_nonempty := hH'
    shifts_large := hdensity
    frequency := eta
    mode := U
    test := S
    frequency_height := ?_
    mode_complexity := ?_
    mode_orbit := ?_
    mode_norm := ?_
    mode_vertical := ?_
    mode_bias := ?_
    independent := ?_
    test_positive := ?_
    test_complexity := ?_
    test_invariant := ?_
    test_violation := ?_ }, hsubH, ?_⟩
  · exact fun h hh j i => ((hresult h hh).1 j i).trans hcomp
  · exact fun h hh j => ((hresult h hh).2.1 j).1.mono hcomp
  · exact fun h hh j => ((hresult h hh).2.1 j).2.1
  · exact fun h hh j => ((hresult h hh).2.1 j).2.2
  · exact fun h hh => (hresult h hh).2.2.1
  · intro h hh j
    have hc := (Real.exp_le_exp.mpr (neg_le_neg hcomp)).trans_lt ((hresult h hh).2.2.2.1 j)
    have he : (𝔼 n, weight h n * (U h j).evalCyclic N (fun _ => n)) =
        𝔼 n, (U h j).evalCyclic N (fun _ => n) * (a n : ℂ) * (J (n + h) : ℂ) := by
      apply Finset.expect_congr rfl
      intro n _
      dsimp only [weight]
      rw [Complex.ofReal_mul]
      ring
    simpa only [he] using hc
  · exact fun h hh => (hresult h hh).2.2.2.2.1
  · exact fun h hh => (hresult h hh).2.2.2.2.2.1
  · exact fun h hh => (hresult h hh).2.2.2.2.2.2.1.mono hcomp
  · exact fun h hh => (hresult h hh).2.2.2.2.2.2.2.1
  · intro h hh
    have hv' := hhalf.trans_lt (hresult h hh).2.2.2.2.2.2.2.2.1
    simpa only [weight, real_shift_weighted_mean] using hv'
  · intro h hh
    have hc := (hresult h hh).2.2.2.2.2.2.2.2.2
    have hhH : h ∈ H := hsubH hh
    have e1 : (𝔼 n, weight h n * (R h).test.evalCyclic N (fun _ => n)).re =
        𝔼 n, a n * J (n + h) * F h n := by
      change (𝔼 n, ((a n * J (n + h) : ℝ) : ℂ) * (R h).test.evalCyclic N (fun _ => n)).re = _
      rw [real_shift_weighted_mean]
      apply Finset.expect_congr rfl
      intro n _
      have := (R h).eval n
      simp only [F', hpickh h hhH] at this
      rw [this]
    have e2 : (𝔼 n, weight h n * (S h).evalCyclic N (fun _ => n)).re =
        𝔼 n, a n * J (n + h) * ((S h).evalCyclic N (fun _ => n)).re :=
      real_shift_weighted_mean a J _ h
    have key : |𝔼 n, a n * J (n + h) * F h n -
        𝔼 n, a n * J (n + h) * ((S h).evalCyclic N (fun _ => n)).re| ≤ Real.exp (-p) / 2 := by
      rw [← e1, ← e2, ← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans (hc.trans ?_)
      have := Real.exp_le_exp.mpr (neg_le_neg hpt)
      linarith
    exact key

end RecoveryBasis

end MultilinearJumps

end
