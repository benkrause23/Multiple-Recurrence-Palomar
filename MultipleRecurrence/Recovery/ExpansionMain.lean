module

public import OAI.Combinatorics.Progressions.Linear.ShiftFailurePositiveBasis
public import OAI.Combinatorics.Progressions.Estimates.CommonPositivePartitionRefinement
public import OAI.Combinatorics.Progressions.Estimates.AxisCompression
public import MultipleRecurrence.Recovery.ExpansionPartners

/-! # The two-site expansion from a positive shift basis

`exists_two_site_expansion` is the expansion of Property N3 (recovery at two sites) in library form:
for a positive shift basis `B` for an arbitrary bounded `a` and weight `J`, with an adapted weight
function, a dense set of the shifts of `B` carries a two-site expansion of the tests `B.test h`
over a partition of unity. It re-derives, without the comparison hypothesis and without ending in
`False`, the chain `exists_native_detector_contradiction` and below
(vendor/openai-math, Apache-2.0). -/

@[expose] public section

open OAI.Erdos3 OAI.Erdos3.PositiveShiftBasis OAI.Erdos3.RationalFilteredNilmanifold
open scoped BigOperators TensorProduct
open Module

namespace MultilinearJumps

namespace RecoveryExpansion

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.NativeDetectorContradictionSpec`
(vendor/openai-math, Apache-2.0). -/
def NativeDetectorExpansionSpec (s C : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
    (B : PositiveShiftBasis.{0} (s + 1) N q a J)
    (w : Fin B.dim → ℕ),
    (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
    ∀ {p p₁ p₂ K M beta₁ beta₂ : ℝ},
      2 ≤ p → 2 ≤ p₁ → 2 ≤ p₂ → q ≤ p → p₁ ≤ p → p₂ ≤ p →
      0 < K → 0 < M → 0 < beta₁ → 0 < beta₂ →
      (∀ n, ‖(a n : ℂ)‖ ≤ M) →
      (∀ n, ‖(J n : ℂ)‖ ≤ K) →
      2 / beta₁ ≤ Real.exp p → 2 / beta₂ ≤ Real.exp p →
      let eta := Real.exp (-(2 * q + 2))
      (1 + 4 * K ^ 2 / (beta₁ ^ 2 * (eta / 4) ^ 2)) *
        (1 + 4 / (beta₂ ^ 2 * (eta * beta₁ / 8) ^ 2)) ≤ Real.exp p →
      NativeModelDetector (s + 1 + 1) N p₁
        (shiftTestingSeminorm (fun n => (J n : ℂ)) B.testingFamily) K M beta₁ (eta / 4) →
      (∀ f ∈ nativeCyclicFunctions (s + 1 + 1) N p₁,
        NativeModelDetector (s + 1 + 1) N p₂
          (shiftTestingSeminorm f (translatedTestFamily B.testingFamily))
          1 K beta₂ (eta * beta₁ / 8)) →
      (∀ n, |J n| ≤ Real.exp p) →
      Real.exp ((p + C) ^ C) ≤ N → ExpOut B ((p + C) ^ C)


/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.exists_native_detector_contradiction`
(vendor/openai-math, Apache-2.0). -/
theorem exists_native_detector_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeDetectorExpansionSpec s C := by
  classical
  obtain ⟨C, hC, hcontra⟩ := exists_two_site_model_expansion s
  refine ⟨C, hC, ?_⟩
  dsimp only [NativeDetectorExpansionSpec]
  intro N _ q a J B w hw p p₁ p₂ K M beta₁ beta₂ hp hp₁ hp₂ hqp hp₁p hp₂p
    hK hM hbeta₁ hbeta₂ ha hb hcoeff₁ hcoeff₂ hlength hdetect₁ hdetect₂ hJ hN
  have hdata := exists_shift_native_two_site_models (by omega : 1 ≤ s + 1 + 1) hp₁ hp₂
    B.testingFamily B.testingFamily_norm_le
    (fun n => (a n : ℂ)) (fun n => (J n : ℂ))
    hK hM hbeta₁ hbeta₂ (Real.exp_pos _) ha hb hdetect₁ hdetect₂
  obtain ⟨n, _, f, F, coeff, ea, m, _, g, G, coeff', eb,
    hfirst, hsecond, hcoeff, hcoeff', herr, _, _, htotal⟩ := hdata
  have hvalues (i : Fin n) : (fun x => (F i).test.evalCyclic N (fun _ => x)) = f i :=
    funext (fun x => ((F i).eval x).symm)
  have herr' : shiftTestingSeminorm (fun n => (J n : ℂ)) B.testingFamily ea +
      ∑ i, ‖coeff i‖ * shiftTestingSeminorm
        (fun x => (F i).test.evalCyclic N (fun _ => x))
        (translatedTestFamily B.testingFamily) (eb i) ≤ Real.exp (-(2 * q + 2)) := by
    simpa only [hvalues] using herr
  have htotal' : (Fintype.card (Σ i, Fin (m i)) : ℝ) ≤ Real.exp p := by
    apply htotal.trans
    simpa only [one_pow, mul_one] using hlength
  exact hcontra B w hw (fun i => (F i).model) (fun i j => (G i j).model)
    (fun i => (F i).test) (fun i j => (G i j).test) ea eb coeff coeff'
    hfirst hsecond hp hqp (hcoeff.trans hcoeff₁) (fun i => (hcoeff' i).trans hcoeff₂)
    (fun i => (F i).complexity.mono hp₁p) (fun i j => (G i j).complexity.mono hp₂p)
    (fun i => (F i).norm) (fun i j => (G i j).norm) herr' htotal' hJ hN

/-- **The two-site expansion from a positive shift basis.** Adapted from
`OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction` (vendor/openai-math,
Apache-2.0): `a` is an arbitrary function bounded by `exp p`, and the comparison hypothesis is
replaced by the expansion it was used to contradict. -/
theorem exists_two_site_expansion_aux (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p →
    Real.exp ((p + C) ^ C) ≤ N →
    ∀ a J : ZMod N → ℝ, (∀ x, |a x| ≤ Real.exp p) → (∀ x, 0 ≤ J x ∧ J x ≤ Real.exp p) →
    ∀ B : PositiveShiftBasis.{0} (s + 1) N p a J,
      (∃ weight : Fin B.dim → ℕ, ∀ i, B.model.filtration.layer i =
        Submodule.span ℚ (B.model.basis '' {j | i ≤ weight j})) →
      ExpOut B ((p + C) ^ C) := by
  obtain ⟨D, _, hdetectors⟩ := exists_bounded_testingFamily_native_detectors (s + 1)
  obtain ⟨E, _, hcontra⟩ := exists_native_detector_expansion s
  let Y : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Y + Polynomial.C D) ^ D + Polynomial.C E) ^ E)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN a J ha hJ B ⟨w, hw⟩
  have hJnorm (x) : ‖(J x : ℂ)‖ ≤ Real.exp p := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hJ x).1] using (hJ x).2
  have hJabs (x) : |J x| ≤ Real.exp p := by
    rw [abs_of_nonneg (hJ x).1]
    exact (hJ x).2
  have haM (x) : ‖(a x : ℂ)‖ ≤ Real.exp (p + 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (ha x).trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨p₁, p₂, beta₁, beta₂, hpwide, hp₁, hp₂, hp₁wide, hp₂wide,
    hbeta₁, hbeta₂, hcoeff₁, hcoeff₂, hlength, hdet₁, hdet₂⟩ :=
    hdetectors B hp le_rfl (fun x => (J x : ℂ)) hJnorm
  have hcost : ((p + D) ^ D + E) ^ E ≤ (p + C) ^ C := by
    simpa [Y, Polynomial.eval₂_pow] using hbudget p (by linarith)
  have hmain := hcontra B w hw (hp.trans hpwide) hp₁ hp₂ hpwide hp₁wide hp₂wide
    (Real.exp_pos _) (Real.exp_pos _) hbeta₁ hbeta₂ haM hJnorm
    hcoeff₁ hcoeff₂ hlength hdet₁ hdet₂ (fun x => (hJabs x).trans
      (Real.exp_le_exp.mpr hpwide)) ((Real.exp_le_exp.mpr hcost).trans hN)
  exact hmain.mono hcost


end RecoveryExpansion

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

/-- **Two-site expansion from a positive shift basis** (Property N3 in library form): for a
positive shift basis for a bounded `a` against a bounded nonnegative weight `J`, with an adapted
weight function on its model, a dense subset `H` of its shifts carries, for each `h ∈ H`, an
expansion of the real part of the test `B.test h` over a partition of unity into positive
degree-`s + 2` nilsequences, with positive degree-`s` coefficients, up to mean error
`exp (-(2 p))`. Adapted from `OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction`
and the wrappers below it (vendor/openai-math, Apache-2.0), with the comparison hypothesis
dropped. -/
theorem exists_two_site_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p → Odd N →
    Real.exp ((p + C) ^ C) ≤ N →
    ∀ a J : ZMod N → ℝ, (∀ x, |a x| ≤ Real.exp p) → (∀ x, 0 ≤ J x ∧ J x ≤ Real.exp p) →
    ∀ B : PositiveShiftBasis.{0} (s + 1) N p a J,
      (∃ weight : Fin B.dim → ℕ, ∀ i, B.model.filtration.layer i =
        Submodule.span ℚ (B.model.basis '' {j | i ≤ weight j})) →
    ∃ H ⊆ B.shifts, Real.exp (-((p + C) ^ C)) * N ≤ H.card ∧
    ∃ (I : ℕ) (A : Fin I → ZMod N → ℝ), (I : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      (∀ i, PositiveCyclicNiltest.{0} (s + 2) N ((p + C) ^ C) (A i)) ∧ (∀ x, ∑ i, A i x = 1) ∧
      ∃ U : ZMod N → Fin I → Fin I → ZMod N → ℝ,
        (∀ h ∈ H, ∀ i j, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (U h i j)) ∧
        ∀ h ∈ H, 𝔼 x, |((B.test h).evalCyclic N (fun _ => x)).re -
          ∑ i, ∑ j, A i x * A j (x + h) * U h i j x| ≤ Real.exp (-(2 * p)) := by
  obtain ⟨C, hC, h⟩ := RecoveryExpansion.exists_two_site_expansion_aux s
  refine ⟨C, hC, ?_⟩
  intro N _ p hp _ hN a J ha hJ B hw
  exact h hp hN a J ha hJ B hw

end MultilinearJumps

end
