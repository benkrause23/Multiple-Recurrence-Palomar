module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MultipleRecurrence.Nilseq.Motion
public import OAI.Combinatorics.Progressions.Estimates.UnconditionalStepDrop
public import OAI.Combinatorics.Progressions.Estimates.ControlledAdaptedRebase
public import OAI.Combinatorics.Progressions.Polynomial.PolynomialDensityBudget

/-!
# Property N4 layer: `sym_main`

Lemma B.1 of [AP] with individual side lengths, in the form of the source (lines 205-211): the
library step-drop theorem `exists_translated_step_drop`, applied after the controlled adapted
rebase `exists_controlled_adapted_rebase`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

open NilpotentLieFiltration in
/-- Lemma B.1 of [AP] with individual side lengths, in the form of the source (lines 205-211):
no adapted basis is assumed; the splitting is expressed in an adapted basis `M.basis` of
controlled height (`exists_controlled_adapted_rebase`).
Library: `exists_translated_step_drop` + `exists_controlled_adapted_rebase`. -/
theorem sym_main (s : ℕ) (hs : 1 ≤ s) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ), 0 ≤ p → (Fintype.card σ : ℝ) ≤ p →
      ∀ (T : D.Niltest (fun _ : σ => 1)), T.ComplexityLE p →
      ∀ (η : L →ₗ[ℚ] ℚ), (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
        T.observable (z • x) =
          CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            T.observable x) →
      ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ →
      ∃ M : D.AdaptedModelData, M.model.GeometryComplexityLE ((p + C) ^ C) ∧
        D.filtration.ControlledSymbolFactorization M.basis M.weight M.layers η
          (fun i => (lengths i : ℝ)) (T.symbol M.basis M.weight M.layers) ((p + C) ^ C) := by
  obtain ⟨c₁, hc₁, hstep⟩ := exists_translated_step_drop s hs
  obtain ⟨c₂, hc₂, hrebase⟩ := RationalFilteredNilmanifold.exists_controlled_adapted_rebase
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C c₂) ^ c₂ + Polynomial.C c₁) ^ c₁)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ d _ _ _ _ D p hp hσ T hT η hη hvert origin lengths hlen hlarge hbias
  obtain ⟨M, H, hH, hbase, hgeom, hcomp, hfreq⟩ := hrebase D hp hT.1
  have hp1 : 0 ≤ (p + c₂) ^ c₂ := hp.trans hbase
  have hbud : (((p + c₂) ^ c₂ + c₁) ^ c₁) ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hle : ((p + c₂) ^ c₂ + c₁) ^ c₁ ≤ (p + C) ^ C := hbud
  let T' := M.rebaseNiltest H hH T
  have hmain := hstep M.model M.weight M.model_layers ((p + c₂) ^ c₂) hp1 (hσ.trans hbase) T'
    (hcomp T hT) (η) (hfreq η hη)
    (M.rebaseNiltest_vertical H hH T η hvert) origin lengths hlen
    (fun i => (Real.exp_le_exp.mpr (by
      have : (((p + c₂) ^ c₂ + c₁) ^ c₁) ≤ (p + C) ^ C := hle
      exact this)).trans (hlarge i))
    ((Real.exp_le_exp.mpr (neg_le_neg hbase)).trans hbias)
  refine ⟨M, hgeom.mono M.model (by
    have h2 : (p + c₂) ^ c₂ ≤ ((p + c₂) ^ c₂ + c₁) ^ c₁ := by
      have h1 : (p + c₂) ^ c₂ ≤ (p + c₂) ^ c₂ + c₁ := by
        have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
        linarith
      have h3 : (1 : ℝ) ≤ (p + c₂) ^ c₂ + c₁ := by
        have : (2 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
        linarith
      calc _ ≤ _ := h1
        _ ≤ _ := le_self_pow₀ h3 (by omega)
    exact h2.trans hle), ?_⟩
  exact ControlledSymbolFactorization.mono D.filtration M.basis M.weight M.layers hmain hle
    (fun i => by exact_mod_cast hlen i)

end MultilinearJumps.Nilseq

end
