module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import OAI.Combinatorics.Progressions.Nilpotent.NiltestVerticalBounds
public import OAI.Combinatorics.Progressions.Dynamics.VerticalDecompositionBudget
public import MultipleRecurrence.Nilseq.ResidueMean

/-! # Property N4 layer: one vertical mode

The vertical Fourier approximation step of `motion_residue_mode`: a one-bounded Lipschitz function
whose conditional means on two boxes differ by `3/4 e^{-t}` has a single vertical mode whose
conditional means differ by a controlled amount. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators NNReal

set_option linter.style.longLine false

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

namespace W62A

section Vertical

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

theorem condMean_sum {r : ℕ} (ω₀ : Var → ZMod r) (q : AMap D.filtration)
    (B : Finset (Var → ℤ)) {J : Type*} (t : Finset J) (v : J → D.Space → ℂ) :
    condMean r ω₀ (fun x => ∑ j ∈ t, v j x) q B = ∑ j ∈ t, condMean r ω₀ (v j) q B := by
  unfold condMean
  exact Finset.expect_sum_comm _ _ _

theorem norm_condMean_sub_le {r : ℕ} (ω₀ : Var → ZMod r) (q : AMap D.filtration)
    (B : Finset (Var → ℤ)) (f g : D.Space → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x, ‖f x - g x‖ ≤ δ) :
    ‖condMean r ω₀ f q B - condMean r ω₀ g q B‖ ≤ δ := by
  unfold condMean
  rw [← Finset.expect_sub_distrib]
  exact norm_expect_le_of_forall _ _ hδ fun v _ => h _

theorem norm_condMean_le {r : ℕ} (ω₀ : Var → ZMod r) (q : AMap D.filtration)
    (B : Finset (Var → ℤ)) (f : D.Space → ℂ) (h : ∀ x, ‖f x‖ ≤ 1) :
    ‖condMean r ω₀ f q B‖ ≤ 1 := by
  unfold condMean
  exact norm_expect_le_of_forall _ _ zero_le_one fun v _ => h _

theorem exp_neg_four_le : Real.exp (-4) ≤ 1 / 8 := by
  have h1 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have h2 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have h3 : (9 : ℝ) ≤ Real.exp 4 := by rw [h2]; nlinarith
  rw [Real.exp_neg]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem vertical_mode_step {t : ℝ} (ht : 2 ≤ t) (hD : D.GeometryComplexityLE t)
    (G : D.Space → ℂ)
    (hGl : letI := D.metricSpace; LipschitzWith (Real.toNNReal (Real.exp t)) G)
    (hGb : ∀ x, ‖G x‖ ≤ 1) (r : ℕ) (ω₀ : Var → ZMod r) (q : AMap D.filtration)
    (B₀ B₁ : Finset (Var → ℤ))
    (hθ : Real.exp (-t) * (3 / 4) ≤ ‖condMean r ω₀ G q B₀ - condMean r ω₀ G q B₁‖) :
    ∃ (η : L →ₗ[ℚ] ℚ) (Fχ : D.Space → ℂ),
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ verticalDecompositionBudget (t + 4)) ∧
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
        Fχ (z • x) = CircleFourier.character
          ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x) ∧
      (letI := D.metricSpace; LipschitzWith (Real.toNNReal (Real.exp t)) Fχ) ∧
      (∀ x, ‖Fχ x‖ ≤ 1) ∧
      Real.exp (-t) / 2 * Real.exp (-verticalDecompositionBudget (t + 4)) ≤
        ‖condMean r ω₀ Fχ q B₀ - condMean r ω₀ Fχ q B₁‖ := by
  classical
  have hp : (0 : ℝ) ≤ t + 4 := by linarith
  have hD' : D.GeometryComplexityLE (t + 4) :=
    RationalFilteredNilmanifold.GeometryComplexityLE.mono D hD (by linarith)
  set δ : ℝ := Real.exp (-(t + 4)) with hδdef
  have hδ : 0 < δ := Real.exp_pos _
  have hδp : δ⁻¹ ≤ Real.exp (t + 4) := by
    rw [hδdef, Real.exp_neg, inv_inv]
  have hK : ((Real.toNNReal (Real.exp t) : ℝ≥0) : ℝ) ≤ Real.exp (t + 4) := by
    rw [Real.coe_toNNReal _ (Real.exp_pos t).le]
    exact Real.exp_le_exp.mpr (by linarith)
  let := D.metricSpace
  obtain ⟨J, inst, η, v, hcard, hheight, hv, hchar, -, herr⟩ :=
    D.exists_controlled_vertical_decomposition hp hD' G (Real.toNNReal (Real.exp t)) 1 hGl
      (fun x => by simpa using hGb x) hK δ hδ hδp
  let := inst
  have hδε : 2 * δ ≤ Real.exp (-t) / 4 := by
    have e : δ = Real.exp (-t) * Real.exp (-4) := by
      rw [hδdef, ← Real.exp_add]; ring_nf
    have h4 := exp_neg_four_le
    have h5 := Real.exp_pos (-t)
    rw [e]
    nlinarith
  set ε := Real.exp (-t) with hε
  have hS : ∀ b : Finset (Var → ℤ), ‖condMean r ω₀ (fun x => ∑ j, v j x) q b -
      condMean r ω₀ G q b‖ ≤ δ := fun b =>
    norm_condMean_sub_le D ω₀ q b _ _ hδ.le herr
  have hsum : ε / 2 ≤ ∑ j, ‖condMean r ω₀ (v j) q B₀ - condMean r ω₀ (v j) q B₁‖ := by
    have e1 : condMean r ω₀ (fun x => ∑ j, v j x) q B₀ - condMean r ω₀ (fun x => ∑ j, v j x) q B₁ =
        ∑ j, (condMean r ω₀ (v j) q B₀ - condMean r ω₀ (v j) q B₁) := by
      rw [condMean_sum, condMean_sum, Finset.sum_sub_distrib]
    have e2 : ‖∑ j, (condMean r ω₀ (v j) q B₀ - condMean r ω₀ (v j) q B₁)‖ ≤
        ∑ j, ‖condMean r ω₀ (v j) q B₀ - condMean r ω₀ (v j) q B₁‖ := norm_sum_le _ _
    have e3 : ‖condMean r ω₀ G q B₀ - condMean r ω₀ G q B₁‖ ≤
        ‖condMean r ω₀ (fun x => ∑ j, v j x) q B₀ - condMean r ω₀ (fun x => ∑ j, v j x) q B₁‖ +
          ‖condMean r ω₀ (fun x => ∑ j, v j x) q B₀ - condMean r ω₀ G q B₀‖ +
          ‖condMean r ω₀ (fun x => ∑ j, v j x) q B₁ - condMean r ω₀ G q B₁‖ := by
      have : condMean r ω₀ G q B₀ - condMean r ω₀ G q B₁ =
          (condMean r ω₀ (fun x => ∑ j, v j x) q B₀ - condMean r ω₀ (fun x => ∑ j, v j x) q B₁) -
          (condMean r ω₀ (fun x => ∑ j, v j x) q B₀ - condMean r ω₀ G q B₀) +
          (condMean r ω₀ (fun x => ∑ j, v j x) q B₁ - condMean r ω₀ G q B₁) := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le
        (condMean r ω₀ (fun x => ∑ j, v j x) q B₀ - condMean r ω₀ (fun x => ∑ j, v j x) q B₁)
        (condMean r ω₀ (fun x => ∑ j, v j x) q B₀ - condMean r ω₀ G q B₀)
      linarith
    have := hS B₀
    have := hS B₁
    rw [e1] at e3
    linarith
  have hJne : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    have : ε / 2 ≤ 0 := by simpa using hsum
    have := Real.exp_pos (-t)
    simp only [hε] at *
    linarith
  have hcpos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset J))
    (f := fun _ => ε / 2 / Fintype.card J)
    (g := fun j => ‖condMean r ω₀ (v j) q B₀ - condMean r ω₀ (v j) q B₁‖)
    Finset.univ_nonempty (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcpos.ne']
      exact hsum)
  refine ⟨η j, v j, fun i => hheight j i, hchar j, (hv j).1, fun x => by simpa using (hv j).2 x, ?_⟩
  refine le_trans ?_ hj
  have hε0 : 0 ≤ ε / 2 := by have := Real.exp_pos (-t); simp only [hε]; positivity
  rw [Real.exp_neg, ← one_div, mul_one_div]
  exact div_le_div_of_nonneg_left hε0 hcpos hcard

end Vertical

end W62A

end MultilinearJumps.Nilseq

end
