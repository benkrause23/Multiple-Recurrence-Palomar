module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MultipleRecurrence.Nilseq.SymMain
public import MultipleRecurrence.Nilseq.TauQuant
public import MultipleRecurrence.Nilseq.SplitSymbolCore

/-! # Property N4 layer: `motion_split_symbol`, lift from symbols to full maps

The symbol factorization `X = E P R` of `q` (with `P` in a graded subalgebra `W`) lifts to a
full-map splitting `q = e p r` with `e, r` normalized, `e` slow, `r` rational and `p` in `exp V_W`
(library `exists_pointwise_refiltered_splitting`).
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace W62B

/-- from the symbol factorization to a full-map splitting (library `exists_pointwise_refiltered_splitting`) -/
theorem lift_core (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ) (hw : AdaptedBasis D w) (t : ℝ),
      2 ≤ t → D.GeometryComplexityLE t → ∀ (q : AMap D.filtration), q.Normalized →
      ∀ (P : ℝ), t ≤ P → ∀ (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (u : Fin d → D.filtration.AssociatedGraded),
      0 < l → (l : ℝ) ≤ Real.exp P → Submodule.span ℚ (Set.range u) = W.toSubmodule →
      BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hw) w W.toSubmodule →
      (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hw).repr (u i) j) ≤ P) →
      ∀ (A : Var → ℝ), (∀ i, Real.exp ((P + 1 + 2) ^ C) ≤ A i) →
      D.filtration.SymbolFactorizationIn D.basis w hw A
        (D.filtration.realPolynomialSymbolHom D.basis w hw (fun _ => 1) q) P l W →
      ∃ (m : ℕ) (E Φ R : AMap D.filtration), 0 < m ∧ (m : ℝ) ≤ Real.exp ((P + 1 + 2) ^ C) ∧
        E * Φ * R = q ∧ E.Normalized ∧ R.Normalized ∧ E.IsSlow D.basis A (Real.exp ((P + 1 + 2) ^ C)) ∧
        Φ.InExp (MGSub.ofGraded D.filtration W) ∧ R.IsRational D.basis m := by
  obtain ⟨C, hC, hsplit⟩ := NilpotentLieFiltration.exists_pointwise_refiltered_splitting s 1
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D w hw t ht hgeo q hqn P htP l W u hl hlP hu hW hh A hA hfac
  obtain ⟨E, Pm, R, hprod, hE, hR, hP⟩ := hfac
  have hP0 : 0 ≤ P := by linarith
  have hApos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le (Real.exp_pos _) (hA i)
  have hd : (d : ℝ) ≤ P := hgeo.1.trans htP
  have hslow : D.filtration.SymbolSlowBound D.basis w hw (fun _ : Var => 1) A
      (Real.exp ((P + 1 + 2) ^ 1)) E := by
    apply D.filtration.symbolSlowBound_mono D.basis w hw (fun _ : Var => 1) A hApos _ E hE
    apply Real.exp_le_exp.mpr
    rw [pow_one]; linarith
  obtain ⟨m, e₀, p₀, r₀, q', hm, hmp, hlm, hepr, hq', hmap, hq0, hvalues, he, hr, he0, hr0⟩ :=
    hsplit D.filtration D.basis w hw (fun _ : Var => 1) (fun _ => Nat.zero_lt_one)
      (fun _ : Unit => W) (fun _ => u) (fun _ => hu) (fun _ => hW) ⌈Real.exp P⌉₊ l (P + 1)
      (one_le_ceil_exp P) hl (by linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (ceil_exp_le_exp_add_one hP0)
      (hlP.trans (Real.exp_le_exp.mpr (by linarith)))
      (fun i j k => rationalHeightLE_ceil_exp ((hgeo.2.2.1 i j k).trans htP))
      (fun _ i k => rationalHeightLE_ceil_exp (hh i k)) A hA q hqn (fun _ => E) (fun _ => Pm)
      (fun _ => R) (fun _ => hprod)
      (fun _ => (D.filtration.mem_real_symbolPointwiseSubalgebra_iff_values D.basis w hw
        (fun _ => 1) W _).mp hP) (fun _ => hslow) (fun _ => hR)
  refine ⟨m, e₀, p₀, r₀, hm, hmp, hepr, he0, hr0, he, ?_, ⟨hm, hr⟩⟩
  intro α
  have hcoef := ((D.filtration.realGradedRefiltration (⨅ _ : Unit, W)).adapted_iff_coefficients
    (fun _ : Var => 1) q').mp hq' α
  have hco : coefficients (p₀.coord : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α =
      ((coefficients q' α : D.filtration.realGradedRefiltrationSubalgebra (⨅ _ : Unit, W)) :
        ℝ ⊗[ℚ] L) := by
    rw [← hmap, coefficients_map]; rfl
  by_cases hα : α = 0
  · subst hα
    have h0 : coefficients q' 0 = 0 := hq0
    have : coefficients (p₀.coord : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) 0 = 0 := by
      rw [hco, h0]; rfl
    change coefficients (p₀.coord : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) 0 ∈ _
    rw [this]; exact Submodule.zero_mem _
  · have hmem := (D.filtration.mem_realGradedRefiltration_layer (⨅ _ : Unit, W) _ _).mp hcoef
    have hiInf : (⨅ _ : Unit, W) = W := iInf_const
    generalize ((coefficients q' α : D.filtration.realGradedRefiltrationSubalgebra (⨅ _ : Unit, W)) :
      ℝ ⊗[ℚ] L) = v at hmem hco
    rw [hiInf] at hmem
    change coefficients (p₀.coord : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α ∈ _
    rw [hco]
    have hU : (MGSub.ofGraded D.filtration W).U α = D.filtration.gradedRefiltrationLayer W (deg α) := by
      simp [MGSub.ofGraded, MGSub.pointwise, hα]
    change _ ∈ ((MGSub.ofGraded D.filtration W).U α).baseChange ℝ
    rw [hU]
    exact hmem

end W62B

end MultilinearJumps.Nilseq

end
