module

public import OAI.Combinatorics.Progressions.Estimates.FactoredPositiveShiftContradiction
public import MultipleRecurrence.Recovery.ExpansionPrepared

/-! # The factored positive-shift expansion, without the comparison hypothesis

Adapted from `OAI.Erdos3.PositiveShiftBasis.FactoredPositiveShiftContradictionSpec` and
`exists_factored_positive_shift_contradiction` (vendor/openai-math, Apache-2.0). The test `a` is an
arbitrary function (the library uses `f₁ - (1 + ε) f₂`), and the expansion on the shifts of the
common factorization is returned instead of being contradicted. -/

@[expose] public section

open OAI.Erdos3 OAI.Erdos3.PositiveShiftBasis OAI.Erdos3.RationalFilteredNilmanifold
open scoped BigOperators TensorProduct
open Module NilpotentLieFiltration

namespace MultilinearJumps

namespace RecoveryExpansion

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.FactoredPositiveShiftContradictionSpec`
(vendor/openai-math, Apache-2.0): no comparison, no violation, `a` arbitrary; the conclusion is the
expansion of the tests on the shifts of the factorization `F`. -/
def FactoredExpansionSpec (s C Dexp : ℕ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q a J)
      {L M : Fin B.count → Type}
      [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
      [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
      (D : ∀ j, RationalFilteredNilmanifold (L j) (s + 1) (d j))
      (E : ∀ j, RationalFilteredNilmanifold (M j) (s + 1 + 1) (e j))
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] (E j).filtration.squareLieSubalgebra)]
      [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] (E j).filtration.squareLieSubalgebra)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] (E j).filtration.squareLieSubalgebra)]
      [∀ j, T2Space (ℝ ⊗[ℚ] (E j).filtration.squareLieSubalgebra)]
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] ((E j).filtration.squareLieSubalgebra ⧸
        (E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
      [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((E j).filtration.squareLieSubalgebra ⧸
        (E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((E j).filtration.squareLieSubalgebra ⧸
        (E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
      [∀ j, T2Space (ℝ ⊗[ℚ] ((E j).filtration.squareLieSubalgebra ⧸
        (E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
      (Y : ∀ j, (E j).SquareModelData)
      (A : ∀ j, (D j).Niltest (fun _ : Unit => 1))
      (R : ZMod N → ∀ j, (Y j).quotientModel.Niltest (fun _ : Unit => 1))
      (anchor : ZMod N) (H : Finset (ZMod N)) {p : ℝ}
      (F : B.CommonFactorization D (fun j => (Y j).quotientModel) A R anchor H p),
      H ⊆ B.shifts → 2 ≤ p → q ≤ p →
      (∀ j, (D j).GeometryComplexityLE p) → (∀ j, (E j).GeometryComplexityLE p) →
      (∀ j, (Y j).fullModel.GeometryComplexityLE p) →
      (∀ j, (Y j).quotientModel.GeometryComplexityLE p) →
      (∀ j i k, rationalLogHeight ((E j).basis.repr ((Y j).basis i) k) ≤ p) →
      ∀ (g₀ : ∀ j, (E j).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (branches : Fin B.count → Bool × Bool)
        (η γ : ZMod N → ∀ j, (E j).RealGroup)
        (rSq : ZMod N → ∀ j,
          (E j).filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1)),
        (∀ h ∈ F.shifts, ∀ j, γ h j ∈ (E j).realLattice) →
        (∀ h ∈ F.shifts, ∀ j i, |((E j).basis.baseChange ℝ).repr (η h j).coord i| ≤ Real.exp p) →
        (∀ h ∈ F.shifts, ∀ j (x : Unit → ℤ),
          (E j).filtration.realSquareFstHom
            ((E j).filtration.squareFiltration.realification.polynomialOrbitEval
              (fun _ => 1) x (rSq h j)) =
              (η h j)⁻¹ * (E j).filtration.realification.polynomialOrbitEval (fun _ => 1)
                (x + fun _ => cyclicBranchOffset h (branches j).1) (g₀ j) * (γ h j)⁻¹ ∧
          (E j).filtration.realSquareSndHom
            ((E j).filtration.squareFiltration.realification.polynomialOrbitEval
              (fun _ => 1) x (rSq h j)) =
              (E j).filtration.realification.polynomialOrbitEval (fun _ => 1)
                (x + fun _ => cyclicBranchOffset anchor (branches j).2) (g₀ j)) →
        (∀ h ∈ F.shifts, ∀ j, (R h j).orbit =
          (E j).filtration.squareFiltration.realQuotientPolynomialOrbit
            ((E j).filtration.squareFiltration.layerIdeal (s + 1 + 1)) (t := s + 1) le_rfl (rSq h
                j)) →
        Real.exp ((productExpansionBudget p + 2) ^ Dexp) ≤ N →
        ExpansionData s N ((productExpansionBudget p + C) ^ C) (Real.exp (-(2 * q))) F.shifts
          (fun h x => ((B.test h).evalCyclic N (fun _ => x)).re)


/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.exists_factored_positive_shift_contradiction`
(vendor/openai-math, Apache-2.0): the expansion of the prepared level is transported to the tests
`B.test h` on the shifts of the factorization. -/
theorem exists_factored_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ Dexp : ℕ, 2 ≤ Dexp ∧ FactoredExpansionSpec s C Dexp := by
  classical
  obtain ⟨C₁, _, hmodels⟩ := exists_common_refiltered_expansion s 1
  obtain ⟨C, hC, Dexp, hDexp, hprep⟩ := exists_prepared_expansion s 1 C₁ 1
  refine ⟨C, hC, Dexp, hDexp, ?_⟩
  dsimp only [FactoredExpansionSpec]
  intro N _ q a J B L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E _ _ _ _ _ _ _ _ Y A R
    anchor H p F hH hp hqp hD hE hYfull hYquot hYheight g₀ branches η γ rSq hγ hη hnorm horbit hN
  let t := productExpansionBudget p
  let Q := fun j => (Y j).quotientModel
  let T := B.anchoredFactors D Q
  let fixed := optionFactors B.model D
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨ht, hpt, _⟩ := productExpansionBudget_bounds hp0
  have hpt' : p ≤ t + 2 := by dsimp [t]; linarith
  obtain ⟨U, _, _, _, n, _, Q₀, _, _, _, _, cost, hcost, hcostb, hexp⟩ :=
    hmodels B D Q A R anchor H F hp hqp hD hYquot
  obtain ⟨S, hSsame, hS, hpositive, hinvariant⟩ := F.exists_test_extension hH hqp
  obtain ⟨κ, slow, middle, rat, hκ, hfactor, hslow, hrat, hzero, hcoeff⟩ := F.exists_factor_family
  let g : ∀ i, (fixed i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)
    | none => (B.test anchor).orbit
    | some j => (A j).orbit
  let gT (h : ZMod N) : ∀ i, (T i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1) :=
    fun i => (anchoredOptionReferenceData (D := T) (B.test h) (B.test anchor) A (R h) i).orbit
  let branch (_h : ZMod N) (j : Fin B.count) : Fin 2 := if (branches j).1 then 1 else 0
  have hbranch (h : ZMod N) (j) :
      (h.val : ℤ) - ((branch h j).val : ℤ) * N = cyclicBranchOffset h (branches j).1 := by
    cases hb : (branches j).1 <;> simp [branch, cyclicBranchOffset, hb]
  have hcurrent (h) (hh : h ∈ F.shifts) : gT h none = (S h).orbit := by
    rw [hSsame h hh]
    rfl
  have hother (h) (_hh : h ∈ F.shifts) (i) :
      gT h (some i) = sumOrbits fixed Q g (fun j => (R h j).orbit) i := by
    rcases i with (_ | j) | j <;> rfl
  have hnormal (h) (hh : h ∈ F.shifts) (j) (x : Unit → ℤ) :
      (E j).filtration.realSquareFstHom
        ((E j).filtration.squareFiltration.realification.polynomialOrbitEval
          (fun _ => 1) x (rSq h j)) =
          (η h j)⁻¹ * (E j).filtration.realification.polynomialOrbitEval (fun _ => 1)
            (x + fun _ => (h.val : ℤ) - ((branch h j).val : ℤ) * N) (g₀ j) * (γ h j)⁻¹ ∧
      (E j).filtration.realSquareSndHom
        ((E j).filtration.squareFiltration.realification.polynomialOrbitEval
          (fun _ => 1) x (rSq h j)) =
          (E j).filtration.realification.polynomialOrbitEval (fun _ => 1)
            (x + fun _ => cyclicBranchOffset anchor (branches j).2) (g₀ j) := by
    simpa only [hbranch] using hnorm h hh j x
  have hslow' (h) (hh : h ∈ F.shifts) :
      (pi T).filtration.PolynomialSlowBound (pi T).basis (fun _ : Unit => 1)
        (fun _ => (N : ℝ)) (Real.exp ((t + 2) ^ 1)) (slow h) := by
    apply (pi T).filtration.polynomialSlowBound_mono (pi T).basis (fun _ : Unit => 1)
      (fun _ => (N : ℝ)) (fun _ => by exact_mod_cast NeZero.pos N)
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using hpt')) (slow h)
    exact hslow h hh
  have hcount : (B.count : ℝ) ≤ p :=
    (Nat.cast_le.mpr B.count_le_dim).trans (B.geometry.1.trans hqp)
  have hcount' : (Fintype.card (Fin B.count) : ℝ) ≤ t := by
    simpa only [Fintype.card_fin] using hcount.trans hpt
  have hfixedCount : (Fintype.card (Option (Fin B.count)) : ℝ) ≤ t := by
    simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    dsimp [t, productExpansionBudget]
    nlinarith [sq_nonneg (2 * p + 4)]
  have hfixed (i) : (fixed i).GeometryComplexityLE t := by
    rcases i with _ | j
    · exact B.geometry.mono B.model (hqp.trans hpt)
    · exact (hD j).mono (D j) hpt
  have hdata := hprep E (fun j => (Y j).basis) (fun j => (Y j).weight) (fun j => (Y j).layers)
    (fun j => (Y j).grid) (fun j => (Y j).grid_pos) (fun j => (Y j).inner) (fun j => (Y j).outer)
    fixed B.model F.subalgebra U Q₀ F.denominator ht hcount' hfixedCount
    (fun j => (hE j).mono (E j) hpt) (fun j => (hYfull j).mono (Y j).fullModel hpt)
    (fun j i k => (hYheight j i k).trans hpt) hfixed hcost hcostb hexp
    g g₀ (fun j => cyclicBranchOffset anchor (branches j).2) N hN
    F.frequency F.frequency_zero S (fun h => (hS h).mono hpt) hpositive hinvariant
    F.shifts gT branch η γ rSq (fun h j => (R h j).orbit) hcurrent hother hγ
    (fun h hh j i => (hη h hh j i).trans (Real.exp_le_exp.mpr (by simpa only [pow_one] using hpt')))
    hnormal horbit slow middle rat κ hκ hfactor hslow' hrat hcoeff hzero
  refine (hdata.congr ?_).mono le_rfl ?_
  · intro h hh x
    exact congrArg (fun T => (T.evalCyclic N (fun _ => x)).re) (hSsame h hh)
  · exact Real.exp_le_exp.mpr (by linarith)

end RecoveryExpansion

end MultilinearJumps

end
