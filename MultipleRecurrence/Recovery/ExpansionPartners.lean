module

public import OAI.Combinatorics.Progressions.Estimates.NativeDetectorContradiction
public import MultipleRecurrence.Recovery.ExpansionFactored

/-! # Partner, pair and two-site levels of the expansion

Adapted from `OAI.Erdos3.PositiveShiftBasis.NativePartnerContradictionSpec`,
`NativePartnerPairContradictionSpec`, `TwoSiteModelContradictionSpec` and their `exists_...`
theorems (vendor/openai-math, Apache-2.0): `a` is an arbitrary function, there is no comparison
hypothesis, and the conclusion is `ExpOut B ((p + C) ^ C)` instead of `False`. -/

@[expose] public section

open OAI.Erdos3 OAI.Erdos3.PositiveShiftBasis OAI.Erdos3.RationalFilteredNilmanifold
open scoped BigOperators TensorProduct
open Module NilpotentLieFiltration CircleFourier

namespace MultilinearJumps

namespace RecoveryExpansion

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.NativePartnerContradictionSpec`
(vendor/openai-math, Apache-2.0). -/
def NativePartnerExpansionSpec (s C : ℕ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q a J) (w : Fin B.dim → ℕ),
      (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
      ∀ {L : (Fin B.count × Bool) → Type}
        [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : (Fin B.count × Bool) → ℕ}
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
        (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1 + 1) (d i))
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
        [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
        [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)))]
        (T : ∀ i, (D i).Niltest (fun _ : Unit => 1)) (H : Finset (ZMod N)),
      H ⊆ B.shifts → ∀ {p : ℝ}, 2 ≤ p → q ≤ p → Real.exp (-p) * N ≤ (H.card : ℝ) →
      (∀ i, (T i).ComplexityLE p) → (∀ i, (T i).normBound ≤ 1) →
      ∀ χ : ∀ i, (D i).RealGroup → CircleFourier.Circle,
      (∀ i z, z ∈ (D i).filtration.realification.subgroup (s + 1 + 1) → ∀ x,
        (T i).observable (z • x) = character (χ i z) * (T i).observable x) →
      (∀ h ∈ H, ∀ j, Real.exp (-p) ≤ ‖𝔼 n,
        (B.mode h j).evalCyclic N (fun _ => n) * (T (j, true)).evalCyclic N (fun _ => n) *
          (T (j, false)).evalCyclic N (fun _ => n + h)‖) →
      Real.exp ((p + C) ^ C) ≤ N → ExpOut B ((p + C) ^ C)

/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.exists_native_partner_contradiction`
(vendor/openai-math, Apache-2.0). -/
theorem exists_native_partner_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativePartnerExpansionSpec s C := by
  classical
  obtain ⟨k, _, hfactor⟩ := exists_prescribed_common_factorization (s + 1) (by omega)
  obtain ⟨C₂, _, d, _, hexpn⟩ := exists_factored_expansion s
  let X : Polynomial ℕ := Polynomial.X
  let V := (X + Polynomial.C k) ^ k
  let P := X + 2 + V
  let Z := (2 * P + 4) ^ 2 + P + 4
  let Z' := (2 * P + 4) ^ 2 + P + 2 + Polynomial.C C₂
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Z' ^ C₂ + Z ^ d + V + P)
  refine ⟨C, hC, ?_⟩
  dsimp only [NativePartnerExpansionSpec]
  intro N _ q a J B w hw L _ _ dims _ _ _ _ D _ _ _ _ _ _ _ _ T H
    hH p hp hqp hsize hTc hTn χ hvertical hcorrelation hN
  have hp0 : 0 ≤ p := by linarith
  let v := (p + k) ^ k
  let r := p + 2 + v
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hvr : v ≤ r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  have hbud : (productExpansionBudget r + C₂) ^ C₂ + (productExpansionBudget r + 2) ^ d + v + r ≤
      (p + C) ^ C := by
    have heq : productExpansionBudget r + 2 = (2 * r + 4) ^ 2 + r + 4 := by
      dsimp [productExpansionBudget]
      ring
    have heq' : productExpansionBudget r + C₂ = (2 * r + 4) ^ 2 + r + 2 + C₂ := rfl
    rw [heq, heq']
    simpa [Z, Z', P, V, X, r, v, Polynomial.eval₂_pow] using hbudget p hp0
  have hb0 := (productExpansionBudget_bounds hr0).1
  have hcut0 : 0 ≤ (productExpansionBudget r + 2) ^ d := by positivity
  have hcut1 : 0 ≤ (productExpansionBudget r + C₂) ^ C₂ := by positivity
  have hvC : v ≤ (p + C) ^ C := by linarith
  have hrC : r ≤ (p + C) ^ C := by linarith
  have hcutC : (productExpansionBudget r + 2) ^ d ≤ (p + C) ^ C := by linarith
  have hcutC' : (productExpansionBudget r + C₂) ^ C₂ ≤ (p + C) ^ C := by linarith
  obtain ⟨Y, hYfull, hYquot, hYheight, anchor, _, branches, A, R, η, γ, rSq, _, hR, ⟨F⟩⟩ :=
    hfactor B w hw D T H hH hp hqp hsize hTc hTn χ hvertical hcorrelation
      ((Real.exp_le_exp.mpr hvC).trans hN)
  let G := F.mono hvr
  have hdata := hexpn B (fun j => (Y (j, true)).quotientModel) (fun j => D (j, false))
    (fun j => Y (j, false)) A R anchor H G hH hr (hqp.trans hpr)
    (fun j => (hYquot (j, true)).mono (Y (j, true)).quotientModel hvr)
    (fun j => (hTc (j, false)).1.mono (D (j, false)) hpr)
    (fun j => (hYfull (j, false)).mono (Y (j, false)).fullModel hvr)
    (fun j => (hYquot (j, false)).mono (Y (j, false)).quotientModel hvr)
    (fun j i l => (hYheight (j, false) i l).trans hvr)
    (fun j => (T (j, false)).orbit) branches η γ rSq
    (fun h _ j => (hR h j).1)
    (fun h _ j i => ((hR h j).2.1 i).trans (Real.exp_le_exp.mpr hvr))
    (fun h _ j => (hR h j).2.2.1) (fun h _ j => (hR h j).2.2.2.1)
    ((Real.exp_le_exp.mpr hcutC).trans hN)
  refine ⟨G.shifts, G.shifts_sub.trans hH, ?_, hdata.mono hcutC' le_rfl⟩
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hrC))
    (Nat.cast_nonneg N)).trans G.shifts_large


/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.NativePartnerPairContradictionSpec`
(vendor/openai-math, Apache-2.0). -/
def NativePartnerPairExpansionSpec (s C : ℕ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q a J)
      (w : Fin B.dim → ℕ),
      (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
      ∀ {L M : Fin B.count → Type}
        [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
        [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
        [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
        [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
        [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
        [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
        (D : ∀ j, RationalFilteredNilmanifold (L j) (s + 1 + 1) (d j))
        (E : ∀ j, RationalFilteredNilmanifold (M j) (s + 1 + 1) (e j))
        (V : ∀ j, (D j).Niltest (fun _ : Unit => 1))
        (W : ∀ j, (E j).Niltest (fun _ : Unit => 1)) (H : Finset (ZMod N)),
      H ⊆ B.shifts → ∀ {p : ℝ}, 2 ≤ p → q ≤ p → Real.exp (-p) * N ≤ (H.card : ℝ) →
      (∀ j, (V j).ComplexityLE p) → (∀ j, (W j).ComplexityLE p) →
      (∀ j, (V j).normBound ≤ 1) → (∀ j, (W j).normBound ≤ 1) →
      ∀ (χ : ∀ j, (D j).RealGroup → CircleFourier.Circle)
        (χ' : ∀ j, (E j).RealGroup → CircleFourier.Circle),
      (∀ j z, z ∈ (D j).filtration.realification.subgroup (s + 1 + 1) → ∀ x,
        (V j).observable (z • x) = character (χ j z) * (V j).observable x) →
      (∀ j z, z ∈ (E j).filtration.realification.subgroup (s + 1 + 1) → ∀ x,
        (W j).observable (z • x) = character (χ' j z) * (W j).observable x) →
      (∀ h ∈ H, ∀ j, Real.exp (-p) ≤ ‖𝔼 n,
        (B.mode h j).evalCyclic N (fun _ => n) * (V j).evalCyclic N (fun _ => n) *
          (W j).evalCyclic N (fun _ => n + h)‖) →
      Real.exp ((p + C) ^ C) ≤ N → ExpOut B ((p + C) ^ C)


/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.exists_native_partner_pair_contradiction`
(vendor/openai-math, Apache-2.0). -/
theorem exists_native_partner_pair_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativePartnerPairExpansionSpec s C := by
  classical
  obtain ⟨C, hC, hcontra⟩ := exists_native_partner_expansion s
  refine ⟨C, hC, ?_⟩
  dsimp only [NativePartnerPairExpansionSpec]
  intro N _ q a J B w hw L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E V W H
    hH p hp hqp hsize hV hW hVn hWn χ χ' hχ hχ' hbias hN
  let K : Fin B.count × Bool → Type := fun j => BoolLieFamily (L j.1) (M j.1) j.2
  let dims : Fin B.count × Bool → ℕ := fun j => Bool.rec (e j.1) (d j.1) j.2
  let T : ∀ j, RationalFilteredNilmanifold (K j) (s + 1 + 1) (dims j) := fun j => by
    rcases j with ⟨j, b⟩
    cases b
    · exact E j
    · exact D j
  let U : ∀ j, (T j).Niltest (fun _ : Unit => 1) := fun j => by
    rcases j with ⟨j, b⟩
    cases b
    · exact W j
    · exact V j
  let char : ∀ j, (T j).RealGroup → CircleFourier.Circle := fun j => by
    rcases j with ⟨j, b⟩
    cases b
    · exact χ' j
    · exact χ j
  let : ∀ j, FiniteDimensional ℚ (K j) := by
    intro j
    exact (T j).basis.finiteDimensional_of_finite
  let Sq := fun j => (T j).filtration.squareLieSubalgebra
  let Qu := fun j => Sq j ⧸ (T j).filtration.squareFiltration.layerIdeal (s + 1 + 1)
  let : ∀ j, FiniteDimensional ℚ (Sq j) := fun _ => inferInstance
  let : ∀ j, FiniteDimensional ℚ (Qu j) := fun _ => inferInstance
  let : ∀ j, TopologicalSpace (ℝ ⊗[ℚ] Sq j) := fun j => moduleTopology ℝ (ℝ ⊗[ℚ] Sq j)
  let : ∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Sq j) := fun _ =>
      IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Sq j) := fun _ => inferInstance
  let : ∀ j, T2Space (ℝ ⊗[ℚ] Sq j) := fun j => realification_moduleTopology_t2 (Module.finBasis ℚ
      (Sq j))
  let : ∀ j, TopologicalSpace (ℝ ⊗[ℚ] Qu j) := fun j => moduleTopology ℝ (ℝ ⊗[ℚ] Qu j)
  let : ∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Qu j) := fun _ =>
      IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Qu j) := fun _ => inferInstance
  let : ∀ j, T2Space (ℝ ⊗[ℚ] Qu j) := fun j => realification_moduleTopology_t2 (Module.finBasis ℚ
      (Qu j))
  have hU (j) : (U j).ComplexityLE p := by
    rcases j with ⟨j, b⟩
    cases b
    · exact hW j
    · exact hV j
  have hUn (j) : (U j).normBound ≤ 1 := by
    rcases j with ⟨j, b⟩
    cases b
    · exact hWn j
    · exact hVn j
  have hchar (j z) (hz : z ∈ (T j).filtration.realification.subgroup (s + 1 + 1)) (x) :
      (U j).observable (z • x) = character (char j z) * (U j).observable x := by
    rcases j with ⟨j, b⟩
    cases b
    · exact hχ' j z hz x
    · exact hχ j z hz x
  exact hcontra B w hw T U H hH hp hqp hsize hU hUn char hchar hbias hN


/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.TwoSiteModelContradictionSpec`
(vendor/openai-math, Apache-2.0). -/
def TwoSiteModelExpansionSpec (s C : ℕ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q a J)
      (w : Fin B.dim → ℕ),
      (∀ k, B.model.filtration.layer k = Submodule.span ℚ (B.model.basis '' {i | k ≤ w i})) →
      ∀ {I : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
        {L : I → Type} {M : ∀ i, K i → Type}
        [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
        [∀ i k, LieRing (M i k)] [∀ i k, LieAlgebra ℚ (M i k)]
        [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
        [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
        [∀ i k, TopologicalSpace (ℝ ⊗[ℚ] M i k)] [∀ i k, IsTopologicalAddGroup (ℝ ⊗[ℚ] M i k)]
        [∀ i k, ContinuousSMul ℝ (ℝ ⊗[ℚ] M i k)] [∀ i k, T2Space (ℝ ⊗[ℚ] M i k)]
        {d : I → ℕ} {e : ∀ i, K i → ℕ}
        (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1 + 1) (d i))
        (E : ∀ i k, RationalFilteredNilmanifold (M i k) (s + 1 + 1) (e i k))
        (Q : ∀ i, (D i).Niltest (fun _ : Unit => 1))
        (R : ∀ i k, (E i k).Niltest (fun _ : Unit => 1))
        (ea : ZMod N → ℂ) (eb : I → ZMod N → ℂ) (c : I → ℂ) (b : ∀ i, K i → ℂ),
      (∀ n, (a n : ℂ) =
        (∑ i, c i * (Q i).evalCyclic N (fun _ => n)) + ea n) →
      (∀ i n, (J n : ℂ) = (∑ k, b i k * (R i k).evalCyclic N (fun _ => n)) + eb i n) →
      ∀ {p : ℝ}, 2 ≤ p → q ≤ p →
      (∑ i, ‖c i‖) ≤ Real.exp p → (∀ i, (∑ k, ‖b i k‖) ≤ Real.exp p) →
      (∀ i, (Q i).ComplexityLE p) → (∀ i k, (R i k).ComplexityLE p) →
      (∀ i, (Q i).normBound ≤ 1) → (∀ i k, (R i k).normBound ≤ 1) →
      (shiftTestingSeminorm (fun n => (J n : ℂ)) B.testingFamily ea +
        ∑ i, ‖c i‖ * shiftTestingSeminorm (fun n => (Q i).evalCyclic N (fun _ => n))
          (translatedTestFamily B.testingFamily) (eb i) ≤ Real.exp (-(2 * q + 2))) →
      (Fintype.card (Sigma K) : ℝ) ≤ Real.exp p →
      (∀ n, |J n| ≤ Real.exp p) →
      Real.exp ((p + C) ^ C) ≤ N → ExpOut B ((p + C) ^ C)


/-- Adapted from `OAI.Erdos3.PositiveShiftBasis.exists_two_site_model_contradiction`
(vendor/openai-math, Apache-2.0). -/
theorem exists_two_site_model_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ TwoSiteModelExpansionSpec s C := by
  classical
  obtain ⟨a₀, _, hpartners⟩ := exists_fixed_native_partners
  obtain ⟨k, _, hcontra⟩ := exists_native_partner_pair_expansion s
  let X : Polynomial ℕ := Polynomial.X
  let V := (X + Polynomial.C a₀) ^ a₀
  let P := X + 2 + V
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C k) ^ k + P)
  refine ⟨C, hC, ?_⟩
  dsimp only [TwoSiteModelExpansionSpec]
  intro N _ q a J B w hw I K _ _ L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E Q R
    ea eb coeff coeff' ha hb p hp hqp hcoeff hcoeff' hQ hR hQn hRn herror hcount hJ hN
  have hp0 : 0 ≤ p := by linarith
  let v := (p + a₀) ^ a₀
  let r := p + 2 + v
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hvr : v ≤ r := by dsimp [r]; linarith
  have hbud : (r + k) ^ k + r ≤ (p + C) ^ C := by
    simpa [P, V, X, r, v, Polynomial.eval₂_pow] using hbudget p hp0
  have hcut : (r + k) ^ k ≤ (p + C) ^ C := by linarith
  obtain ⟨choice, freq, freq', V₀, W₀, H, hH, _, hsize, hV, hW, _, _, hvertV, hvertW, hbias⟩ :=
    hpartners B D E Q R ea eb coeff coeff' ha hb hqp hcoeff hcoeff' hJ hQ hR hQn hRn herror hcount
  have hmain := hcontra B w hw (fun j => D (choice j).1) (fun j => E (choice j).1 (choice j).2)
    V₀ W₀ H hH hr (hqp.trans hpr)
    ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hvr)) (Nat.cast_nonneg
        N)).trans hsize)
    (fun j => (hV j).1.mono hvr) (fun j => (hW j).1.mono hvr)
    (fun j => (hV j).2.2) (fun j => (hW j).2.2)
    (fun j z => ((realifyFunctional (freq j) z.coord : ℝ) : CircleFourier.Circle))
    (fun j z => ((realifyFunctional (freq' j) z.coord : ℝ) : CircleFourier.Circle))
    hvertV hvertW (fun h hh j => (Real.exp_le_exp.mpr (neg_le_neg hvr)).trans (hbias h hh j))
    ((Real.exp_le_exp.mpr hcut).trans hN)
  exact hmain.mono hcut

end RecoveryExpansion

end MultilinearJumps

end
