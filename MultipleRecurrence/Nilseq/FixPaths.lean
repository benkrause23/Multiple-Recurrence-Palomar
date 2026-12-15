module

public import Mathlib.Algebra.Order.Group.MinMax
public import MultipleRecurrence.Nilseq.Labels
public import OAI.Combinatorics.Progressions.Estimates.NativeCoveredCommonFactorization
public import OAI.Combinatorics.Progressions.Estimates.NativeTwoVariableSplitFreezing
public import OAI.Combinatorics.Progressions.Estimates.RealificationModuleTopology
public import OAI.Combinatorics.Progressions.Estimates.UnitProductOrbitFamily
public import OAI.Combinatorics.Progressions.Nilpotent.CyclicNiltestApproximation
public import OAI.Combinatorics.Progressions.Nilpotent.NiltestAffineProjection
public import OAI.Combinatorics.Progressions.Polynomial.PolynomialDensityBudget

/-! # Property N4 layer: Step 1, fixing the label paths

`n4_fix_label_paths` (`NS/n:sep#fix-label-paths`, source lines 308-315).  For each label, a
representation `ψ_ℓ(n) = F(a(n)Γ)` is destructured from `PositiveTest` and its step is raised to
`s` (`pos_model`).  For every slope `c ∈ 𝒮` and copy `κ ∈ {1, 2}` the test is pulled back along
the affine form `v ↦ y₀ + v₀ + c v_κ` (`Niltest.affinePullback`) and normalized at the basepoint
by the library lemma `exists_controlled_basepoint_normalization`; the normalized orbits are
glued by `piRealOrbit` into the label path `q_ℓ` on the product nilmanifold (`prodMap`,
`mkLabel`), the observables are the factor observables composed with `productProjection` and
clamped to `[0,1]` (`obsOf`).  The common dimension `d` and the padding embeddings are chosen
last, once all labels are fixed. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators NNReal

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W66A

section Core
variable {J : Type} [Fintype J] {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (J → L))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (J → L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (J → L))] [T2Space (ℝ ⊗[ℚ] (J → L))]
  (D : RationalFilteredNilmanifold L s d)

/-- the product orbit of a family of orbits -/
noncomputable def prodOrbit (U : J → D.Niltest (fun _ : Var => 1)) :
    (RationalFilteredNilmanifold.pi (fun _ : J => D)).filtration.realification.PolynomialOrbit
      (fun _ : Var => 1) :=
  NilpotentLieFiltration.piRealOrbit (fun _ : J => D.filtration) (fun j => (U j).orbit)

noncomputable def prodMap (U : J → D.Niltest (fun _ : Var => 1)) :
    AMap (RationalFilteredNilmanifold.pi (fun _ : J => D)).filtration :=
  ⟨⟨(prodOrbit D U).log, (prodOrbit D U).property⟩⟩

theorem prodMap_point (U : J → D.Niltest (fun _ : Var => 1)) (v : Var → ℤ) :
    (prodMap D U).point (RationalFilteredNilmanifold.pi (fun _ : J => D)) v =
      QuotientGroup.mk ((RationalFilteredNilmanifold.pi (fun _ : J => D)).filtration.realification.polynomialOrbitEval
        (fun _ : Var => 1) v (prodOrbit D U)) := rfl

theorem prodMap_norm (U : J → D.Niltest (fun _ : Var => 1))
    (hU : ∀ j, D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) 0 (U j).orbit = 1) :
    (prodMap D U).Normalized := by
  have h := NilpotentLieFiltration.piRealOrbit_normalized (fun _ : J => D.filtration)
    (fun j => (U j).orbit) hU
  exact (NilpotentLieFiltration.polynomialOrbitEval_zero_iff_coefficient_zero _ _
    (prodOrbit D U)).mp h

/-- clamp to `[0,1]` -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_of_mem {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right h.2, max_eq_right h.1]

theorem clamp01_lip (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  unfold clamp01
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp


/-- the observable of the `j`-th factor, clamped to `[0,1]`. -/
noncomputable def obsOf (U : J → D.Niltest (fun _ : Var => 1)) (j : J)
    (x : (RationalFilteredNilmanifold.pi (fun _ : J => D)).Space) : ℝ :=
  clamp01 ((U j).observable (RationalFilteredNilmanifold.productProjection (fun _ : J => D) j x)).re

theorem obsOf_point (U : J → D.Niltest (fun _ : Var => 1)) (j : J) (v : Var → ℤ) :
    obsOf D U j ((prodMap D U).point (RationalFilteredNilmanifold.pi (fun _ : J => D)) v) =
      clamp01 ((U j).eval v).re := by
  classical
  unfold obsOf
  rw [prodMap_point, RationalFilteredNilmanifold.productProjection_mk]
  have := NilpotentLieFiltration.piRealOrbit_eval (fun _ : J => D.filtration)
    (fun j => (U j).orbit) v j
  have e : RationalFilteredNilmanifold.productProjectionHom (fun _ : J => D) j
      ((RationalFilteredNilmanifold.pi (fun _ : J => D)).filtration.realification.polynomialOrbitEval
        (fun _ : Var => 1) v (prodOrbit D U)) =
      D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v (U j).orbit := this
  rw [e]
  rfl

theorem obsOf_range (U : J → D.Niltest (fun _ : Var => 1)) (j : J) (x) :
    0 ≤ obsOf D U j x ∧ obsOf D U j x ≤ 1 := clamp01_mem _

theorem obsOf_lip (U : J → D.Niltest (fun _ : Var => 1)) {P : ℝ} (hP : 0 ≤ P)
    (hJ : (Fintype.card J : ℝ) ≤ P) (hU : ∀ j, (U j).ComplexityLE P) (j : J) :
    let := (RationalFilteredNilmanifold.pi (fun _ : J => D)).metricSpace
    LipschitzWith (productExpBound
      (productObservableLipBudget P)) (obsOf D U j) := by
  classical
  let := (RationalFilteredNilmanifold.pi (fun _ : J => D)).metricSpace
  let := D.metricSpace
  have hlip : LipschitzWith (productExpBound
      (productObservableLipBudget P))
      (fun z => (U j).observable (RationalFilteredNilmanifold.productProjection (fun _ : J => D) j z)) := by
    apply ((U j).lipschitz.comp (RationalFilteredNilmanifold.productProjection_lipschitz
      (fun _ : J => D) j)).weaken
    change (U j).lipBound *
      (coordinateLipschitzBound d (Fintype.card (Σ _ : J, Fin d)) 1 : ℝ) ≤ _
    have hb := (U j).observable_budget (hU j)
    have hk : ((U j).lipBound : ℝ) ≤ Real.exp P := by linarith [(U j).normBound.coe_nonneg]
    calc
      _ ≤ Real.exp P * Real.exp ((P ^ 2 + P + 3) ^ 2) :=
        mul_le_mul hk (RationalFilteredNilmanifold.productProjection_lipschitz_bound
          (fun _ : J => D) hP hJ (fun i => (hU i).1) j) (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; rfl
  have hre : LipschitzWith 1 (fun z : ℂ => clamp01 z.re) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, Complex.dist_eq]
    refine (clamp01_lip _ _).trans ?_
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have h2 := hre.comp hlip
  rw [one_mul] at h2
  exact h2


theorem obsOf_regular (U : J → D.Niltest (fun _ : Var => 1)) {P t : ℝ} (hP : 0 ≤ P)
    (hJ : (Fintype.card J : ℝ) ≤ P) (hU : ∀ j, (U j).ComplexityLE P)
    (ht : productObservableLipBudget P ≤ t) (j : J) :
    ObsRegular (RationalFilteredNilmanifold.pi (fun _ : J => D)) (Real.exp t)
      (fun _ x => (obsOf D U j x : ℂ)) := by
  refine ⟨fun u _ x => ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := obsOf_range D U j x
    constructor <;> linarith [this.1, this.2]
  · let := (RationalFilteredNilmanifold.pi (fun _ : J => D)).metricSpace
    have h1 := obsOf_lip D U hP hJ hU j
    have h2 : LipschitzWith (productExpBound (productObservableLipBudget P))
        (Function.uncurry fun (_ : ℝ) x => (obsOf D U j x : ℂ)) := by
      have h3 : LipschitzWith 1 (fun z : ℝ => (z : ℂ)) := Complex.isometry_ofReal.lipschitzWith
      have h5 : LipschitzWith 1
          (Prod.snd : ℝ × (RationalFilteredNilmanifold.pi (fun _ : J => D)).Space → _) :=
        LipschitzWith.prod_snd
      have h4 := (h3.comp h1).comp h5
      exact h4.weaken (le_of_eq (by simp))
    refine (h2.lipschitzOnWith).weaken ?_
    have : (productExpBound (productObservableLipBudget P) : ℝ) ≤ (Real.toNNReal (Real.exp t) : ℝ) := by
      rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr ht
    exact_mod_cast this

/-- the label model of a product of niltests with normalized orbits. -/
noncomputable def mkLabel (U : J → D.Niltest (fun _ : Var => 1))
    (hU : ∀ j, D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) 0 (U j).orbit = 1) :
    LabelModel s where
  L := J → L
  dim := Fintype.card (Σ _ : J, Fin d)
  D := RationalFilteredNilmanifold.pi (fun _ : J => D)
  q := prodMap D U
  q_norm := prodMap_norm D U hU

end Core

/-! #### data of a positive test with step exactly `s` -/

structure PModel (s : ℕ) (p : ℝ) (F : ℤ → ℝ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L s dim
  test : model.Niltest (fun _ : Unit => 1)
  positive : test.UnitIntervalValued
  complexity : test.ComplexityLE p
  eval : ∀ n : ℤ, F n = (test.eval (fun _ => n)).re

theorem pos_model {s : ℕ} {p : ℝ} {F : ℤ → ℝ}
    (hF : PositiveTest s p F) (hp : 0 ≤ p) : Nonempty (PModel s (raisedNiltestBudget p) F) := by
  rcases hF with @⟨L, lie, algebra, st, dim, topology, topologicalAdd, continuousSMul,
    hausdorff, D, hstep, T, hpositive, hcomplexity, heval⟩
  refine ⟨{
    L := L
    lie := lie
    algebra := algebra
    dim := dim
    topology := topology
    topologicalAdd := topologicalAdd
    continuousSMul := continuousSMul
    hausdorff := hausdorff
    model := D.raiseStep hstep
    test := T.raiseStep hstep
    positive := T.raiseStep_unit_interval hstep hpositive
    complexity := T.raiseStep_complexity hstep hp hcomplexity
    eval := ?_ }⟩
  intro n
  rw [RationalFilteredNilmanifold.Niltest.raiseStep_eval]
  exact heval n

/-- the exponent of the library normalization of the basepoint (depends on `s` only). -/
noncomputable def normC (s : ℕ) : ℕ := (RationalFilteredNilmanifold.exists_controlled_basepoint_normalization.{0, 0} s).choose

noncomputable def innerBudget (s : ℕ) (p : ℝ) : ℝ := (raisedNiltestBudget p + normC s) ^ normC s

/-- the budget of the model of one label; `n` is the number of factors (`2 |𝒮|`). -/
noncomputable def labelBudget (s n : ℕ) (p : ℝ) : ℝ := productNiltestBudget (innerBudget s p + n)

theorem innerBudget_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ innerBudget s p := by
  unfold innerBudget raisedNiltestBudget
  positivity

theorem lip_le_labelBudget {P : ℝ} (hP : 0 ≤ P) : productObservableLipBudget P ≤ productNiltestBudget P := by
  unfold productNiltestBudget
  nlinarith [sq_nonneg (P + 2), sq_nonneg P]

/-- one label: a model of the product path over the factors `j : J`, normalized at `0`. -/
theorem label_exists (s : ℕ) {J : Type} [Fintype J] (A : J → Var → ℤ) (y₀ : ℤ) {p : ℝ}
    (hp : 0 ≤ p) {F : ℤ → ℝ} (hF : PositiveTest s p F) {t : ℝ}
    (ht : labelBudget s (Fintype.card J) p ≤ t) :
    ∃ (M : LabelModel s) (obs : J → M.D.Space → ℝ),
      M.D.GeometryComplexityLE t ∧ (∀ j x, 0 ≤ obs j x ∧ obs j x ≤ 1) ∧
      (∀ j, ObsRegular M.D (Real.exp t) (fun _ x => (obs j x : ℂ))) ∧
      ∀ (j : J) (v : Var → ℤ), F (y₀ + ∑ i, A j i * v i) = obs j (M.q.point M.D v) := by
  classical
  obtain ⟨R⟩ := pos_model hF hp
  let := R.lie
  let := R.algebra
  let := R.topology
  let := R.topologicalAdd
  let := R.continuousSMul
  let := R.hausdorff
  have hp' : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  let T1 : J → R.model.Niltest (fun _ : Var => 1) := fun j =>
    R.test.affinePullback (fun _ : Unit => A j) (fun _ => y₀)
  have hT1 : ∀ j, (T1 j).ComplexityLE (raisedNiltestBudget p) := fun j =>
    (RationalFilteredNilmanifold.Niltest.affinePullback_complexityLE _ _ _ _).mpr R.complexity
  have hC := (RationalFilteredNilmanifold.exists_controlled_basepoint_normalization.{0, 0} s).choose_spec
  have hex : ∀ j, ∃ U : R.model.Niltest (fun _ : Var => 1), U.ComplexityLE (innerBudget s p) ∧
      R.model.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) 0 U.orbit = 1 ∧
      ∀ x, U.eval x = (T1 j).eval x := fun j => by
    obtain ⟨U, -, hU1, hU2, hU3⟩ := hC.2 R.model (T1 j) hp' (hT1 j)
    exact ⟨U, hU1, hU2, hU3⟩
  choose U hUc hU0 hUe using hex
  have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have hI := innerBudget_nonneg s hp
  have hP : 0 ≤ innerBudget s p + Fintype.card J := by positivity
  have hJ : (Fintype.card J : ℝ) ≤ innerBudget s p + Fintype.card J := by linarith
  have hUP : ∀ j, (U j).ComplexityLE (innerBudget s p + Fintype.card J) := fun j =>
    (hUc j).mono (by linarith)
  let := (RationalFilteredNilmanifold.productFinBasis
    (fun _ : J => R.model)).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (J → R.L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (J → R.L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (J → R.L)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis
      (fun _ : J => R.model))
  refine ⟨mkLabel R.model U hU0, obsOf R.model U, ?_, obsOf_range R.model U, ?_, ?_⟩
  · have h := (RationalFilteredNilmanifold.piNiltest_complexity (fun _ : J => R.model) U hP hJ hUP).1
    exact RationalFilteredNilmanifold.GeometryComplexityLE.mono _ h ht
  · exact fun j => obsOf_regular R.model U hP hJ hUP ((lip_le_labelBudget hP).trans ht) j
  · intro j v
    have h1 := obsOf_point R.model U j v
    have h2 : (U j).eval v = R.test.eval (fun _ => y₀ + ∑ i, A j i * v i) := by
      rw [hUe]
      exact RationalFilteredNilmanifold.Niltest.eval_affinePullback _ _ _ _
    have h3 := RationalFilteredNilmanifold.Niltest.unit_interval_eval R.test R.positive
      (fun _ => y₀ + ∑ i, A j i * v i)
    change F _ = obsOf R.model U j ((prodMap R.model U).point
      (RationalFilteredNilmanifold.pi (fun _ : J => R.model)) v)
    rw [h1, h2, clamp01_of_mem h3.2, R.eval]

/-- Conversion of the polynomial budget bound `(p + N) ^ N` into a power of `2 + p`. -/
theorem pow_conv (N : ℕ) {p : ℝ} (hp : 2 ≤ p) : (p + N) ^ N ≤ (2 + p) ^ ((N + 1) * N) := by
  have h2 : (2 : ℝ) ≤ 2 + p := by linarith
  have hN : (N : ℝ) + 1 ≤ (2 + p) ^ N := by
    have : (N : ℝ) + 1 ≤ 2 ^ N := by
      exact_mod_cast Nat.lt_two_pow_self
    exact this.trans (pow_le_pow_left₀ (by norm_num) h2 N)
  have h1 : p + N ≤ (2 + p) ^ (N + 1) := by
    rw [pow_succ]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h1 N

theorem exists_labelBudget_le (s n : ℕ) :
    ∃ C : ℕ, ∀ p : ℝ, 2 ≤ p → labelBudget s n p ≤ (2 + p) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let r : Polynomial ℕ := X + (X + 2) ^ 2 + 3
  let q : Polynomial ℕ := (r + normC s) ^ normC s + n
  let P : Polynomial ℕ := (q + 2) ^ 2 + q + (q + (q ^ 2 + q + 3) ^ 2) + q ^ 2 + 4
  obtain ⟨N, -, hN⟩ := exists_natPolynomial_eval_budget P
  refine ⟨(N + 1) * N, fun p hp => ?_⟩
  have h := hN p (by linarith)
  have he : labelBudget s n p = Polynomial.eval₂ (Nat.castRingHom ℝ) p P := by
    simp [P, q, r, X, Polynomial.eval₂_pow, labelBudget, innerBudget, productNiltestBudget,
      productObservableLipBudget, raisedNiltestBudget]
  rw [he]
  exact h.trans (pow_conv N hp)


theorem obsRegular_mono {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {K K' : ℝ} {F : ℝ → D.Space → ℂ}
    (h : ObsRegular D K F) (hK : K ≤ K') : ObsRegular D K' F := by
  refine ⟨h.1, ?_⟩
  let := D.metricSpace
  exact h.2.weaken (Real.toNNReal_le_toNNReal hK)

/-- the coefficient vector of the affine form `v ↦ v₀ + c v_{κ+1}` -/
def Aof (c : ℤ) (κ : Fin 2) : Var → ℤ := ![1, if κ = 0 then c else 0, if κ = 0 then 0 else c]

theorem sum_Aof (c : ℤ) (κ : Fin 2) (v : Var → ℤ) :
    ∑ i, Aof c κ i * v i = v 0 + c * v (κ.succ) := by
  fin_cases κ <;> simp [Aof, Fin.sum_univ_three]

theorem exists_padding {Λ : Type} {s : ℕ} (M : Λ → LabelModel s) {d : ℕ}
    (hd : ∀ ℓ, Fintype.card (Idx s) * (M ℓ).dim ≤ d) : Nonempty (Padding M d) := by
  have : ∀ ℓ, Nonempty ((Idx s × Fin ((M ℓ).dim)) ↪ Fin d) := fun ℓ =>
    Function.Embedding.nonempty_of_card_le (by simpa using hd ℓ)
  exact ⟨⟨fun ℓ => (this ℓ).some⟩⟩

end W66A

set_option linter.unusedVariables false in
open MultilinearJumps in
/-- `NS/n:sep#fix-label-paths`. The exponent depends on `s, m, 𝒮` only and is chosen before `p, ψ, H, P⁺`;
the common dimension `d` and the padding embeddings are chosen before any tuple or length. -/
theorem n4_fix_label_paths (s m : ℕ) (S : Finset (Fin m → ℤ)) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] (p : ℝ), 2 ≤ p →
      ∀ ψ : (i : Fin m) → Ω i → ℤ → ℝ, (∀ i u, ψ i u ∈ Nils s p) → ∀ y₀ : ℤ,
      ∃ (M : (Σ i, Ω i) → LabelModel s) (obs : ∀ ℓ : (Σ i, Ω i), S → Fin 2 → (M ℓ).D.Space → ℝ)
        (d : ℕ) (P : Padding M d),
        LabelPaths S ψ y₀ s ((2 + p) ^ C) M obs ∧ 1 ≤ d ∧ (d : ℝ) ≤ (2 + p) ^ C := by
  classical
  obtain ⟨C₂, hC₂⟩ := W66A.exists_labelBudget_le s (Fintype.card (S × Fin 2))
  set K : ℕ := Fintype.card (Idx s) with hK
  refine ⟨C₂ + K + 1 + 2, by omega, ?_⟩
  intro Ω _ p hp ψ hψ y₀
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have h2p : (1 : ℝ) ≤ 2 + p := by linarith
  have hex : ∀ ℓ : (Σ i, Ω i), ∃ (M : LabelModel s) (obs : (S × Fin 2) → M.D.Space → ℝ),
      M.D.GeometryComplexityLE ((2 + p) ^ C₂) ∧ (∀ j x, 0 ≤ obs j x ∧ obs j x ≤ 1) ∧
      (∀ j, ObsRegular M.D (Real.exp ((2 + p) ^ C₂)) (fun _ x => (obs j x : ℂ))) ∧
      ∀ (j : S × Fin 2) (v : Var → ℤ), ψ ℓ.1 ℓ.2 (y₀ + ∑ i, W66A.Aof (j.1.1 ℓ.1) j.2 i * v i) =
        obs j (M.q.point M.D v) := fun ℓ =>
    W66A.label_exists s (fun j : S × Fin 2 => W66A.Aof (j.1.1 ℓ.1) j.2) y₀ hp0 (hψ ℓ.1 ℓ.2)
      (hC₂ p hp)
  choose M obs hgeo hrange hreg hlink using hex
  have hdim : ∀ ℓ, ((M ℓ).dim : ℝ) ≤ (2 + p) ^ C₂ := fun ℓ => (hgeo ℓ).1
  let d : ℕ := max 1 (Finset.univ.sup fun ℓ => K * (M ℓ).dim)
  have hd : ∀ ℓ, Fintype.card (Idx s) * (M ℓ).dim ≤ d := fun ℓ =>
    (Finset.le_sup (f := fun ℓ => K * (M ℓ).dim) (Finset.mem_univ ℓ)).trans (le_max_right _ _)
  obtain ⟨P⟩ := W66A.exists_padding M hd
  have hbig : (2 + p) ^ C₂ ≤ (2 + p) ^ (C₂ + K + 1 + 2) :=
    pow_le_pow_right₀ h2p (by omega)
  have hone : (1 : ℝ) ≤ (2 + p) ^ C₂ := one_le_pow₀ h2p
  refine ⟨M, fun ℓ c κ => obs ℓ (c, κ), d, P, ⟨?_, ?_, ?_, ?_⟩, le_max_left _ _, ?_⟩
  · exact fun ℓ => RationalFilteredNilmanifold.GeometryComplexityLE.mono _ (hgeo ℓ) hbig
  · exact fun ℓ c κ x => hrange ℓ (c, κ) x
  · exact fun ℓ c κ => W66A.obsRegular_mono (hreg ℓ (c, κ)) (Real.exp_le_exp.mpr hbig)
  · intro ℓ c v
    have h0 := hlink ℓ (c, 0) v
    have h1 := hlink ℓ (c, 1) v
    rw [W66A.sum_Aof] at h0 h1
    refine ⟨?_, ?_⟩
    · simpa [add_assoc] using h0
    · simpa [add_assoc] using h1
  · have hsup : ((Finset.univ.sup fun ℓ => K * (M ℓ).dim : ℕ) : ℝ) ≤ K * (2 + p) ^ C₂ := by
      have h1 : (Finset.univ.sup fun ℓ => K * (M ℓ).dim) ≤ ⌊(K : ℝ) * (2 + p) ^ C₂⌋₊ :=
        Finset.sup_le fun ℓ _ => Nat.le_floor (by
          push_cast
          exact mul_le_mul_of_nonneg_left (hdim ℓ) (Nat.cast_nonneg _))
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hK1 : (K : ℝ) ≤ (2 + p) ^ (K + 1) := by
      have h3 : (K : ℝ) + 1 ≤ 2 ^ (K + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := K + 1)).le
      have h4 : (2 : ℝ) ^ (K + 1) ≤ (2 + p) ^ (K + 1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) _
      linarith
    have hmul : (K : ℝ) * (2 + p) ^ C₂ ≤ (2 + p) ^ (C₂ + K + 1 + 2) := by
      calc (K : ℝ) * (2 + p) ^ C₂ ≤ (2 + p) ^ (K + 1) * (2 + p) ^ C₂ :=
            mul_le_mul_of_nonneg_right hK1 (by positivity)
        _ = (2 + p) ^ (C₂ + K + 1) := by rw [← pow_add]; ring_nf
        _ ≤ (2 + p) ^ (C₂ + K + 1 + 2) := pow_le_pow_right₀ h2p (by omega)
    have hone' : (1 : ℝ) ≤ (2 + p) ^ (C₂ + K + 1 + 2) := hone.trans hbig
    change (((max 1 (Finset.univ.sup fun ℓ => K * (M ℓ).dim) : ℕ)) : ℝ) ≤ _
    rw [Nat.cast_max]
    exact max_le (by simpa using hone') (hsup.trans hmul)

end MultilinearJumps.Nilseq

end
