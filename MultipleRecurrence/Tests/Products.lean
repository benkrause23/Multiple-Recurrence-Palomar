module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import MultipleRecurrence.Tests.Defs
public import OAI.Combinatorics.Progressions.Estimates.CommonPositivePartitionRefinement
public import OAI.Combinatorics.Progressions.Fourier.BohrNiltestBudget
public import OAI.Combinatorics.Progressions.Nilpotent.CyclicNiltestApproximation
public import OAI.Combinatorics.Progressions.Polynomial.PolynomialDensityBudget

/-! # Products and torus tests

Property N1, clauses 6 to 9 (paper lines 205-216): products of a fixed number of positive (resp.
complex) tests are again tests with complexity bounded by a power of `2 + p`, and Lipschitz
functions on a torus evaluated along a linear orbit `n ↦ n • α + β` are tests of degree `1`.

The product is the `ℤ`-version of `PositiveCyclicNiltest.prod` of the vendored library
(`OAI.Erdos3.RationalFilteredNilmanifold.piNiltest`), after raising all steps to `s`; the torus
tests are `RationalTorus.realAffineNiltest` and `RationalTorus.affineNiltest`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace TestsProducts

theorem torus_lift (x : UnitAddCircle) : ∃ a : ℝ, ((a : ℝ) : UnitAddCircle) = x :=
  QuotientAddGroup.mk_surjective x

theorem torus_point_eq (D : ℕ) (α β : Fin D → UnitAddCircle) (a b : Fin D → ℝ)
    (ha : ∀ i, ((a i : ℝ) : UnitAddCircle) = α i) (hb : ∀ i, ((b i : ℝ) : UnitAddCircle) = β i)
    (n : ℤ) :
    (fun i => ((b i + (n : ℝ) * a i : ℝ) : CircleFourier.Circle)) = n • α + β := by
  funext i
  simp [← ha i, ← hb i, add_comm]

theorem log_budget (D : ℕ) (K : NNReal) :
    Real.log (3 + (K : ℝ)) ≤ 2 + D + Real.log (2 + K) := by
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have h1 : Real.log (3 + (K : ℝ)) ≤ Real.log (2 * (2 + K)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  linarith


/-- Data of a positive test with the step exactly `s`. -/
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

/-- Data of a complex test with the step exactly `s`. -/
structure CModel (s : ℕ) (p : ℝ) (F : ℤ → ℂ) where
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
  bound : ∀ z, ‖test.observable z‖ ≤ 1
  complexity : test.ComplexityLE p
  eval : ∀ n : ℤ, F n = test.eval (fun _ => n)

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

theorem cpx_model {s : ℕ} {p : ℝ} {F : ℤ → ℂ}
    (hF : ComplexTest s p F) (hp : 0 ≤ p) : Nonempty (CModel s (raisedNiltestBudget p) F) := by
  rcases hF with @⟨L, lie, algebra, st, dim, topology, topologicalAdd, continuousSMul,
    hausdorff, D, hstep, T, hbound, hcomplexity, heval⟩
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
    bound := fun z => hbound _
    complexity := T.raiseStep_complexity hstep hp hcomplexity
    eval := ?_ }⟩
  intro n
  rw [RationalFilteredNilmanifold.Niltest.raiseStep_eval]
  exact heval n

theorem pos_mono {s : ℕ} {p q : ℝ} {F : ℤ → ℝ} (hF : PositiveTest s p F)
    (hpq : p ≤ q) : PositiveTest s q F := by
  rcases hF with ⟨D, hs, T, hT, hTc, heval⟩
  exact .of_test D hs T hT (hTc.mono hpq) heval

theorem cpx_mono {s : ℕ} {p q : ℝ} {F : ℤ → ℂ} (hF : ComplexTest s p F)
    (hpq : p ≤ q) : ComplexTest s q F := by
  rcases hF with ⟨D, hs, T, hT, hTc, heval⟩
  exact .of_test D hs T hT (hTc.mono hpq) heval

theorem pos_prod {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ} {f : ι → ℤ → ℝ}
    (hf : ∀ i, PositiveTest s p (f i)) (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) :
    PositiveTest s (productNiltestBudget (raisedNiltestBudget p)) (fun n => ∏ i, f i n) := by
  classical
  let R := fun i => Classical.choice (pos_model (hf i) hp)
  let L := fun i => (R i).L
  let : ∀ i, LieRing (L i) := fun i => (R i).lie
  let : ∀ i, LieAlgebra ℚ (L i) := fun i => (R i).algebra
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i) := fun i => (R i).topology
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i) := fun i => (R i).topologicalAdd
  let : ∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i) := fun i => (R i).continuousSMul
  let : ∀ i, T2Space (ℝ ⊗[ℚ] L i) := fun i => (R i).hausdorff
  let D := fun i => (R i).model
  let T := fun i => (R i).test
  let : FiniteDimensional ℚ (∀ i, L i) :=
    (RationalFilteredNilmanifold.productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, L i)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis D)
  have hp' : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  have hι' : (Fintype.card ι : ℝ) ≤ raisedNiltestBudget p := hι.trans (le_raisedNiltestBudget p)
  let S := RationalFilteredNilmanifold.piNiltest D T hp' hι' (fun i => (R i).complexity)
  refine .of_test (RationalFilteredNilmanifold.pi D) le_rfl S
    (RationalFilteredNilmanifold.piNiltest_unit_interval D T hp' hι'
      (fun i => (R i).complexity) (fun i => (R i).positive))
    (RationalFilteredNilmanifold.piNiltest_complexity D T hp' hι' (fun i => (R i).complexity)) ?_
  intro n
  have he (i : ι) : (T i).eval (fun _ : Unit => n) = (f i n : ℂ) := by
    apply Complex.ext
    · exact ((R i).eval n).symm
    · simpa only [Complex.ofReal_im] using ((T i).unit_interval_eval (R i).positive _).1
  change (∏ i, f i n) = ((RationalFilteredNilmanifold.piNiltest D T hp' hι'
    (fun i => (R i).complexity)).eval (fun _ : Unit => n)).re
  rw [RationalFilteredNilmanifold.piNiltest_eval]
  simp_rw [he]
  rw [← Complex.ofReal_prod]
  rfl

theorem cpx_prod {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ} {f : ι → ℤ → ℂ}
    (hf : ∀ i, ComplexTest s p (f i)) (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) :
    ComplexTest s (productNiltestBudget (raisedNiltestBudget p)) (fun n => ∏ i, f i n) := by
  classical
  let R := fun i => Classical.choice (cpx_model (hf i) hp)
  let L := fun i => (R i).L
  let : ∀ i, LieRing (L i) := fun i => (R i).lie
  let : ∀ i, LieAlgebra ℚ (L i) := fun i => (R i).algebra
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i) := fun i => (R i).topology
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i) := fun i => (R i).topologicalAdd
  let : ∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i) := fun i => (R i).continuousSMul
  let : ∀ i, T2Space (ℝ ⊗[ℚ] L i) := fun i => (R i).hausdorff
  let D := fun i => (R i).model
  let T := fun i => (R i).test
  let : FiniteDimensional ℚ (∀ i, L i) :=
    (RationalFilteredNilmanifold.productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, L i)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis D)
  have hp' : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  have hι' : (Fintype.card ι : ℝ) ≤ raisedNiltestBudget p := hι.trans (le_raisedNiltestBudget p)
  let S := RationalFilteredNilmanifold.piNiltest D T hp' hι' (fun i => (R i).complexity)
  refine .of_test (RationalFilteredNilmanifold.pi D) le_rfl S ?_
    (RationalFilteredNilmanifold.piNiltest_complexity D T hp' hι' (fun i => (R i).complexity)) ?_
  · intro z
    change ‖∏ i, (T i).observable (RationalFilteredNilmanifold.productProjection D i z)‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => (R i).bound _)
  · intro n
    change (∏ i, f i n) = (RationalFilteredNilmanifold.piNiltest D T hp' hι'
      (fun i => (R i).complexity)).eval (fun _ : Unit => n)
    rw [RationalFilteredNilmanifold.piNiltest_eval]
    exact Finset.prod_congr rfl (fun i _ => (R i).eval n)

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

theorem exists_budget (m : ℕ) :
    ∃ C : ℕ, ∀ p : ℝ, 2 ≤ p →
      productNiltestBudget (raisedNiltestBudget (p + m)) ≤ (2 + p) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let r : Polynomial ℕ := (X + m) + (X + m + 2) ^ 2 + 3
  let P : Polynomial ℕ := (r + 2) ^ 2 + r + (r + (r ^ 2 + r + 3) ^ 2) + r ^ 2 + 4
  obtain ⟨N, -, hN⟩ := exists_natPolynomial_eval_budget P
  refine ⟨(N + 1) * N, fun p hp => ?_⟩
  have h := hN p (by linarith)
  have he : productNiltestBudget (raisedNiltestBudget (p + m)) =
      Polynomial.eval₂ (Nat.castRingHom ℝ) p P := by
    simp [P, r, X, Polynomial.eval₂_pow, productNiltestBudget, productObservableLipBudget,
      raisedNiltestBudget]
  rw [he]
  exact h.trans (pow_conv N hp)

end TestsProducts

theorem exists_Nils_prod (m : ℕ) : ∃ C : ℕ, ∀ (s : ℕ) (p : ℝ), 2 ≤ p →
    ∀ F : Fin m → ℤ → ℝ, (∀ i, F i ∈ Nils s p) →
      (fun n => ∏ i, F i n) ∈ Nils s ((2 + p) ^ C) := by
  obtain ⟨C, hC⟩ := TestsProducts.exists_budget m
  refine ⟨C, fun s p hp F hF => ?_⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h := TestsProducts.pos_prod (ι := Fin m) (p := p + m)
    (fun i => TestsProducts.pos_mono (hF i) (by linarith)) (by linarith) (by simp; linarith)
  exact TestsProducts.pos_mono h (hC p hp)

theorem exists_NilC_prod (m : ℕ) : ∃ C : ℕ, ∀ (s : ℕ) (p : ℝ), 2 ≤ p →
    ∀ F : Fin m → ℤ → ℂ, (∀ i, F i ∈ NilC s p) →
      (fun n => ∏ i, F i n) ∈ NilC s ((2 + p) ^ C) := by
  obtain ⟨C, hC⟩ := TestsProducts.exists_budget m
  refine ⟨C, fun s p hp F hF => ?_⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h := TestsProducts.cpx_prod (ι := Fin m) (p := p + m)
    (fun i => TestsProducts.cpx_mono (hF i) (by linarith)) (by linarith) (by simp; linarith)
  exact TestsProducts.cpx_mono h (hC p hp)

theorem torus_mem_Nils (D : ℕ) (α β : Fin D → UnitAddCircle)
    (F : (Fin D → UnitAddCircle) → ℝ) (K : NNReal) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1)
    (hL : LipschitzWith K F) :
    (fun n : ℤ => F (n • α + β)) ∈ Nils 1 (2 + D + Real.log (2 + K)) := by
  choose a ha using fun i => TestsProducts.torus_lift (α i)
  choose b hb using fun i => TestsProducts.torus_lift (β i)
  have hlog := TestsProducts.log_budget D K
  have hlog0 : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by have := K.coe_nonneg; linarith)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hnn : (0 : ℝ) ≤ 2 + D + Real.log (2 + K) := by linarith
  refine PositiveTest.of_test (RationalTorus.nilmanifold D) le_rfl
    (RationalTorus.realAffineNiltest (Equiv.refl (Fin D)) F b a K hF hL)
    (RationalTorus.realAffineNiltest_unitInterval _ _ _ _ _ _ _)
    (RationalTorus.realAffineNiltest_complexity _ _ _ _ _ _ _ hnn (by linarith) (by linarith)) ?_
  intro n
  unfold RationalTorus.realAffineNiltest
  rw [RationalTorus.affineNiltest_eval]
  simp only [Finset.univ_unique, Finset.sum_singleton, Equiv.refl_symm, Equiv.refl_apply,
    RationalTorus.reindexedRealObservable, Complex.ofReal_re]
  rw [← TestsProducts.torus_point_eq D α β a b ha hb n]
  simp

theorem torus_mem_NilC (D : ℕ) (α β : Fin D → UnitAddCircle)
    (F : (Fin D → UnitAddCircle) → ℂ) (K : NNReal) (hF : ∀ v, ‖F v‖ ≤ 1)
    (hL : LipschitzWith K F) :
    (fun n : ℤ => F (n • α + β)) ∈ NilC 1 (2 + D + Real.log (2 + K)) := by
  choose a ha using fun i => TestsProducts.torus_lift (α i)
  choose b hb using fun i => TestsProducts.torus_lift (β i)
  have hlog := TestsProducts.log_budget D K
  have hlog0 : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by have := K.coe_nonneg; linarith)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hnn : (0 : ℝ) ≤ 2 + D + Real.log (2 + K) := by linarith
  have hF' : ∀ v, ‖F v‖ ≤ ((1 : NNReal) : ℝ) := by simpa using hF
  refine ComplexTest.of_test (RationalTorus.nilmanifold D) le_rfl
    (RationalTorus.affineNiltest D b (fun _ : Unit => a) F 1 K hF' hL)
    (fun z => hF _)
    (RationalTorus.affineNiltest_complexity _ _ _ _ _ _ _ _ hnn (by linarith) (by
      simpa only [NNReal.coe_one, show (2 : ℝ) + 1 = 3 by norm_num] using hlog)) ?_
  intro n
  rw [RationalTorus.affineNiltest_eval]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [← TestsProducts.torus_point_eq D α β a b ha hb n]
  simp

end MultilinearJumps

end
