module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Nilseq.TauQuant
public import MultipleRecurrence.Nilseq.Motion
public import OAI.Combinatorics.Progressions.Nilpotent.BCHSmoothPartitionBudget
public import OAI.Combinatorics.Progressions.Estimates.RationalPowerHeight

/-! # Property N4 layer: slow time replacement

`motion_slow_time_replacement` (source `cert:motion`, slow time replacement): replacing `E(v)` by
its time-free part `E₀ = E(v₀, 0, 0)` moves `q(v)Γ` by at most `exp((t + C)^C) 𝒱_A(E)`.  The factor
`Φ R` cancels in the right-invariant distance, and the difference of the logarithms of `E(v)` and
`E₀(v)` consists of temporal terms, bounded coordinatewise by the visible size; the distance is
then estimated by the library coordinate bound `dist_le_bchBoxMetricConstant`. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W62C
section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι]

noncomputable def orb (g : AMap F) : F.realification.PolynomialOrbit (fun _ : Var => 1) :=
  F.realification.polynomialOrbitOfLog g.log ((F.realification.mem_adaptedSubmodule _ _).mp g.coord.property)

theorem orb_mul (g h : AMap F) : orb (g * h) = orb g * orb h := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact map_lieBCH (F.realification.adaptedLieSubalgebra (fun _ : Var => 1)).incl s g.coord h.coord

theorem eval_log_eq (g : AMap F) (x : Var → ℚ) :
    eval x g.log = ∑ α ∈ idxBox s, (α.prod fun i n => x i ^ n) • coefficients g.log α := by
  classical
  conv_lhs => rw [← sum_monomial_coefficients g.log]
  have hsub : (coefficients g.log).support ⊆ idxBox s := by
    intro α hα
    apply ClosureAux.mem_idxBox_of_deg_le
    by_contra hdeg
    exact (Finsupp.mem_support_iff.mp hα) (ClosureAux.coefficients_log_eq_zero g α (not_le.mp hdeg))
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun α _ => by simp [monomial]), map_sum]
  simp only [eval_monomial]

theorem repr_eval (b : Module.Basis ι ℚ L) (g : AMap F) (v : Var → ℤ) (i : ι) :
    (b.baseChange ℝ).repr (eval (fun j => (v j : ℚ)) g.log) i =
      ∑ α ∈ idxBox s, monomialScale (fun j => (v j : ℝ)) α * g.coef b α i := by
  rw [eval_log_eq, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Rat.cast_smul_eq_qsmul ℝ, map_smul, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  simp [monomialScale, Finsupp.prod]

theorem coef_timeFree (b : Module.Basis ι ℚ L) (g : AMap F) (α : MultiIndex) (i : ι) :
    g.timeFree.coef b α i = if α 1 = 0 ∧ α 2 = 0 then g.coef b α i else 0 := by
  unfold AMap.coef
  have : g.timeFree.log = timeFreePoly g.log := rfl
  rw [this, coefficients_timeFreePoly]
  split_ifs <;> simp

theorem monomialScale_two (α : MultiIndex) : monomialScale (fun _ : Var => (2 : ℝ)) α = 2 ^ deg α := by
  unfold monomialScale
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ClosureAux.deg_eq_sum]
  simp [Finset.prod_pow_eq_pow_sum]

theorem monomialScale_mul' (A B : Var → ℝ) (α : MultiIndex) :
    monomialScale (fun i => A i * B i) α = monomialScale A α * monomialScale B α := by
  unfold monomialScale
  rw [← Finsupp.prod_mul]
  exact Finsupp.prod_congr (fun i _ => mul_pow _ _ _)

theorem monomialScale_v_le (A : Var → ℝ) (v : Var → ℤ) (hv : ∀ i, 0 ≤ v i ∧ (v i : ℝ) ≤ 2 * A i)
    (α : MultiIndex) :
    0 ≤ monomialScale (fun j => (v j : ℝ)) α ∧
      monomialScale (fun j => (v j : ℝ)) α ≤ 2 ^ deg α * monomialScale A α := by
  have h0 : ∀ i, (0 : ℝ) ≤ (v i : ℝ) := fun i => by exact_mod_cast (hv i).1
  refine ⟨Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _, ?_⟩
  rw [← monomialScale_two, ← monomialScale_mul']
  unfold monomialScale Finsupp.prod
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (h0 i) _)
    (fun i _ => pow_le_pow_left₀ (h0 i) (hv i).2 _)


theorem abs_term_le (b : Module.Basis ι ℚ L) (g : AMap F) (A : Var → ℝ) (hA : ∀ i, 1 ≤ A i) (X : ℝ)
    (hX : 0 ≤ X) (v : Var → ℤ) (hv : ∀ i, 0 ≤ v i ∧ (v i : ℝ) ≤ 2 * A i) (α : MultiIndex) (i : ι)
    (h : |g.coef b α i| * monomialScale A α ≤ X) :
    |monomialScale (fun j => (v j : ℝ)) α * g.coef b α i| ≤ 2 ^ s * X := by
  have hApos : 0 < monomialScale A α := monomialScale_pos A (fun i => by linarith [hA i]) α
  by_cases hd : s < deg α
  · rw [ClosureAux.coef_eq_zero_of_deg b g α i hd]
    simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ s) hX
  · have hd' : deg α ≤ s := not_lt.mp hd
    obtain ⟨h0, h1⟩ := monomialScale_v_le A v hv α
    rw [abs_mul, abs_of_nonneg h0]
    calc monomialScale (fun j => (v j : ℝ)) α * |g.coef b α i|
        ≤ (2 ^ deg α * monomialScale A α) * |g.coef b α i| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = 2 ^ deg α * (|g.coef b α i| * monomialScale A α) := by ring
      _ ≤ 2 ^ s * X := by
          apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hd') h (by positivity) (by positivity)

theorem abs_coord_le (b : Module.Basis ι ℚ L) (g : AMap F) (A : Var → ℝ) (hA : ∀ i, 1 ≤ A i) (X : ℝ)
    (hX : 0 ≤ X) (v : Var → ℤ) (hv : ∀ i, 0 ≤ v i ∧ (v i : ℝ) ≤ 2 * A i) (i : ι)
    (h : ∀ α, |g.coef b α i| * monomialScale A α ≤ X) :
    |(b.baseChange ℝ).repr (eval (fun j => (v j : ℚ)) g.log) i| ≤ (s + 1) ^ 3 * 2 ^ s * X := by
  rw [repr_eval]
  calc _ ≤ ∑ α ∈ idxBox s, |monomialScale (fun j => (v j : ℝ)) α * g.coef b α i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α ∈ idxBox s, 2 ^ s * X :=
        Finset.sum_le_sum fun α _ => abs_term_le b g A hA X hX v hv α i (h α)
    _ = (idxBox s).card * (2 ^ s * X) := by simp
    _ ≤ (s + 1) ^ 3 * (2 ^ s * X) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast ClosureAux.card_idxBox_le s
    _ = _ := by ring

theorem abs_coord_sub_le (b : Module.Basis ι ℚ L) (g : AMap F) (A : Var → ℝ) (hA : ∀ i, 1 ≤ A i)
    (v : Var → ℤ) (hv : ∀ i, 0 ≤ v i ∧ (v i : ℝ) ≤ 2 * A i) (i : ι) :
    |(b.baseChange ℝ).repr (eval (fun j => (v j : ℚ)) g.log) i -
      (b.baseChange ℝ).repr (eval (fun j => (v j : ℚ)) g.timeFree.log) i| ≤
      (s + 1) ^ 3 * 2 ^ s * g.visible b A := by
  have hApos : ∀ i, 0 < A i := fun i => by linarith [hA i]
  rw [repr_eval, repr_eval, ← Finset.sum_sub_distrib]
  have hterm : ∀ α ∈ idxBox s,
      |monomialScale (fun j => (v j : ℝ)) α * g.coef b α i -
        monomialScale (fun j => (v j : ℝ)) α * g.timeFree.coef b α i| ≤ 2 ^ s * g.visible b A := by
    intro α hα
    rw [← mul_sub, coef_timeFree]
    by_cases ht : α 1 = 0 ∧ α 2 = 0
    · simp only [ht, and_self, ite_true, sub_self, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (ClosureAux.visible_nonneg b A g)
    · simp only [ht, ite_false, sub_zero]
      apply abs_term_le b g A hA _ (ClosureAux.visible_nonneg b A g) v hv α i
      have hT : Temporal α := by
        unfold Temporal; by_contra hh; apply ht; omega
      calc |g.coef b α i| * monomialScale A α ≤ g.coefNorm b α * monomialScale A α :=
            mul_le_mul_of_nonneg_right (ClosureAux.abs_coef_le_coefNorm b g α i)
              (monomialScale_pos A hApos α).le
        _ = monomialScale A α * g.coefNorm b α := mul_comm _ _
        _ ≤ _ := ClosureAux.le_visible hApos b g hα hT
  calc _ ≤ ∑ α ∈ idxBox s, |monomialScale (fun j => (v j : ℝ)) α * g.coef b α i -
        monomialScale (fun j => (v j : ℝ)) α * g.timeFree.coef b α i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α ∈ idxBox s, 2 ^ s * g.visible b A := Finset.sum_le_sum hterm
    _ = (idxBox s).card * (2 ^ s * g.visible b A) := by simp
    _ ≤ (s + 1) ^ 3 * (2 ^ s * g.visible b A) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (ClosureAux.visible_nonneg b A g))
        exact_mod_cast ClosureAux.card_idxBox_le s
    _ = _ := by ring


theorem slow_mul_le (b : Module.Basis ι ℚ L) (g : AMap F) (A : Var → ℝ) (hA : ∀ i, 1 ≤ A i) (B : ℝ)
    (h : g.IsSlow b A B) (α : MultiIndex) (i : ι) :
    |g.coef b α i| * monomialScale A α ≤ B := by
  have hApos : 0 < monomialScale A α := monomialScale_pos A (fun i => by linarith [hA i]) α
  calc _ ≤ B / monomialScale A α * monomialScale A α :=
        mul_le_mul_of_nonneg_right (h α i) hApos.le
    _ = B := div_mul_cancel₀ _ hApos.ne'

theorem slow_mul_le_timeFree (b : Module.Basis ι ℚ L) (g : AMap F) (A : Var → ℝ) (hA : ∀ i, 1 ≤ A i)
    (B : ℝ) (hB : 0 ≤ B) (h : g.IsSlow b A B) (α : MultiIndex) (i : ι) :
    |g.timeFree.coef b α i| * monomialScale A α ≤ B := by
  rw [coef_timeFree]
  split_ifs
  · exact slow_mul_le b g A hA B h α i
  · simpa using hB

theorem pow_bound (s : ℕ) : ((s : ℝ) + 1) ^ 3 * 2 ^ s ≤ Real.exp (4 * s) := by
  have h1 : (s : ℝ) + 1 ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc ((s : ℝ) + 1) ^ 3 * 2 ^ s ≤ Real.exp s ^ 3 * Real.exp 1 ^ s := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) h1 3)
          (pow_le_pow_left₀ (by norm_num) h2 s) (by positivity) (by positivity)
    _ = Real.exp (4 * s) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring

end

section Main

theorem budget_arith (t : ℝ) (ht : 2 ≤ t) (s Dc : ℕ) (hD : 2 ≤ Dc) :
    (t + 1 + 4 * s + Dc) ^ Dc + 4 * s ≤ (t + ((Dc + 8 * s + 3 : ℕ) : ℝ)) ^ (Dc + 8 * s + 3) := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hDr : (2 : ℝ) ≤ Dc := by exact_mod_cast hD
  set x : ℝ := t + 1 + 4 * s + Dc with hx
  set y : ℝ := t + ((Dc + 8 * s + 3 : ℕ) : ℝ) with hy
  have hxy : x ≤ y := by rw [hx, hy]; push_cast; linarith
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hy2 : 2 ≤ y := by rw [hy]; push_cast; linarith
  have h1 : x ^ Dc ≤ y ^ Dc := pow_le_pow_left₀ (by linarith) hxy _
  have h2 : y ^ Dc * y ≤ y ^ (Dc + 8 * s + 3) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : x ≤ x ^ Dc := by
    simpa using pow_le_pow_right₀ hx1 (show 1 ≤ Dc by omega)
  have h4 : (4 : ℝ) * s ≤ x := by rw [hx]; linarith
  have h5 : (0 : ℝ) ≤ x ^ Dc := by positivity
  nlinarith

end Main
end W62C

theorem motion_slow_time_replacement (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (t : ℝ), 2 ≤ t → D.GeometryComplexityLE t →
      ∀ (A : Var → ℝ), (∀ i, 1 ≤ A i) → ∀ (U : MGSub D.filtration) (q : AMap D.filtration) (m : ℕ)
      (Sp : Splitting D.basis A (Real.exp t) m U q) (v : Var → ℤ), (∀ i, 0 ≤ v i ∧ (v i : ℝ) ≤ 2 * A i) →
      letI := D.metricSpace
      dist (q.point D v) ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v) ≤
        Real.exp ((t + C) ^ C) * Sp.E.visible D.basis A := by
  obtain ⟨Dc, hDc, hbox⟩ := exists_bchBoxMetricConstant_exp_bound s 1
  refine ⟨Dc + 8 * s + 3, by omega, ?_⟩
  intro L _ _ d _ _ _ _ D t ht hgeo A hA U q m Sp v hv
  let _ := D.metricSpace
  let := NilpotentLieBCHGroup.rightMetricSpace
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  have ht0 : 0 ≤ t := by linarith
  set p : ℝ := t + 1 + 4 * s with hp
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  -- the three group elements
  let X : AMap D.filtration → D.RealGroup := fun g =>
    D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v (W62C.orb g)
  have hXmul : ∀ g h, X (g * h) = X g * X h := fun g h => by
    simp only [X, W62C.orb_mul, map_mul]
  have hpt : ∀ g : AMap D.filtration, g.point D v = QuotientGroup.mk (X g) := fun g => rfl
  have hcoord : ∀ g : AMap D.filtration, (X g).coord = eval (fun j => (v j : ℚ)) g.log := fun g => rfl
  have hApos : ∀ i, 0 < A i := fun i => by linarith [hA i]
  have hexp0 : (0 : ℝ) ≤ Real.exp t := (Real.exp_pos t).le
  have hexp1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht0
  have hcard : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 3 * 2 ^ s := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num))
  let H : ℕ := ⌈Real.exp t⌉₊
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp (hgeo.2.2.1 i j k)
  let Bn : NNReal := Real.toNNReal (((s : ℝ) + 1) ^ 3 * 2 ^ s * Real.exp t)
  have hBn : (Bn : ℝ) = ((s : ℝ) + 1) ^ 3 * 2 ^ s * Real.exp t := Real.coe_toNNReal _ (by positivity)
  have hB1 : 1 ≤ Bn := by
    rw [← NNReal.coe_le_coe, hBn, NNReal.coe_one]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul hcard hexp1 (by norm_num) (by positivity)
  have hvis0 := ClosureAux.visible_nonneg D.basis A Sp.E
  have hδ : 0 ≤ ((s : ℝ) + 1) ^ 3 * 2 ^ s * Sp.E.visible D.basis A := by positivity
  have hxB : ∀ i, |(D.basis.baseChange ℝ).repr (X Sp.E).coord i| ≤ Bn := fun i => by
    rw [hcoord, hBn]
    exact W62C.abs_coord_le D.basis Sp.E A hA _ hexp0 v hv i
      (fun α => W62C.slow_mul_le D.basis Sp.E A hA _ Sp.slow α i)
  have hyB : ∀ i, |(D.basis.baseChange ℝ).repr (X Sp.E.timeFree).coord i| ≤ Bn := fun i => by
    rw [hcoord, hBn]
    exact W62C.abs_coord_le D.basis Sp.E.timeFree A hA _ hexp0 v hv i
      (fun α => W62C.slow_mul_le_timeFree D.basis Sp.E A hA _ hexp0 Sp.slow α i)
  have hxy : ∀ i, |(D.basis.baseChange ℝ).repr (X Sp.E).coord i -
      (D.basis.baseChange ℝ).repr (X Sp.E.timeFree).coord i| ≤
        ((s : ℝ) + 1) ^ 3 * 2 ^ s * Sp.E.visible D.basis A := fun i => by
    rw [hcoord, hcoord]
    exact W62C.abs_coord_sub_le D.basis Sp.E A hA v hv i
  have hdist := NilpotentLieBCHGroup.dist_le_bchBoxMetricConstant (D.basis.baseChange ℝ)
    (lieStructureConstants D.basis) (fun i j k => (realLieBasis_structure D.basis i j k).symm) hc
    Bn hB1 hδ (X Sp.E) (X Sp.E.timeFree) hxB hyB hxy
  have hconst : (bchBoxMetricConstant s d H Bn : ℝ) ≤ Real.exp ((p + Dc) ^ Dc) := by
    apply hbox d H Bn p (by positivity) (hgeo.1.trans (by rw [hp]; linarith))
    · exact (ceil_exp_le_exp_add_one ht0).trans (Real.exp_le_exp.mpr (by rw [hp]; linarith))
    · rw [hBn, pow_one]
      calc _ ≤ Real.exp (4 * s) * Real.exp t :=
            mul_le_mul_of_nonneg_right (W62C.pow_bound s) hexp0
        _ = Real.exp (t + 4 * s) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.mpr (by rw [hp]; linarith)
  have hQ : dist (q.point D v) ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v) ≤ dist (X Sp.E) (X Sp.E.timeFree) := by
    have hproj := NilpotentLieBCHGroup.quotientMetricSpace_lipschitz_mk (D.basis.baseChange ℝ) D.realLattice
      D.realLattice_closed_discrete.1
    have hiso := NilpotentLieBCHGroup.rightMetricSpace_isometry_mul_right
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ) (X Sp.Φ * X Sp.R)
    have hq : (Sp.E * Sp.Φ * Sp.R).point D v = q.point D v := by rw [Sp.mul_eq]
    have hq' : (Sp.E.timeFree * Sp.Φ * Sp.R).point D v =
        QuotientGroup.mk (X Sp.E.timeFree * (X Sp.Φ * X Sp.R)) := by
      rw [hpt, hXmul, hXmul, mul_assoc]
    rw [hq', ← hq, hpt, hXmul, hXmul, mul_assoc]
    calc _ ≤ 1 * dist (X Sp.E * (X Sp.Φ * X Sp.R)) (X Sp.E.timeFree * (X Sp.Φ * X Sp.R)) :=
          hproj.dist_le_mul _ _
      _ = _ := by rw [one_mul]; exact hiso.dist_eq _ _
  have hfin : (bchBoxMetricConstant s d H Bn : ℝ) * (((s : ℝ) + 1) ^ 3 * 2 ^ s * Sp.E.visible D.basis A) ≤
      Real.exp ((t + ((Dc + 8 * s + 3 : ℕ) : ℝ)) ^ (Dc + 8 * s + 3)) * Sp.E.visible D.basis A := by
    calc _ ≤ Real.exp ((p + Dc) ^ Dc) * (((s : ℝ) + 1) ^ 3 * 2 ^ s * Sp.E.visible D.basis A) :=
          mul_le_mul_of_nonneg_right hconst hδ
      _ ≤ Real.exp ((p + Dc) ^ Dc) * (Real.exp (4 * s) * Sp.E.visible D.basis A) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (W62C.pow_bound s) hvis0
      _ = Real.exp ((p + Dc) ^ Dc + 4 * s) * Sp.E.visible D.basis A := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hvis0
          apply Real.exp_le_exp.mpr
          have := W62C.budget_arith t ht s Dc hDc
          rw [hp]; exact this
  rw [Fintype.card_fin] at hdist
  exact hQ.trans (hdist.trans hfin)

end MultilinearJumps.Nilseq

end
