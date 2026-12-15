module

public import MultipleRecurrence.Nilseq.QuotObsDesc
public import MultipleRecurrence.Nilseq.SlowTime
public import OAI.Combinatorics.Progressions.Nilpotent.BCHUniformQuotientCharts

/-! # Property N4 layer: quotient observations, the slow time factor `E₀(u)`

`a0 D E S u = E(S u, 0, 0)` as an element of the real group, its relation to the orbit of
`E.timeFree`, the coordinate bounds from slowness and the resulting Lipschitz bounds in `u` and
for left multiplication. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators NNReal

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W67A

open OAI.Erdos3.NilpotentLieBCHGroup OAI.Erdos3.RationalFilteredNilmanifold

section Time
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)

/-- the coordinates of `E₀(u) = E(S u, 0, 0)` -/
noncomputable def a0coord (E : AMap D.filtration) (S : ℕ) (u : ℝ) (i : Fin d) : ℝ :=
  ∑ α ∈ idxBox (s + 1), if α 1 = 0 ∧ α 2 = 0 then ((S : ℝ) * u) ^ (α 0) * E.coef D.basis α i else 0

/-- `E₀(u) = E(S u, 0, 0)` as an element of the real group -/
noncomputable def a0 (E : AMap D.filtration) (S : ℕ) (u : ℝ) : D.RealGroup :=
  ⟨(D.basis.baseChange ℝ).equivFun.symm (a0coord D E S u)⟩

theorem repr_a0 (E : AMap D.filtration) (S : ℕ) (u : ℝ) (i : Fin d) :
    (D.basis.baseChange ℝ).repr (a0 D E S u).coord i = a0coord D E S u i := by
  change (D.basis.baseChange ℝ).equivFun ((D.basis.baseChange ℝ).equivFun.symm (a0coord D E S u)) i = _
  rw [LinearEquiv.apply_symm_apply]

theorem monomialScale_time (x : ℝ) (α : MultiIndex) (h1 : α 1 = 0) (h2 : α 2 = 0) (a b : ℝ) :
    monomialScale (![x, a, b] : Var → ℝ) α = x ^ (α 0) := by
  unfold monomialScale
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp [h1, h2]

theorem a0_eq_orb (E : AMap D.filtration) (S : ℕ) (hS : 0 < S) (v : Var → ℤ) :
    a0 D E S ((v 0 : ℝ) / S) =
      D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v (W62C.orb E.timeFree) := by
  apply NilpotentLieBCHGroup.ext
  apply (D.basis.baseChange ℝ).repr.injective
  ext i
  rw [repr_a0]
  change _ = (D.basis.baseChange ℝ).repr (eval (fun j => (v j : ℚ)) E.timeFree.log) i
  rw [W62C.repr_eval]
  unfold a0coord
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [W62C.coef_timeFree]
  by_cases h : α 1 = 0 ∧ α 2 = 0
  · simp only [h, and_self, ite_true]
    have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    have : monomialScale (fun j => (v j : ℝ)) α = (v 0 : ℝ) ^ (α 0) := by
      have := monomialScale_time (v 0 : ℝ) α h.1 h.2 (v 1 : ℝ) (v 2 : ℝ)
      convert this using 2
      ext j; fin_cases j <;> rfl
    rw [this]
    congr 2
    field_simp
  · simp [h]


theorem sides_scale (S T₀ : ℕ) (α : MultiIndex) (h1 : α 1 = 0) (h2 : α 2 = 0) :
    monomialScale (sides S T₀) α = (S : ℝ) ^ (α 0) :=
  monomialScale_time (S : ℝ) α h1 h2 T₀ T₀

theorem abs_a0coord_le (E : AMap D.filtration) (S T₀ : ℕ) (hS : 1 ≤ S) (B : ℝ) (hB : 0 ≤ B)
    (h : E.IsSlow D.basis (sides S T₀) B) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (i : Fin d) :
    |a0coord D E S u i| ≤ ((s + 2 : ℝ)) ^ 3 * B := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  unfold a0coord
  have hterm : ∀ α ∈ idxBox (s + 1), |(if α 1 = 0 ∧ α 2 = 0 then ((S : ℝ) * u) ^ (α 0) * E.coef D.basis α i else 0)| ≤ B := by
    intro α _
    by_cases hα : α 1 = 0 ∧ α 2 = 0
    · simp only [hα, and_self, ite_true]
      have hc := h α i
      rw [sides_scale S T₀ α hα.1 hα.2] at hc
      rw [abs_mul, abs_pow, abs_of_nonneg (mul_nonneg hS0.le hu0)]
      have hSn : (0 : ℝ) < (S : ℝ) ^ (α 0) := pow_pos hS0 _
      calc ((S : ℝ) * u) ^ (α 0) * |E.coef D.basis α i| ≤ (S : ℝ) ^ (α 0) * (B / (S : ℝ) ^ (α 0)) := by
            apply mul_le_mul _ hc (abs_nonneg _) hSn.le
            exact pow_le_pow_left₀ (mul_nonneg hS0.le hu0) (by nlinarith) _
        _ = B := by field_simp
    · simp [hα, hB]
  calc _ ≤ ∑ α ∈ idxBox (s + 1), |(if α 1 = 0 ∧ α 2 = 0 then ((S : ℝ) * u) ^ (α 0) * E.coef D.basis α i else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α ∈ idxBox (s + 1), B := Finset.sum_le_sum hterm
    _ = (idxBox (s + 1)).card * B := by simp
    _ ≤ ((s + 2 : ℝ)) ^ 3 * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        have := ClosureAux.card_idxBox_le (s + 1)
        have h2 : (((s + 1 + 1) ^ 3 : ℕ) : ℝ) = ((s + 2 : ℝ)) ^ 3 := by push_cast; ring
        rw [← h2]; exact_mod_cast this

theorem abs_a0coord_sub_le (E : AMap D.filtration) (S T₀ : ℕ) (hS : 1 ≤ S) (B : ℝ) (hB : 0 ≤ B)
    (h : E.IsSlow D.basis (sides S T₀) B) (u u' : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hu0' : 0 ≤ u') (hu1' : u' ≤ 1) (i : Fin d) :
    |a0coord D E S u i - a0coord D E S u' i| ≤ ((s + 1 : ℝ)) * (s + 2) ^ 3 * B * |u - u'| := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  unfold a0coord
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ α ∈ idxBox (s + 1),
      |(if α 1 = 0 ∧ α 2 = 0 then ((S : ℝ) * u) ^ (α 0) * E.coef D.basis α i else 0) -
        (if α 1 = 0 ∧ α 2 = 0 then ((S : ℝ) * u') ^ (α 0) * E.coef D.basis α i else 0)| ≤
        (s + 1 : ℝ) * B * |u - u'| := by
    intro α hαm
    by_cases hα : α 1 = 0 ∧ α 2 = 0
    · simp only [hα, and_self, ite_true]
      rw [← sub_mul, abs_mul]
      have hc := h α i
      rw [sides_scale S T₀ α hα.1 hα.2] at hc
      have hSn : (0 : ℝ) < (S : ℝ) ^ (α 0) := pow_pos hS0 _
      have hdeg : α 0 ≤ s + 1 := by
        have := (Finset.mem_Iic.mp hαm) 0
        simpa using this
      have hB0 : 0 ≤ B / (S : ℝ) ^ (α 0) := div_nonneg hB hSn.le
      have hS1 : |(S : ℝ) * u - (S : ℝ) * u'| = S * |u - u'| := by
        rw [← mul_sub, abs_mul, abs_of_pos hS0]
      have hmax : max |(S : ℝ) * u| |(S : ℝ) * u'| ≤ S := by
        apply max_le
        · rw [abs_of_nonneg (mul_nonneg hS0.le hu0)]; nlinarith
        · rw [abs_of_nonneg (mul_nonneg hS0.le hu0')]; nlinarith
      have hpow : |((S : ℝ) * u) ^ (α 0) - ((S : ℝ) * u') ^ (α 0)| ≤
          (α 0 : ℝ) * (S : ℝ) ^ (α 0) * |u - u'| := by
        rcases Nat.eq_zero_or_pos (α 0) with h0 | h0
        · rw [h0]; simp
        · obtain ⟨m, hm⟩ : ∃ m, α 0 = m + 1 := ⟨α 0 - 1, by omega⟩
          have hp := abs_pow_sub_pow_le (a := (S : ℝ) * u) (b := (S : ℝ) * u') (n := α 0)
          rw [hS1] at hp
          have hm' : max |(S : ℝ) * u| |(S : ℝ) * u'| ^ (α 0 - 1) ≤ (S : ℝ) ^ (α 0 - 1) :=
            pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax _
          calc _ ≤ S * |u - u'| * (α 0 : ℝ) * max |(S : ℝ) * u| |(S : ℝ) * u'| ^ (α 0 - 1) := by
                exact hp
            _ ≤ S * |u - u'| * (α 0 : ℝ) * (S : ℝ) ^ (α 0 - 1) := by gcongr
            _ = (α 0 : ℝ) * ((S : ℝ) * (S : ℝ) ^ (α 0 - 1)) * |u - u'| := by ring
            _ = _ := by
                rw [← pow_succ']
                congr 3; omega
      calc |((S : ℝ) * u) ^ (α 0) - ((S : ℝ) * u') ^ (α 0)| * |E.coef D.basis α i|
          ≤ ((α 0 : ℝ) * (S : ℝ) ^ (α 0) * |u - u'|) * (B / (S : ℝ) ^ (α 0)) :=
            mul_le_mul hpow hc (abs_nonneg _) (by positivity)
        _ = (α 0 : ℝ) * B * |u - u'| := by field_simp
        _ ≤ (s + 1 : ℝ) * B * |u - u'| := by
            have : (α 0 : ℝ) ≤ s + 1 := by exact_mod_cast hdeg
            gcongr
    · simp only [hα, ite_false, sub_self, abs_zero]; positivity
  calc _ ≤ ∑ α ∈ idxBox (s + 1), |(if α 1 = 0 ∧ α 2 = 0 then ((S : ℝ) * u) ^ (α 0) * E.coef D.basis α i else 0) -
        (if α 1 = 0 ∧ α 2 = 0 then ((S : ℝ) * u') ^ (α 0) * E.coef D.basis α i else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α ∈ idxBox (s + 1), (s + 1 : ℝ) * B * |u - u'| := Finset.sum_le_sum hterm
    _ = (idxBox (s + 1)).card * ((s + 1 : ℝ) * B * |u - u'|) := by simp
    _ ≤ ((s + 2 : ℝ)) ^ 3 * ((s + 1 : ℝ) * B * |u - u'|) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := ClosureAux.card_idxBox_le (s + 1)
        have h2 : (((s + 1 + 1) ^ 3 : ℕ) : ℝ) = ((s + 2 : ℝ)) ^ 3 := by push_cast; ring
        rw [← h2]; exact_mod_cast this
    _ = _ := by ring


end Time

theorem a0_dist_exists (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (t : ℝ), 2 ≤ t → D.GeometryComplexityLE t →
      ∀ (E : AMap D.filtration) (S T₀ : ℕ), 1 ≤ S → E.IsSlow D.basis (sides S T₀) (Real.exp t) →
      ∀ u u' : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ u' → u' ≤ 1 →
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      dist (a0 D E S u) (a0 D E S u') ≤ Real.exp ((t + C) ^ C) * |u - u'| := by
  obtain ⟨Dc, hDc, hbox⟩ := exists_bchBoxMetricConstant_exp_bound (s + 1) 1
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C (3 * s + 4 + Dc)) ^ Dc + X + Polynomial.C (4 * s + 8)
  obtain ⟨C, hC, hbud⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D t ht hgeo E S T₀ hS hslow u u' hu0 hu1 hu0' hu1'
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have ht0 : 0 ≤ t := by linarith
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  set p : ℝ := t + 3 * s + 4 with hp
  have hexp1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht0
  let H : ℕ := ⌈Real.exp t⌉₊
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp (hgeo.2.2.1 i j k)
  let Bn : NNReal := Real.toNNReal (((s : ℝ) + 2) ^ 3 * Real.exp t)
  have hBn : (Bn : ℝ) = ((s : ℝ) + 2) ^ 3 * Real.exp t := Real.coe_toNNReal _ (by positivity)
  have hB1 : 1 ≤ Bn := by
    rw [← NNReal.coe_le_coe, hBn, NNReal.coe_one]
    have : (1 : ℝ) ≤ ((s : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hB0 : (0 : ℝ) ≤ Real.exp t := (Real.exp_pos t).le
  have hδ0 : 0 ≤ ((s : ℝ) + 1) * ((s : ℝ) + 2) ^ 3 * Real.exp t * |u - u'| := by positivity
  have hdist := NilpotentLieBCHGroup.dist_le_bchBoxMetricConstant (D.basis.baseChange ℝ)
    (lieStructureConstants D.basis) (fun i j k => (realLieBasis_structure D.basis i j k).symm) hc
    Bn hB1 hδ0 (a0 D E S u) (a0 D E S u')
    (fun i => by
      rw [repr_a0, hBn]; exact abs_a0coord_le D E S T₀ hS _ hB0 hslow u hu0 hu1 i)
    (fun i => by
      rw [repr_a0, hBn]; exact abs_a0coord_le D E S T₀ hS _ hB0 hslow u' hu0' hu1' i)
    (fun i => by
      rw [repr_a0, repr_a0]
      exact abs_a0coord_sub_le D E S T₀ hS _ hB0 hslow u u' hu0 hu1 hu0' hu1' i)
  rw [Fintype.card_fin] at hdist
  have hconst : (bchBoxMetricConstant (s + 1) d H Bn : ℝ) ≤ Real.exp ((p + Dc) ^ Dc) := by
    apply hbox d H Bn p (by positivity) (hgeo.1.trans (by rw [hp]; linarith))
    · exact (ceil_exp_le_exp_add_one ht0).trans (Real.exp_le_exp.mpr (by rw [hp]; linarith))
    · rw [hBn, pow_one]
      have h1 : ((s : ℝ) + 2) ^ 3 ≤ Real.exp (3 * (s + 2)) := by
        have : (s : ℝ) + 2 ≤ Real.exp (s + 2) := by linarith [Real.add_one_le_exp ((s : ℝ) + 2)]
        calc ((s : ℝ) + 2) ^ 3 ≤ Real.exp (s + 2) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
          _ = Real.exp (3 * (s + 2)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      calc _ ≤ Real.exp (3 * (s + 2)) * Real.exp t := mul_le_mul_of_nonneg_right h1 hB0
        _ = Real.exp (t + 3 * s + 6) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.mpr (by rw [hp]; linarith)
  have hδ : ((s : ℝ) + 1) * ((s : ℝ) + 2) ^ 3 * Real.exp t * |u - u'| ≤
      Real.exp (4 * s + 8 + t) * |u - u'| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h1 : ((s : ℝ) + 1) * ((s : ℝ) + 2) ^ 3 ≤ Real.exp (4 * s + 8) := by
      have : (s : ℝ) + 2 ≤ Real.exp (s + 2) := by linarith [Real.add_one_le_exp ((s : ℝ) + 2)]
      calc ((s : ℝ) + 1) * ((s : ℝ) + 2) ^ 3 ≤ ((s : ℝ) + 2) ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ s + 2) 3]
        _ ≤ Real.exp (s + 2) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = Real.exp (4 * (s + 2)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ = Real.exp (4 * s + 8) := by ring_nf
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right h1 hB0
  calc _ ≤ (bchBoxMetricConstant (s + 1) d H Bn : ℝ) * (((s : ℝ) + 1) * ((s : ℝ) + 2) ^ 3 * Real.exp t * |u - u'|) := hdist
    _ ≤ Real.exp ((p + Dc) ^ Dc) * (Real.exp (4 * s + 8 + t) * |u - u'|) :=
        mul_le_mul hconst hδ hδ0 (Real.exp_pos _).le
    _ = Real.exp ((p + Dc) ^ Dc + (4 * s + 8 + t)) * |u - u'| := by rw [← mul_assoc, ← Real.exp_add]
    _ ≤ Real.exp ((t + C) ^ C) * |u - u'| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr
        have := hbud t ht0
        simp only [P, X, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C] at this
        rw [hp]
        push_cast at this
        have e : t + (3 * (s : ℝ) + 4 + Dc) = t + 3 * s + 4 + Dc := by ring
        rw [e] at this
        linarith

theorem a0_left_lip_exists (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (t : ℝ), 2 ≤ t → D.GeometryComplexityLE t →
      ∀ (E : AMap D.filtration) (S T₀ : ℕ), 1 ≤ S → E.IsSlow D.basis (sides S T₀) (Real.exp t) →
      ∃ A : ℝ≥0, (A : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
        letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ)
        ∀ u : ℝ, 0 ≤ u → u ≤ 1 → LipschitzWith A (fun x => a0 D E S u * x) := by
  obtain ⟨Dc, hDc, hleft⟩ := exists_uniform_left_lipschitz_exp_bound (s + 1) 1
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C (3 * s + 4 + Dc)) ^ Dc
  obtain ⟨C, hC, hbud⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D t ht hgeo E S T₀ hS hslow
  have ht0 : 0 ≤ t := by linarith
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  set p : ℝ := t + 3 * s + 4 with hp
  let H : ℕ := ⌈Real.exp t⌉₊
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp (hgeo.2.2.1 i j k)
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  obtain ⟨A, _, hA, hALip⟩ := hleft (D.basis.baseChange ℝ) (lieStructureConstants D.basis) H p
    D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm) (by rw [hp]; linarith)
    (by simpa only [Fintype.card_fin] using hgeo.1.trans (by rw [hp]; linarith))
    ((ceil_exp_le_exp_add_one ht0).trans (Real.exp_le_exp.mpr (by rw [hp]; linarith))) hc
  refine ⟨A, hA.trans (Real.exp_le_exp.mpr ?_), fun u hu0 hu1 => hALip _ fun i => ?_⟩
  · have := hbud t ht0
    simp only [P, X, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at this
    push_cast at this
    have e : t + (3 * (s : ℝ) + 4 + Dc) = t + 3 * s + 4 + Dc := by ring
    rw [e] at this
    rw [hp]; linarith
  · rw [repr_a0]
    refine (abs_a0coord_le D E S T₀ hS _ (Real.exp_pos t).le hslow u hu0 hu1 i).trans ?_
    have h1 : ((s : ℝ) + 2) ^ 3 ≤ Real.exp (3 * (s + 2)) := by
      have : (s : ℝ) + 2 ≤ Real.exp (s + 2) := by linarith [Real.add_one_le_exp ((s : ℝ) + 2)]
      calc ((s : ℝ) + 2) ^ 3 ≤ Real.exp (s + 2) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ = Real.exp (3 * (s + 2)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc ((s : ℝ) + 2) ^ 3 * Real.exp t ≤ Real.exp (3 * (s + 2)) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = Real.exp (t + 3 * s + 6) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((p + 2) ^ 1) := Real.exp_le_exp.mpr (by rw [hp]; linarith)

end W67A
end MultilinearJumps.Nilseq

end
