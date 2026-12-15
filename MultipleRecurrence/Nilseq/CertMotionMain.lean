module

public import MultipleRecurrence.Nilseq.CertMotionStep
public import MultipleRecurrence.Nilseq.CertMotionRebase
public import OAI.Combinatorics.Progressions.Estimates.NativeOptionFixedSourceQuotientMarkStrong

/-! # Property N4 layer: `cert_motion`

The induction on `s` (`spec_succ`, for nilmanifolds with an adapted declared basis) and the final
rebase of an arbitrary declared basis to an adapted one (`exists_adapted_model_data`,
`rebase_concl`).
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

universe u

namespace MultilinearJumps.Nilseq

namespace W70A

theorem spec_all (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Spec.{u} s C := by
  induction s with
  | zero => exact spec_zero
  | succ s ih =>
    obtain ⟨C, hC, h⟩ := ih
    exact spec_succ s C hC h

/-- change of the metric on the base of an observable -/
theorem lip_change {X : Type*} (m₁ m₂ : MetricSpace X) {Kc K : ℝ} (hKc : 1 ≤ Kc) (hK : 0 ≤ K)
    (hdist : ∀ x y, @dist X m₁.toDist x y ≤ Kc * @dist X m₂.toDist x y) (f : ℝ × X → ℂ) (S : Set ℝ)
    (h : letI := m₁; LipschitzOnWith (Real.toNNReal K) f (S ×ˢ Set.univ)) :
    letI := m₂; LipschitzOnWith (Real.toNNReal (K * Kc)) f (S ×ˢ Set.univ) := by
  let := m₂
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have h1 : dist (f x) (f y) ≤ (Real.toNNReal K : ℝ) * @dist (ℝ × X) (letI := m₁; inferInstance) x y := by
    let := m₁
    exact h.dist_le_mul x hx y hy
  have e1 : @dist (ℝ × X) (letI := m₁; inferInstance) x y =
      max (dist x.1 y.1) (@dist X m₁.toDist x.2 y.2) := by
    let := m₁
    exact Prod.dist_eq
  have e2 : dist x y = max (dist x.1 y.1) (@dist X m₂.toDist x.2 y.2) := Prod.dist_eq
  have h2 : @dist (ℝ × X) (letI := m₁; inferInstance) x y ≤ Kc * dist x y := by
    rw [e1, e2]
    refine max_le ?_ ?_
    · calc dist x.1 y.1 ≤ Kc * dist x.1 y.1 := le_mul_of_one_le_left dist_nonneg hKc
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    · exact (hdist x.2 y.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
  calc dist (f x) (f y) ≤ (Real.toNNReal K : ℝ) * @dist (ℝ × X) (letI := m₁; inferInstance) x y := h1
    _ ≤ (Real.toNNReal K : ℝ) * (Kc * dist x y) :=
        mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)
    _ = ((Real.toNNReal (K * Kc) : NNReal) : ℝ) * dist x y := by
        rw [Real.coe_toNNReal _ hK, Real.coe_toNNReal _ (mul_nonneg hK (by linarith))]; ring

section Obs
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem one_le_coordLip (m n : ℕ) (B : NNReal) : (1 : ℝ) ≤ (coordinateLipschitzBound m n B : ℝ) := by
  unfold coordinateLipschitzBound
  push_cast
  have h1 : (1 : ℝ) ≤ (m : ℝ) + n + 1 := by
    have : (0 : ℝ) ≤ (m : ℝ) + n := by positivity
    linarith
  have h2 : (1 : ℝ) ≤ (B : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (B : ℝ) := B.coe_nonneg
    linarith
  exact one_le_mul_of_one_le_of_one_le h1 h2

/-- the regularity of an observable passes to an adapted rebase of the nilmanifold. -/
theorem obsRegular_rebase (M : D.AdaptedModelData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (D.basis.repr (M.basis i) j) H) {K : ℝ} (hK : 0 ≤ K)
    {Fo : ℝ → D.Space → ℂ} (h : ObsRegular D K Fo) :
    ObsRegular M.model (K * (coordinateLipschitzBound d (Module.finrank ℚ L) H : ℝ)) Fo := by
  refine ⟨h.1, ?_⟩
  exact lip_change D.metricSpace M.model.metricSpace (one_le_coordLip _ _ _) hK
    (fun x y => M.original_dist_le H hH x y) (Function.uncurry Fo) (Set.Icc (0 : ℝ) 1) h.2

end Obs

end W70A

open W70A in
/-- `NS/cert:motion` (the time coefficient from a difference of means): induction on the degree `s`;
the step is `spec_succ`; the declared basis is rebased to an adapted one at the end. -/
theorem cert_motion (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (t : ℝ) (q : AMap D.filtration) (S T₀ : ℕ)
      (a₀ : ℤ) (ℓ₀ r : ℕ) (F : (Var → ZMod r) → ℝ → D.Space → ℂ) (N : Fin 2 → Fin 2 → ℕ),
      MotionHyp D t q S T₀ a₀ ℓ₀ r F N →
      Real.exp ((t + C) ^ C) ≤ S → Real.exp ((t + C) ^ C) ≤ T₀ →
      MotionConcl D (Real.exp ((t + C) ^ C)) q S T₀ := by
  obtain ⟨CS, hCS, hspec⟩ := spec_all s
  obtain ⟨Crb, hCrb, hrb⟩ := rebase_concl s
  let t0 : ℝ → ℝ := fun t => TauAux.bd 11 t + TauAux.bd 4 t + t
  let t1 : ℝ → ℝ := fun t => TauAux.bd CS (t0 t)
  let t2 : ℝ → ℝ := fun t => TauAux.bd Crb (t1 t)
  have G0 : W66D.Good t0 :=
    ((W66D.good_id.bd 11 (by omega)).add (W66D.good_id.bd 4 (by omega))).add W66D.good_id
  have G1 : W66D.Good t1 := G0.bd CS (by omega)
  have G2 : W66D.Good t2 := G1.bd Crb (by omega)
  obtain ⟨Cf, hCf, hbound⟩ := G2.bound
  refine ⟨Cf, hCf, ?_⟩
  intro L _ _ d _ _ _ _ D t q S T₀ a₀ ℓ₀ r F N hyp hS hT
  have ht : 2 ≤ t := hyp.two_le
  have ht0 : 0 ≤ t := by linarith
  have hfin : t2 t ≤ TauAux.bd Cf t := hbound Cf le_rfl t ht
  obtain ⟨M, hM1, hM2⟩ := D.exists_adapted_model_data ht0 hyp.geometry
  -- the budgets
  have h11 : (t + 3) ^ 11 ≤ TauAux.bd 11 t := by
    unfold TauAux.bd; exact pow_le_pow_left₀ (by linarith) (by norm_num) _
  have h42 : (t + 4) ^ 2 ≤ TauAux.bd 4 t := by
    unfold TauAux.bd
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4t : t + 4 ≤ TauAux.bd 4 t := by
    have := TauAux.le_bd ht0 (show 1 ≤ 4 by norm_num); simpa using this
  have h0t : t ≤ t0 t := by
    change t ≤ TauAux.bd 11 t + TauAux.bd 4 t + t
    have : 0 ≤ TauAux.bd 11 t := by unfold TauAux.bd; positivity
    have : 0 ≤ TauAux.bd 4 t := by unfold TauAux.bd; positivity
    linarith
  have h01 : t0 t ≤ t1 t := TauAux.le_bd' (by linarith) (by omega)
  have h12 : t1 t ≤ t2 t := TauAux.le_bd' (by linarith) (by omega)
  have hA0 : (t + 3) ^ 11 ≤ t0 t := by
    change _ ≤ TauAux.bd 11 t + TauAux.bd 4 t + t
    have : 0 ≤ TauAux.bd 4 t := by unfold TauAux.bd; positivity
    linarith
  have hLip : t + (t + 4) ^ 2 ≤ t0 t := by
    change _ ≤ TauAux.bd 11 t + TauAux.bd 4 t + t
    have : 0 ≤ TauAux.bd 11 t := by unfold TauAux.bd; positivity
    linarith
  have ht1 : t + 1 ≤ t0 t := by
    change _ ≤ TauAux.bd 11 t + TauAux.bd 4 t + t
    have : 0 ≤ TauAux.bd 11 t := by unfold TauAux.bd; positivity
    linarith
  have hS2 : ∀ x, x ≤ t2 t → Real.exp x ≤ S := fun x hx =>
    (Real.exp_le_exp.mpr (hx.trans hfin)).trans hS
  have hT2 : ∀ x, x ≤ t2 t → Real.exp x ≤ T₀ := fun x hx =>
    (Real.exp_le_exp.mpr (hx.trans hfin)).trans hT
  -- the Lipschitz constant
  have hdim : Module.finrank ℚ L = d := by
    rw [Module.finrank_eq_card_basis D.basis, Fintype.card_fin]
  have hHle : ((⌈Real.exp (t + 1)⌉₊ : ℕ) : ℝ) ≤ Real.exp (t + 2) := by
    have := ceil_exp_le_exp_add_one (show 0 ≤ t + 1 by linarith)
    rwa [show t + 1 + 1 = t + 2 by ring] at this
  have hKc : (coordinateLipschitzBound d (Module.finrank ℚ L) ⌈Real.exp (t + 1)⌉₊ : ℝ) ≤
      Real.exp ((t + 2 + 2) ^ 2) := by
    refine coordinateLipschitzBound_le_exp d _ _ (by linarith) ?_ ?_ ?_
    · have := hyp.geometry.1; linarith
    · rw [hdim]; have := hyp.geometry.1; linarith
    · exact_mod_cast hHle
  have hobs' : ∀ ω, ObsRegular M.model (Real.exp (t0 t)) (F ω) := by
    intro ω
    have h := obsRegular_rebase M ⌈Real.exp (t + 1)⌉₊ (fun i j => rationalHeightLE_ceil_exp (hM2 i j))
      (Real.exp_pos t).le (hyp.obs ω)
    refine W67A.obsRegular_mono _ ?_ h
    calc Real.exp t * (coordinateLipschitzBound d (Module.finrank ℚ L) ⌈Real.exp (t + 1)⌉₊ : ℝ)
        ≤ Real.exp t * Real.exp ((t + 2 + 2) ^ 2) := mul_le_mul_of_nonneg_left hKc (Real.exp_pos _).le
      _ = Real.exp (t + (t + 4) ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ _ := Real.exp_le_exp.mpr hLip
  have hexp0 : Real.exp (-t0 t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have hyp' : MotionHyp M.model (t0 t) q S T₀ a₀ ℓ₀ r F N :=
    { two_le := by linarith
      geometry := hM1.mono M.model hA0
      normalized := hyp.normalized
      S_pos := hyp.S_pos
      T_pos := hyp.T_pos
      interval := hyp.interval
      interval_long := (mul_le_mul_of_nonneg_right hexp0 (Nat.cast_nonneg _)).trans hyp.interval_long
      r_pos := hyp.r_pos
      r_le := hyp.r_le.trans (Real.exp_le_exp.mpr h0t)
      obs := hobs'
      N_range := hyp.N_range
      difference := (Real.exp_le_exp.mpr (by linarith)).trans hyp.difference }
  obtain ⟨m, U, Sp, hm0, hmB, hU, E', hτ, hvis⟩ :=
    hspec M.model M.weight M.model_layers (t0 t) q S T₀ a₀ ℓ₀ r F N hyp'
      (hS2 _ h12) (hT2 _ h12)
  rw [Real.log_exp] at hU
  have ht01 : 2 ≤ t1 t := by linarith
  have hgD : D.GeometryComplexityLE (t1 t) := hyp.geometry.mono D (by linarith)
  have hgM : M.model.GeometryComplexityLE (t1 t) := hM1.mono M.model (by linarith)
  have hbcD : BasisControlled D.basis (t1 t) :=
    ⟨by rw [Fintype.card_fin]; exact hgD.1, fun i j k => hgD.2.2.1 i j k⟩
  have hbcM : BasisControlled M.model.basis (t1 t) :=
    ⟨by rw [Fintype.card_fin]; exact hgM.1, fun i j k => hgM.2.2.1 i j k⟩
  obtain ⟨m₂, Sp₂, E'', hm₂0, hm₂B, hU₂, hτ₂, hvis₂⟩ :=
    hrb D.filtration D.basis M.model.basis (t1 t) ht01 hbcD hbcM
      (fun i k => (hM2 k i).trans (by linarith)) (sides S T₀) (sides_pos hyp.S_pos hyp.T_pos)
      q m U Sp hm0 hmB hU E' hτ hvis
  have hconcl : MotionConcl D (Real.exp (t2 t)) q S T₀ :=
    ⟨m₂, U, Sp₂, hm₂0, hm₂B, by rw [Real.log_exp]; exact hU₂, E'', hτ₂, hvis₂⟩
  exact motionConcl_mono D hyp.S_pos hyp.T_pos (Real.exp_pos _) (Real.exp_le_exp.mpr hfin) hconcl

end MultilinearJumps.Nilseq

end
