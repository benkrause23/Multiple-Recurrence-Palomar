module

public import MultipleRecurrence.Nilseq.LiftHeight
public import MultipleRecurrence.Nilseq.TauQuant
public import MultipleRecurrence.Nilseq.ClosureSlow
public import MultipleRecurrence.Nilseq.ClosureVisible
public import MultipleRecurrence.Nilseq.ClosureRational
public import MultipleRecurrence.Nilseq.TauExists
public import MultipleRecurrence.Nilseq.TauHom

/-! # Property N4 layer: the motion lift

`motion_lift` ([NS] `cert:motion#induction-step`, source lines 294-302): lifting a splitting of
`ΠΦ` with a visible time coefficient to a splitting of `q` into `U = Π⁻¹ Ū ⊆ V`.  The outside
factors are lifted by the controlled lift of `PiControlled`; the middle factor is
`E'⁻¹ Φ R'⁻¹`; the visible size is compared through
`V(E) ≤ B V(C)` (`tau_visible_le` for `V`), `V(E⁻¹ C) ≤ B (V E + V C)` (`visible_mul_le`),
`V(Π X) ≤ B V(X)` (`PiControlled`) and `V(τ_Ū Y) ≤ B V(Y)` (`tau_visible_le` for `Ū`).
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W66D

theorem good_natMul (c : ℕ) : Good (fun t => (c : ℝ) * t) := (good_const c).mul good_id

theorem exp_add_one_le {x : ℝ} (hx : 0 ≤ x) : Real.exp x + 1 ≤ Real.exp (x + 1) := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  rw [Real.exp_add]
  nlinarith

theorem good_g1 (c1 : ℕ) (h : 1 ≤ c1) : Good (fun t => TauAux.bd c1 (((2 : ℕ) : ℝ) * t)) :=
  (good_natMul 2).bd c1 h

end W66D

open W66D in
/-- `NS/cert:motion#induction-step` (lines 294-302): lifting a splitting of `ΠΦ` with a visible time
coefficient to a splitting of `q` into `U = Π⁻¹ Ū ⊆ V` with a visible time coefficient.  Revised (B6):
`Π` is controlled in the strong sense of `PiControlled`; heights of `V` and `Ū` are hypotheses and the
height of `Π⁻¹ Ū` is part of the conclusion.  Library/ingredients: `visible_mul_le`, `visible_inv`,
`tau_visible_le`, `slow_product_closure`, `rational_product_closure`, `PiMap_mul`, `inExp_pullbackPi`. -/
theorem motion_lift (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι ιb : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype ιb]
      (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
      (b : Module.Basis ι ℚ L) (bbar : Module.Basis ιb ℚ (Hq F W)) (t : ℝ), 2 ≤ t →
      BasisControlled b t → BasisControlled bbar t → PiControlled F W b bbar t →
      (Vsub F W).HeightLE b t →
      ∀ (A : Var → ℝ), (∀ i, Real.exp ((t + C) ^ C) ≤ A i) →
      ∀ (q : AMap F) (m : ℕ) (Sp : Splitting b A (Real.exp t) m (Vsub F W) q),
        (m : ℝ) ≤ Real.exp t → Sp.E.IsTau b (Vsub F W) Sp.E →
        ∀ (Ubar : MGSub (FHq F W)), Ubar.HeightLE bbar t →
          ∀ (mbar : ℕ) (Sb : Splitting bbar A (Real.exp t) mbar Ubar (PiMap F W Sp.Φ))
          (Ebar' : AMap (FHq F W)), (mbar : ℝ) ≤ Real.exp t → Sb.E.IsTau bbar Ubar Ebar' →
          (Real.exp t)⁻¹ ≤ Ebar'.visible bbar A →
        ∃ (m' : ℕ) (Sp' : Splitting b A (Real.exp ((t + C) ^ C)) m' (MGSub.pullbackPi F W Ubar) q)
          (E'' : AMap F), 0 < m' ∧ (m' : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
          (MGSub.pullbackPi F W Ubar).HeightLE b ((t + C) ^ C) ∧
          Sp'.E.IsTau b (MGSub.pullbackPi F W Ubar) E'' ∧
          (Real.exp ((t + C) ^ C))⁻¹ ≤ E''.visible b A := by
  obtain ⟨c1, hc1, hslowC⟩ := slow_product_closure (s + 1) 2
  obtain ⟨c2, hc2, hratC⟩ := rational_product_closure (s + 1) 2
  obtain ⟨c3, hc3, htauslow⟩ := tau_slow (s + 1)
  obtain ⟨c4, hc4, hvismul⟩ := visible_mul_le (s + 1)
  obtain ⟨c5, hc5, htauvis⟩ := tau_visible_le (s + 1)
  obtain ⟨c6, hc6, htauvisb⟩ := tau_visible_le s
  -- budget functions
  let g1 : ℝ → ℝ := fun t => TauAux.bd c1 (((2 : ℕ) : ℝ) * t)
  let g2 : ℝ → ℝ := fun t => TauAux.bd c2 (((3 : ℕ) : ℝ) * t)
  let gp2 : ℝ → ℝ := fun t => TauAux.bd c3 (g1 t)
  let gp3 : ℝ → ℝ := fun t => t + gp2 t
  let gX : ℝ → ℝ := fun t => TauAux.bd c1 (gp3 t)
  let gp4 : ℝ → ℝ := fun t => ((2 : ℕ) : ℝ) * t + gX t
  let gQ : ℝ → ℝ := fun t => t + (TauAux.bd c6 (gp4 t) + ((3 : ℕ) : ℝ) * t +
    TauAux.bd c4 (gp3 t) + (TauAux.bd c5 (gp2 t) + ((1 : ℕ) : ℝ)))
  let gh : ℝ → ℝ := fun t => t ^ 2 + 3 * t
  have G1 : Good g1 := (good_natMul 2).bd c1 (by omega)
  have G2 : Good g2 := (good_natMul 3).bd c2 (by omega)
  have Gp2 : Good gp2 := G1.bd c3 (by omega)
  have Gp3 : Good gp3 := good_id.add Gp2
  have GX : Good gX := Gp3.bd c1 (by omega)
  have Gp4 : Good gp4 := (good_natMul 2).add GX
  have GQ : Good gQ :=
    good_id.add ((((Gp4.bd c6 (by omega)).add (good_natMul 3)).add (Gp3.bd c4 (by omega))).add
      ((Gp2.bd c5 (by omega)).add (good_const 1)))
  have Gh : Good gh := by
    refine Good.mono (((good_id.mul good_id)).add ((good_natMul 3))) (fun t ht => by positivity) ?_
    intro t ht
    simp only [Nat.cast_ofNat]
    nlinarith
  obtain ⟨Ca, hCa, hba⟩ := G1.bound
  obtain ⟨Cb, hCb, hbb⟩ := G2.bound
  obtain ⟨Cc, hCc, hbc⟩ := GQ.bound
  obtain ⟨Cd, hCd, hbd⟩ := Gh.bound
  obtain ⟨C, hCdef⟩ : ∃ C : ℕ, C = max (max Ca Cb) (max Cc Cd) := ⟨_, rfl⟩
  have hCge : 2 ≤ C := by omega
  refine ⟨C, hCge, ?_⟩
  intro L ι ιb _ _ _ _ F W b bbar t ht hb hbbc hPC hV A hA q m Sp hm hτ Ubar hUb mbar Sb Ebar' hmb hτb hvis
  have ht0 : 0 ≤ t := by linarith
  have hApos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le (Real.exp_pos _) (hA i)
  have hP1 : g1 t ≤ TauAux.bd C t := hba C (by omega) t ht
  have hP2 : g2 t ≤ TauAux.bd C t := hbb C (by omega) t ht
  have hP3 : gQ t ≤ TauAux.bd C t := hbc C (by omega) t ht
  have hP4 : gh t ≤ TauAux.bd C t := hbd C (by omega) t ht
  have hg1_0 : 0 ≤ g1 t := (G1.choose_spec.2 t ht).1
  have hgp2_0 : 0 ≤ gp2 t := (Gp2.choose_spec.2 t ht).1
  have hgX_0 : 0 ≤ gX t := (GX.choose_spec.2 t ht).1
  have hgQ_0 : 0 ≤ gQ t := (GQ.choose_spec.2 t ht).1
  have hbd0 : ∀ (c : ℕ) (x : ℝ), 0 ≤ x → 0 ≤ TauAux.bd c x := fun c x hx => by
    unfold TauAux.bd; positivity
  -- the data
  have hbA : ∀ x : ℝ, t ≤ x → BasisControlled b x := fun x hx => TauAux.basisControlled_mono hb hx
  have hbAb : ∀ x : ℝ, t ≤ x → BasisControlled bbar x := fun x hx =>
    TauAux.basisControlled_mono hbbc hx
  -- the lift of the outside factors
  obtain ⟨lift, hl1, hl2, K, hK0, hKle, hl3⟩ := hPC.2
  obtain ⟨hE'V, hE'N, hE'P⟩ := hl1 Sb.E Sb.E_norm
  obtain ⟨hR'V, hR'N, hR'P⟩ := hl1 Sb.R Sb.R_norm
  have hE's := hl2 A (Real.exp t) Sb.E Sb.E_norm Sb.slow
  have hR'r := hl3 mbar Sb.R Sb.R_norm Sb.rat
  obtain ⟨E', hE'def⟩ : ∃ E' : AMap F, E' = lift Sb.E := ⟨_, rfl⟩
  obtain ⟨R', hR'def⟩ : ∃ R' : AMap F, R' = lift Sb.R := ⟨_, rfl⟩
  rw [← hE'def] at hE'V hE'N hE'P hE's
  rw [← hR'def] at hR'V hR'N hR'P hR'r
  -- the middle factor
  obtain ⟨Φ', hΦ'def⟩ : ∃ Φ' : AMap F, Φ' = E'⁻¹ * Sp.Φ * R'⁻¹ := ⟨_, rfl⟩
  have hΦ'V : Φ'.InExp (Vsub F W) := by
    rw [hΦ'def]
    exact TauAux.inExp_mul _ (TauAux.inExp_mul _ (inExp_inv hE'V) Sp.mid) (inExp_inv hR'V)
  have hPΦ' : PiMap F W Φ' = Sb.Φ := by
    have h1 : PiMap F W Φ' = (PiMap F W E')⁻¹ * PiMap F W Sp.Φ * (PiMap F W R')⁻¹ := by
      rw [hΦ'def, PiMap_mul F W _ _ (TauAux.inExp_mul _ (inExp_inv hE'V) Sp.mid) (inExp_inv hR'V),
        PiMap_mul F W _ _ (inExp_inv hE'V) Sp.mid, PiMap_inv F W _ hE'V, PiMap_inv F W _ hR'V]
    rw [h1, hE'P, hR'P]
    calc Sb.E⁻¹ * PiMap F W Sp.Φ * Sb.R⁻¹ = Sb.E⁻¹ * (Sb.E * Sb.Φ * Sb.R) * Sb.R⁻¹ := by
          rw [Sb.mul_eq]
      _ = Sb.Φ := by group
  have hΦ'U : Φ'.InExp (MGSub.pullbackPi F W Ubar) :=
    (inExp_pullbackPi F W Ubar Φ').mpr ⟨hΦ'V, by rw [hPΦ']; exact Sb.mid⟩
  -- the new outside factors
  have hEnewN : (Sp.E * E').Normalized := normalized_mul Sp.E_norm hE'N
  have hRnewN : (R' * Sp.R).Normalized := normalized_mul hR'N Sp.R_norm
  have hmul : (Sp.E * E') * Φ' * (R' * Sp.R) = q := by
    calc Sp.E * E' * Φ' * (R' * Sp.R) = Sp.E * Sp.Φ * Sp.R := by rw [hΦ'def]; group
      _ = q := Sp.mul_eq
  have h2t : Real.exp t * Real.exp t = Real.exp (((2 : ℕ) : ℝ) * t) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hEnewS : (Sp.E * E').IsSlow b A (Real.exp (g1 t)) := by
    have h := hslowC F b (((2 : ℕ) : ℝ) * t) (by positivity) (hbA _ (by push_cast; linarith)) A hApos
      [Sp.E, E'] (by simp) (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact TauAux.isSlow_mono_bound hApos Sp.slow (Real.exp_le_exp.mpr (by push_cast; linarith))
        · rw [← h2t]; exact hE's)
    have e : [Sp.E, E'].prod = Sp.E * E' := by simp
    rw [e] at h
    exact h
  -- rational part
  have hm0 : 0 < m := Sp.rat.1
  have hmb0 : 0 < mbar := Sb.rat.1
  have hKm0 : 0 < K * mbar := Nat.mul_pos hK0 hmb0
  have hl0 : 0 < K * mbar * m := Nat.mul_pos hKm0 hm0
  have hllE : ((K * mbar * m : ℕ) : ℝ) ≤ Real.exp (((3 : ℕ) : ℝ) * t) := by
    push_cast
    calc (K : ℝ) * mbar * m ≤ Real.exp t * Real.exp t * Real.exp t := by
          gcongr
      _ = Real.exp (3 * t) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hR'l : R'.IsRational b (K * mbar * m) := hR'r.mul_right m hm0
  have hRl : Sp.R.IsRational b (K * mbar * m) := by
    have := Sp.rat.mul_right (K * mbar) hKm0
    rwa [Nat.mul_comm] at this
  obtain ⟨m', hm'0, hm'le, -, hm'rat⟩ := hratC F b (((3 : ℕ) : ℝ) * t) (by positivity)
    (hbA _ (by push_cast; linarith)) (K * mbar * m) hl0 hllE
  have hRnewR : (R' * Sp.R).IsRational b m' := by
    have h := hm'rat [R', Sp.R] (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hR'l
      · exact hRl)
    simpa using h
  -- the new splitting
  let Sp' : Splitting b A (Real.exp ((t + C) ^ C)) m' (MGSub.pullbackPi F W Ubar) q :=
    { E := Sp.E * E'
      Φ := Φ'
      R := R' * Sp.R
      mul_eq := hmul
      E_norm := hEnewN
      R_norm := hRnewN
      slow := TauAux.isSlow_mono_bound hApos hEnewS (Real.exp_le_exp.mpr hP1)
      mid := hΦ'U
      rat := hRnewR }
  -- `τ_U` of the new outside factor
  obtain ⟨E'', hτ'', -⟩ := exists_unique_tau b (MGSub.pullbackPi F W Ubar) (Sp.E * E') hEnewN
  have hE''N : E''.Normalized :=
    (TauAux.normalized_iff_vanish _).mpr (TauAux.vanish_of_isTau_left b _ hEnewN hτ'')
  have hE''S : E''.IsSlow b A (Real.exp (gp2 t)) :=
    htauslow F b (g1 t) hg1_0 (hbA _ (by
      have := TauAux.le_bd' (show 0 ≤ ((2 : ℕ) : ℝ) * t by positivity) (show 1 ≤ c1 by omega)
      change t ≤ TauAux.bd c1 (((2 : ℕ) : ℝ) * t)
      push_cast at this ⊢; linarith)) _ A hApos _ E'' hEnewN hEnewS hτ''
  have hτ''c := hτ''
  obtain ⟨-, D, hD, hED⟩ := hτ''
  have hDV : D.InExp (Vsub F W) := ((inExp_pullbackPi F W Ubar D).mp hD).1
  have hPD : (PiMap F W D).InExp Ubar := ((inExp_pullbackPi F W Ubar D).mp hD).2
  -- `X = E⁻¹ E'' = E' D⁻¹`
  have hXeq : Sp.E⁻¹ * E'' = E' * D⁻¹ := by
    have : E'' = Sp.E * E' * D⁻¹ := by rw [hED]; group
    rw [this]; group
  have hXV : (Sp.E⁻¹ * E'').InExp (Vsub F W) := by
    rw [hXeq]; exact TauAux.inExp_mul _ hE'V (inExp_inv hDV)
  have hXN : (Sp.E⁻¹ * E'').Normalized := normalized_mul (normalized_inv Sp.E_norm) hE''N
  -- `E'' ≡ E (mod exp V)`: `τ_V E'' = E`
  have hCV : E''.IsTau b (Vsub F W) Sp.E := by
    refine ⟨hτ.1, E' * D⁻¹, TauAux.inExp_mul _ hE'V (inExp_inv hDV), ?_⟩
    have : E'' = Sp.E * E' * D⁻¹ := by rw [hED]; group
    rw [this]; group
  have hp2t : t ≤ gp2 t := by
    have h1 : t ≤ g1 t := by
      have := TauAux.le_bd' (show 0 ≤ ((2 : ℕ) : ℝ) * t by positivity) (show 1 ≤ c1 by omega)
      change t ≤ TauAux.bd c1 (((2 : ℕ) : ℝ) * t)
      push_cast at this ⊢; linarith
    exact h1.trans (TauAux.le_bd' hg1_0 (show 1 ≤ c3 by omega))
  have hp3t : t ≤ gp3 t := by change t ≤ t + gp2 t; linarith
  have hp2p3 : gp2 t ≤ gp3 t := by change gp2 t ≤ t + gp2 t; linarith
  have hgp3_0 : 0 ≤ gp3 t := by linarith
  -- (a) `𝒱(E) ≤ B 𝒱(E'')`
  have hEvis : Sp.E.visible b A ≤ Real.exp (TauAux.bd c5 (gp2 t)) * E''.visible b A :=
    htauvis F b (gp2 t) hgp2_0 (hbA _ hp2t) (Vsub F W) A hApos E'' Sp.E hE''N hE''S hCV
  -- (b) `𝒱(E⁻¹ E'') ≤ B (𝒱 E + 𝒱 E'')`
  have hEinvS : (Sp.E⁻¹).IsSlow b A (Real.exp (gp3 t)) :=
    TauAux.isSlow_mono_bound hApos ((AMap.isSlow_inv b A _ Sp.E).mpr Sp.slow) (Real.exp_le_exp.mpr hp3t)
  have hE''S3 : E''.IsSlow b A (Real.exp (gp3 t)) := TauAux.isSlow_mono_bound hApos hE''S (Real.exp_le_exp.mpr hp2p3)
  have hXvis : (Sp.E⁻¹ * E'').visible b A ≤
      Real.exp (TauAux.bd c4 (gp3 t)) * (Sp.E.visible b A + E''.visible b A) := by
    have := hvismul F b (gp3 t) hgp3_0 (hbA _ hp3t) A hApos Sp.E⁻¹ E'' (normalized_inv Sp.E_norm)
      hE''N hEinvS hE''S3
    rwa [AMap.visible_inv] at this
  have hXS : (Sp.E⁻¹ * E'').IsSlow b A (Real.exp (gX t)) := by
    have h := hslowC F b (gp3 t) hgp3_0 (hbA _ hp3t) A hApos [Sp.E⁻¹, E''] (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hEinvS
      · exact hE''S3)
    have e : [Sp.E⁻¹, E''].prod = Sp.E⁻¹ * E'' := by simp
    rw [e] at h
    exact h
  -- (c) `Y = Π X`
  have hYN : (PiMap F W (Sp.E⁻¹ * E'')).Normalized := PiMap_normalized F W _ hXV hXN
  have hcardι : (Fintype.card ι : ℝ) ≤ Real.exp t := hb.1.trans (by linarith [Real.add_one_le_exp t])
  have hcardιb : (Fintype.card ιb : ℝ) ≤ Real.exp t :=
    hbbc.1.trans (by linarith [Real.add_one_le_exp t])
  have hexp0 := Real.exp_pos t
  have hgp4_0 : 0 ≤ gp4 t := by
    change 0 ≤ ((2 : ℕ) : ℝ) * t + gX t
    positivity
  have hp4t : t ≤ gp4 t := by
    change t ≤ ((2 : ℕ) : ℝ) * t + gX t
    push_cast; linarith
  have hYS : (PiMap F W (Sp.E⁻¹ * E'')).IsSlow bbar A (Real.exp (gp4 t)) := by
    refine TauAux.isSlow_mono_bound hApos (slow_pi hPC hXV hApos hXS) ?_
    calc Real.exp t * ((Fintype.card ι : ℝ) * Real.exp (gX t))
        ≤ Real.exp t * (Real.exp t * Real.exp (gX t)) := by gcongr
      _ = Real.exp (gp4 t) := by
        change _ = Real.exp (((2 : ℕ) : ℝ) * t + gX t)
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hYeq : PiMap F W (Sp.E⁻¹ * E'') = Sb.E * (PiMap F W D)⁻¹ := by
    rw [hXeq, PiMap_mul F W _ _ hE'V (inExp_inv hDV), PiMap_inv F W _ hDV, hE'P]
  have hYτ : (PiMap F W (Sp.E⁻¹ * E'')).IsTau bbar Ubar Ebar' := by
    refine hτb.congr_coset ?_
    rw [hYeq]
    have : Sb.E⁻¹ * (Sb.E * (PiMap F W D)⁻¹) = (PiMap F W D)⁻¹ := by group
    rw [this]; exact inExp_inv hPD
  have hEb := htauvisb (FHq F W) bbar (gp4 t) hgp4_0 (hbAb _ hp4t) Ubar A hApos _ Ebar' hYN hYS hYτ
  have hYv := visible_pi hPC hXV hApos
  have hfac : (Fintype.card ιb : ℝ) * (Real.exp t * Fintype.card ι) ≤
      Real.exp (((3 : ℕ) : ℝ) * t) := by
    calc (Fintype.card ιb : ℝ) * (Real.exp t * Fintype.card ι)
        ≤ Real.exp t * (Real.exp t * Real.exp t) := by gcongr
      _ = Real.exp (((3 : ℕ) : ℝ) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hVV : 0 ≤ E''.visible b A := ClosureAux.visible_nonneg b A E''
  have hXv0 : 0 ≤ (Sp.E⁻¹ * E'').visible b A := ClosureAux.visible_nonneg b A _
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = TauAux.bd c6 (gp4 t) + ((3 : ℕ) : ℝ) * t + TauAux.bd c4 (gp3 t) +
      (TauAux.bd c5 (gp2 t) + ((1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hgQ : gQ t = t + Q := by rw [hQdef]
  have hmain : (Real.exp t)⁻¹ ≤ Real.exp Q * E''.visible b A := by
    refine hvis.trans ?_
    have hn5 : 0 ≤ TauAux.bd c5 (gp2 t) := hbd0 _ _ hgp2_0
    have e1 : Sp.E.visible b A + E''.visible b A ≤
        Real.exp (TauAux.bd c5 (gp2 t) + ((1 : ℕ) : ℝ)) * E''.visible b A := by
      calc Sp.E.visible b A + E''.visible b A
          ≤ Real.exp (TauAux.bd c5 (gp2 t)) * E''.visible b A + E''.visible b A := by linarith
        _ = (Real.exp (TauAux.bd c5 (gp2 t)) + 1) * E''.visible b A := by ring
        _ ≤ Real.exp (TauAux.bd c5 (gp2 t) + ((1 : ℕ) : ℝ)) * E''.visible b A :=
            mul_le_mul_of_nonneg_right (by simpa using exp_add_one_le hn5) hVV
    calc Ebar'.visible bbar A
        ≤ Real.exp (TauAux.bd c6 (gp4 t)) * (PiMap F W (Sp.E⁻¹ * E'')).visible bbar A := by
          simpa [TauAux.bd] using hEb
      _ ≤ Real.exp (TauAux.bd c6 (gp4 t)) * (Real.exp (((3 : ℕ) : ℝ) * t) *
            (Sp.E⁻¹ * E'').visible b A) := by
          gcongr
          exact hYv.trans (mul_le_mul_of_nonneg_right hfac hXv0)
      _ ≤ Real.exp (TauAux.bd c6 (gp4 t)) * (Real.exp (((3 : ℕ) : ℝ) * t) *
            (Real.exp (TauAux.bd c4 (gp3 t)) * (Sp.E.visible b A + E''.visible b A))) := by
          gcongr
      _ ≤ Real.exp (TauAux.bd c6 (gp4 t)) * (Real.exp (((3 : ℕ) : ℝ) * t) *
            (Real.exp (TauAux.bd c4 (gp3 t)) *
              (Real.exp (TauAux.bd c5 (gp2 t) + ((1 : ℕ) : ℝ)) * E''.visible b A))) := by
          gcongr
      _ = Real.exp Q * E''.visible b A := by
          rw [hQdef]; simp only [Real.exp_add]; ring
  have hexp0 : 0 < Real.exp t := Real.exp_pos t
  have hfinal : (Real.exp (TauAux.bd C t))⁻¹ ≤ E''.visible b A := by
    have h1 : 1 ≤ Real.exp t * (Real.exp Q * E''.visible b A) := by
      have := mul_le_mul_of_nonneg_left hmain hexp0.le
      rwa [mul_inv_cancel₀ hexp0.ne'] at this
    have h2 : Real.exp t * Real.exp Q ≤ Real.exp (TauAux.bd C t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hP3, hgQ])
    rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    calc (1 : ℝ) ≤ Real.exp t * (Real.exp Q * E''.visible b A) := h1
      _ = (Real.exp t * Real.exp Q) * E''.visible b A := by ring
      _ ≤ Real.exp (TauAux.bd C t) * E''.visible b A :=
          mul_le_mul_of_nonneg_right h2 hVV
      _ = E''.visible b A * Real.exp (TauAux.bd C t) := by ring
  refine ⟨m', Sp', E'', hm'0, ?_, ?_, hτ''c, hfinal⟩
  · exact hm'le.trans (Real.exp_le_exp.mpr hP2)
  · intro α
    exact ratHeight_mono b hP4 (pullbackPi_height F W b bbar ht0 hbbc hPC hV Ubar hUb α)

end MultilinearJumps.Nilseq

end
