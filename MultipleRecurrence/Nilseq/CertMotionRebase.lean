module

public import MultipleRecurrence.Nilseq.CertMotionGlue
public import MultipleRecurrence.Nilseq.TauHom
public import MultipleRecurrence.Nilseq.CompatLA
public import MultipleRecurrence.Nilseq.TauQuant
public import MultipleRecurrence.Nilseq.TauExists

/-! # Property N4 layer: `cert_motion`, change of declared basis

Transfer of `Splitting`, `HeightLE`, `visible`, `IsTau` between two declared bases `b, b'` of the
same Lie algebra with controlled change-of-basis matrices (used to pass from the adapted rebase of
`D` to `D`).
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators Matrix

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace W70A

section BasisChange
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (b : Module.Basis ι ℚ L) (b' : Module.Basis κ ℚ L)

/-- `b`-coordinates in terms of `b'`-coordinates. -/
theorem repr_eq_sum (x : L) (i : ι) :
    b.repr x i = ∑ k, b.repr (b' k) i * b'.repr x k := by
  have h := congrArg (fun y => b.repr y i) (b'.sum_repr x)
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- the real version of a rational coordinate relation -/
theorem real_repr_of_rat (Q : Matrix κ ι ℚ) (hQ : ∀ (x : L) (k : κ), b'.repr x k = ∑ i, Q k i * b.repr x i)
    (x : ℝ ⊗[ℚ] L) (k : κ) :
    (b'.baseChange ℝ).repr x k = ∑ i, (Q k i : ℝ) * (b.baseChange ℝ).repr x i := by
  induction x using TensorProduct.inductionOn with
  | tmul c ℓ =>
    rw [Module.Basis.baseChange_repr_tmul]
    simp only [Module.Basis.baseChange_repr_tmul, Rat.smul_def]
    rw [hQ ℓ k]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  | add x y hx hy =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]


/-- a controlled left inverse of the change-of-basis matrix -/
theorem exists_inv_matrix {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hA : ∀ i k, rationalLogHeight (b.repr (b' k) i) ≤ p) :
    ∃ S : Matrix κ ι ℚ, (∀ (x : L) (k : κ), b'.repr x k = ∑ i, S k i * b.repr x i) ∧
      ∀ k i, rationalLogHeight (S k i) ≤ (p + 2) ^ 7 := by
  classical
  let A : Matrix ι κ ℚ := Matrix.of fun i k => b.repr (b' k) i
  obtain ⟨S, hASA, hSh, -⟩ := CompatAux.exists_defining A hp hι hκ hA
  have hb : ∀ x : L, b.repr x = A *ᵥ b'.repr x := fun x => by
    funext i
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    exact repr_eq_sum b b' x i
  have hinj : ∀ z, A *ᵥ z = 0 → z = 0 := by
    intro z hz
    have h1 : (⇑(b.repr (∑ k, z k • b' k)) : ι → ℚ) = 0 := by
      have : (⇑(b'.repr (∑ k, z k • b' k)) : κ → ℚ) = z := by
        ext k
        simp [map_sum, Finsupp.finsetSum_apply, Module.Basis.repr_self, Finsupp.single_apply]
      rw [hb, this, hz]
    have h2 : ∑ k, z k • b' k = 0 := by
      refine b.repr.injective (Finsupp.ext fun i => ?_)
      simpa using congrFun h1 i
    exact funext fun k => (Fintype.linearIndependent_iff.mp b'.linearIndependent) z h2 k
  have hS : S * A = 1 := W66D.matrix_leftInv A hinj S hASA
  refine ⟨S, fun x k => ?_, hSh⟩
  have : b'.repr x = S *ᵥ b.repr x := by
    rw [hb, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]
  rw [this]
  rfl


section Transfer
variable {s : ℕ} {F : NilpotentLieFiltration L s} {g : AMap F}

theorem isSlow_transfer (M : ℝ) (Am : ι → κ → ℝ)
    (hrel : ∀ (x : ℝ ⊗[ℚ] L) (i : ι),
      (b.baseChange ℝ).repr x i = ∑ k, Am i k * (b'.baseChange ℝ).repr x k)
    (hM : ∀ i k, |Am i k| ≤ M) {A : Var → ℝ} {B : ℝ} (h : g.IsSlow b' A B) :
    g.IsSlow b A (Fintype.card κ * M * B) := by
  intro α i
  unfold AMap.coef
  rw [hrel]
  calc |∑ k, Am i k * (b'.baseChange ℝ).repr (coefficients g.log α) k|
      ≤ ∑ k, |Am i k * (b'.baseChange ℝ).repr (coefficients g.log α) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, M * (B / monomialScale A α) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hM i k) (h α k) (abs_nonneg _) ((abs_nonneg _).trans (hM i k))
    _ = Fintype.card κ * M * B / monomialScale A α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem isRational_transfer {m : ℕ} (Kd : ℕ) (hKd : 0 < Kd) (a : ι → κ → ℚ)
    (hrel : ∀ (x : ℝ ⊗[ℚ] L) (i : ι),
      (b.baseChange ℝ).repr x i = ∑ k, (a i k : ℝ) * (b'.baseChange ℝ).repr x k)
    (hden : ∀ i k, (a i k).den ∣ Kd) (h : g.IsRational b' m) : g.IsRational b (Kd * m) := by
  refine ⟨Nat.mul_pos hKd h.1, ?_⟩
  obtain ⟨n, hn⟩ := h.2
  have hn' : ∀ (α : MultiIndex) (k : κ), (n (α, k) : ℝ) = (m : ℝ) * g.coef b' α k :=
    fun α k => congrFun hn (α, k)
  choose mm hmm using fun (i : ι) (k : κ) => ClosureAux.exists_int_of_den_dvd (a i k) Kd (hden i k)
  refine ⟨fun z => ∑ k, n (z.1, k) * mm z.2 k, funext fun z => ?_⟩
  change ((∑ k, n (z.1, k) * mm z.2 k : ℤ) : ℝ) = ((Kd * m : ℕ) : ℝ) * g.coef b z.1 z.2
  unfold AMap.coef
  rw [hrel]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hn' z.1 k
  unfold AMap.coef at this
  rw [this, ← hmm]
  ring

theorem coefNorm_transfer (M : ℝ) (hM0 : 0 ≤ M) (Sm : κ → ι → ℝ)
    (hrel : ∀ (x : ℝ ⊗[ℚ] L) (k : κ),
      (b'.baseChange ℝ).repr x k = ∑ i, Sm k i * (b.baseChange ℝ).repr x i)
    (hM : ∀ k i, |Sm k i| ≤ M) (α : MultiIndex) :
    g.coefNorm b' α ≤ (Fintype.card κ * Fintype.card ι * M) * g.coefNorm b α := by
  unfold AMap.coefNorm
  set n := Real.sqrt (∑ i, g.coef b α i ^ 2) with hn
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hci : ∀ i, |g.coef b α i| ≤ n := fun i =>
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => g.coef b α i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hck : ∀ k, |g.coef b' α k| ≤ Fintype.card ι * M * n := by
    intro k
    unfold AMap.coef
    rw [hrel]
    calc |∑ i, Sm k i * (b.baseChange ℝ).repr (coefficients g.log α) i|
        ≤ ∑ i, |Sm k i * (b.baseChange ℝ).repr (coefficients g.log α) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, M * n := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hM k i) (hci i) (abs_nonneg _) hM0
      _ = Fintype.card ι * M * n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hY0 : 0 ≤ (Fintype.card κ : ℝ) * (Fintype.card ι * M * n) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : ∀ k, g.coef b' α k ^ 2 ≤ (Fintype.card ι * M * n) ^ 2 := fun k =>
    sq_le_sq' (by linarith [abs_le.mp (hck k)]) (abs_le.mp (hck k)).2
  calc ∑ k, g.coef b' α k ^ 2 ≤ ∑ _k : κ, (Fintype.card ι * M * n) ^ 2 := Finset.sum_le_sum fun k _ => h1 k
    _ = Fintype.card κ * (Fintype.card ι * M * n) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card κ : ℝ) ^ 2 * (Fintype.card ι * M * n) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have : (Fintype.card κ : ℝ) ≤ (Fintype.card κ : ℝ) * Fintype.card κ := by
          exact_mod_cast Nat.le_mul_self _
        nlinarith
    _ = _ := by ring

theorem visible_transfer {A : Var → ℝ} (hA : ∀ i, 0 < A i) (M : ℝ) (hM0 : 0 ≤ M) (Sm : κ → ι → ℝ)
    (hrel : ∀ (x : ℝ ⊗[ℚ] L) (k : κ),
      (b'.baseChange ℝ).repr x k = ∑ i, Sm k i * (b.baseChange ℝ).repr x i)
    (hM : ∀ k i, |Sm k i| ≤ M) :
    g.visible b' A ≤ (Fintype.card κ * Fintype.card ι * M) * g.visible b A := by
  set K : ℝ := Fintype.card κ * Fintype.card ι * M with hK
  have hK0 : 0 ≤ K := by positivity
  unfold AMap.visible
  have hsup : ((idxBox s).filter Temporal).sup
      (fun α => Real.toNNReal (monomialScale A α * g.coefNorm b' α)) ≤
      Real.toNNReal K * ((idxBox s).filter Temporal).sup
        (fun α => Real.toNNReal (monomialScale A α * g.coefNorm b α)) := by
    refine Finset.sup_le fun α hα => ?_
    have hsc : 0 ≤ monomialScale A α := (monomialScale_pos A hA α).le
    calc Real.toNNReal (monomialScale A α * g.coefNorm b' α)
        ≤ Real.toNNReal (K * (monomialScale A α * g.coefNorm b α)) := by
          apply Real.toNNReal_le_toNNReal
          have := coefNorm_transfer b b' M hM0 Sm hrel hM (g := g) α
          calc monomialScale A α * g.coefNorm b' α ≤ monomialScale A α * (K * g.coefNorm b α) :=
                mul_le_mul_of_nonneg_left this hsc
            _ = K * (monomialScale A α * g.coefNorm b α) := by ring
      _ = Real.toNNReal K * Real.toNNReal (monomialScale A α * g.coefNorm b α) :=
          Real.toNNReal_mul hK0
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun α =>
            Real.toNNReal (monomialScale A α * g.coefNorm b α)) hα) zero_le
  have h1 := NNReal.coe_le_coe.mpr hsup
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hK0] at h1
  exact h1

end Transfer

end BasisChange



section Rebase
open W66D

theorem good_pow (n : ℕ) (hn : 2 ≤ n) : Good (fun t : ℝ => (t + 2) ^ n) := by
  refine Good.mono (good_id.bd n (by omega)) (fun t ht => by positivity) (fun t ht => ?_)
  unfold TauAux.bd
  exact pow_le_pow_left₀ (by linarith) (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith) n

theorem tau_normalized {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} (b : Module.Basis ι ℚ L) (U : MGSub F) {E E' : AMap F}
    (hE : E.Normalized) (h : E.IsTau b U E') : E'.Normalized :=
  (TauAux.normalized_iff_vanish E').mpr (TauAux.vanish_of_isTau_left b U hE h)

/-- the transfer of a conclusion of `cert:motion` between two declared bases of controlled
change-of-basis. -/
theorem rebase_concl (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype κ]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (b' : Module.Basis κ ℚ L) (τ : ℝ),
      2 ≤ τ → BasisControlled b τ → BasisControlled b' τ →
      (∀ i k, rationalLogHeight (b.repr (b' k) i) ≤ τ) →
      ∀ (A : Var → ℝ), (∀ i, 0 < A i) → ∀ (q : AMap F) (m : ℕ) (U : MGSub F)
        (Sp : Splitting b' A (Real.exp τ) m U q), 0 < m → (m : ℝ) ≤ Real.exp τ → U.HeightLE b' τ →
        ∀ E' : AMap F, Sp.E.IsTau b' U E' → (Real.exp τ)⁻¹ ≤ E'.visible b' A →
        ∃ (m₂ : ℕ) (Sp₂ : Splitting b A (Real.exp ((τ + C) ^ C)) m₂ U q) (E'' : AMap F),
          0 < m₂ ∧ (m₂ : ℝ) ≤ Real.exp ((τ + C) ^ C) ∧ U.HeightLE b ((τ + C) ^ C) ∧
          Sp₂.E.IsTau b U E'' ∧ (Real.exp ((τ + C) ^ C))⁻¹ ≤ E''.visible b A := by
  obtain ⟨c1, hc1, htauslow⟩ := tau_slow s
  obtain ⟨c2, hc2, htauvis⟩ := tau_visible_le s
  let g1 : ℝ → ℝ := fun t => 3 * t
  let g2 : ℝ → ℝ := fun t => TauAux.bd c1 (g1 t)
  let g3 : ℝ → ℝ := fun t => t + (t + 2) ^ 7 + g2 t
  let g4 : ℝ → ℝ := fun t => TauAux.bd c2 (g3 t)
  let g5 : ℝ → ℝ := fun t => t + g4 t + (2 * t + (t + 2) ^ 7)
  let gm : ℝ → ℝ := fun t => t * t * t + t
  let gh : ℝ → ℝ := fun t => (t + 2) ^ 4
  let gf : ℝ → ℝ := fun t => g1 t + g5 t + gm t + gh t
  have G1 : Good g1 := W66D.good_natMul 3
  have G2 : Good g2 := G1.bd c1 (by omega)
  have G7 : Good (fun t : ℝ => (t + 2) ^ 7) := good_pow 7 (by norm_num)
  have G3 : Good g3 := (good_id.add G7).add G2
  have G4 : Good g4 := G3.bd c2 (by omega)
  have G5 : Good g5 := (good_id.add G4).add ((W66D.good_natMul 2).add G7)
  have Gm : Good gm := ((good_id.mul good_id).mul good_id).add good_id
  have Gh : Good gh := good_pow 4 (by norm_num)
  have Gf : Good gf := ((G1.add G5).add Gm).add Gh
  obtain ⟨C, hC, hCb⟩ := Gf.bound
  refine ⟨C, hC, ?_⟩
  intro L ι κ _ _ _ _ F b b' τ hτ hbc hbc' hA A hApos q m U Sp hm0 hmB hU E' hE' hvis
  classical
  have hτ0 : 0 ≤ τ := by linarith
  have hfin : gf τ ≤ TauAux.bd C τ := hCb C le_rfl τ hτ
  have hg1 : 0 ≤ g1 τ := (G1.choose_spec.2 τ hτ).1
  have hg2 : 0 ≤ g2 τ := (G2.choose_spec.2 τ hτ).1
  have hg3 : 0 ≤ g3 τ := (G3.choose_spec.2 τ hτ).1
  have hg4 : 0 ≤ g4 τ := (G4.choose_spec.2 τ hτ).1
  have hg5 : 0 ≤ g5 τ := (G5.choose_spec.2 τ hτ).1
  have hgm : 0 ≤ gm τ := (Gm.choose_spec.2 τ hτ).1
  have hgh : 0 ≤ gh τ := (Gh.choose_spec.2 τ hτ).1
  have hFin : ∀ x, 0 ≤ x → x ≤ g1 τ ∨ x ≤ g5 τ ∨ x ≤ gm τ ∨ x ≤ gh τ → x ≤ TauAux.bd C τ := by
    intro x hx h
    refine le_trans ?_ hfin
    change x ≤ g1 τ + g5 τ + gm τ + gh τ
    rcases h with h | h | h | h <;> linarith
  have hN1 : (Fintype.card ι : ℝ) ≤ τ := hbc.1
  have hN2 : (Fintype.card κ : ℝ) ≤ τ := hbc'.1
  have hτe : τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
  have hexp1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ0
  have hq0 : 0 ≤ (τ + 2) ^ 7 := by positivity
  -- change of basis
  obtain ⟨S, hS, hSh⟩ := exists_inv_matrix b b' hτ0 hbc.1 hbc'.1 hA
  have hAreal : ∀ (x : ℝ ⊗[ℚ] L) (i : ι), (b.baseChange ℝ).repr x i =
      ∑ k, ((b.repr (b' k) i : ℚ) : ℝ) * (b'.baseChange ℝ).repr x k := fun x i =>
    real_repr_of_rat b' b (Matrix.of fun i k => b.repr (b' k) i)
      (fun x i => repr_eq_sum b b' x i) x i
  have hSreal : ∀ (x : ℝ ⊗[ℚ] L) (k : κ), (b'.baseChange ℝ).repr x k =
      ∑ i, ((S k i : ℚ) : ℝ) * (b.baseChange ℝ).repr x i := fun x k =>
    real_repr_of_rat b b' S hS x k
  have hexp3 : Real.exp (3 * τ) = Real.exp τ * Real.exp τ * Real.exp τ := by
    rw [show 3 * τ = τ + τ + τ by ring, Real.exp_add, Real.exp_add]
  -- slowness of `E` in `b`
  have hE_slow_b : Sp.E.IsSlow b A (Real.exp (g1 τ)) := by
    have h := isSlow_transfer b b' (Real.exp τ) (fun i k => ((b.repr (b' k) i : ℚ) : ℝ)) hAreal
      (fun i k => CompatAux.abs_le_exp_of_log (hA i k)) Sp.slow
    refine TauAux.isSlow_mono_bound hApos h ?_
    change (Fintype.card κ : ℝ) * Real.exp τ * Real.exp τ ≤ Real.exp (3 * τ)
    rw [hexp3]
    gcongr
    exact hN2.trans hτe
  -- the denominator
  set Kd : ℕ := ∏ i, ∏ k, (b.repr (b' k) i).den with hKd
  have hKd0 : 0 < Kd := Finset.prod_pos fun i _ => Finset.prod_pos fun k _ => (b.repr (b' k) i).pos
  have hKdd : ∀ i k, (b.repr (b' k) i).den ∣ Kd := fun i k =>
    (Finset.dvd_prod_of_mem (fun k => (b.repr (b' k) i).den) (Finset.mem_univ k)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ k, (b.repr (b' k) i).den) (Finset.mem_univ i))
  have hKdle : (Kd : ℝ) ≤ Real.exp (τ * τ * τ) := by
    have h1 : ∀ i k, ((b.repr (b' k) i).den : ℝ) ≤ Real.exp τ := fun i k =>
      (Nat.cast_le.mpr (CompatAux.rhl_of_log (hA i k)).2).trans (Nat.floor_le (Real.exp_nonneg τ))
    calc (Kd : ℝ) = ∏ i, ∏ k, ((b.repr (b' k) i).den : ℝ) := by
          rw [hKd]; push_cast; rfl
      _ ≤ ∏ _i : ι, ∏ _k : κ, Real.exp τ :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            fun i _ => Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ => h1 i k
      _ = Real.exp (τ * ((Fintype.card ι : ℝ) * Fintype.card κ)) := by
          simp only [Finset.prod_const, Finset.card_univ]
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (τ * τ * τ) := Real.exp_le_exp.mpr (by
          have h1 : (Fintype.card ι : ℝ) * Fintype.card κ ≤ τ * τ :=
            mul_le_mul hN1 hN2 (Nat.cast_nonneg _) hτ0
          nlinarith)
  have hrat : Sp.R.IsRational b (Kd * m) :=
    isRational_transfer b b' Kd hKd0 (fun i k => b.repr (b' k) i) hAreal hKdd Sp.rat
  have hm₂ : ((Kd * m : ℕ) : ℝ) ≤ Real.exp (gm τ) := by
    push_cast
    calc (Kd : ℝ) * m ≤ Real.exp (τ * τ * τ) * Real.exp τ :=
          mul_le_mul hKdle hmB (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (gm τ) := by rw [← Real.exp_add]
  -- the normal representative with respect to `b`
  obtain ⟨E'', hE''⟩ := (exists_unique_tau b U Sp.E Sp.E_norm).exists
  have hE''n : E''.Normalized := tau_normalized b U Sp.E_norm hE''
  have hτg1 : τ ≤ g1 τ := by change τ ≤ 3 * τ; linarith
  have hE''slow : E''.IsSlow b A (Real.exp (g2 τ)) :=
    htauslow F b (g1 τ) hg1 (TauAux.basisControlled_mono hbc hτg1) U A hApos Sp.E E'' Sp.E_norm
      hE_slow_b hE''
  have hτg3 : τ ≤ g3 τ := by
    change τ ≤ τ + (τ + 2) ^ 7 + g2 τ
    linarith
  have hE''slow' : E''.IsSlow b' A (Real.exp (g3 τ)) := by
    have h := isSlow_transfer b' b (Real.exp ((τ + 2) ^ 7)) (fun k i => ((S k i : ℚ) : ℝ)) hSreal
      (fun k i => CompatAux.abs_le_exp_of_log (hSh k i)) hE''slow
    refine TauAux.isSlow_mono_bound hApos h ?_
    calc (Fintype.card ι : ℝ) * Real.exp ((τ + 2) ^ 7) * Real.exp (g2 τ)
        ≤ Real.exp τ * Real.exp ((τ + 2) ^ 7) * Real.exp (g2 τ) := by
          gcongr; exact hN1.trans hτe
      _ = Real.exp (g3 τ) := by
          change _ = Real.exp (τ + (τ + 2) ^ 7 + g2 τ)
          rw [Real.exp_add, Real.exp_add]
  -- `E''` is also the normal representative with respect to `b'`
  have hinExp : (Sp.E⁻¹ * E'').InExp U := by
    obtain ⟨_, D₁, hD₁, hED⟩ := hE''
    have : Sp.E⁻¹ * E'' = D₁⁻¹ := by rw [hED]; group
    rw [this]
    exact W66D.inExp_inv hD₁
  have hτ'' : E''.IsTau b' U E' := hE'.congr_coset hinExp
  have hbc3 : BasisControlled b' (g3 τ) := TauAux.basisControlled_mono hbc' hτg3
  have hv1 : E'.visible b' A ≤ Real.exp (g4 τ) * E''.visible b' A :=
    htauvis F b' (g3 τ) hg3 hbc3 U A hApos E'' E' hE''n hE''slow' hτ''
  have hv2 : E''.visible b' A ≤ ((Fintype.card κ : ℝ) * Fintype.card ι * Real.exp ((τ + 2) ^ 7)) *
      E''.visible b A :=
    visible_transfer b b' hApos (Real.exp ((τ + 2) ^ 7)) (Real.exp_pos _).le
      (fun k i => ((S k i : ℚ) : ℝ)) hSreal (fun k i => CompatAux.abs_le_exp_of_log (hSh k i))
  have hKc : (Fintype.card κ : ℝ) * Fintype.card ι * Real.exp ((τ + 2) ^ 7) ≤
      Real.exp (2 * τ + (τ + 2) ^ 7) := by
    have h1 : (Fintype.card κ : ℝ) * Fintype.card ι ≤ Real.exp τ * Real.exp τ :=
      mul_le_mul (hN2.trans hτe) (hN1.trans hτe) (Nat.cast_nonneg _) (Real.exp_pos _).le
    calc (Fintype.card κ : ℝ) * Fintype.card ι * Real.exp ((τ + 2) ^ 7)
        ≤ Real.exp τ * Real.exp τ * Real.exp ((τ + 2) ^ 7) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (2 * τ + (τ + 2) ^ 7) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hvisb : (Real.exp (g5 τ))⁻¹ ≤ E''.visible b A := by
    have hV0 : 0 ≤ E''.visible b A := ClosureAux.visible_nonneg b A E''
    have h1 : (Real.exp τ)⁻¹ ≤ Real.exp (g4 τ) * (Real.exp (2 * τ + (τ + 2) ^ 7) * E''.visible b A) :=
      hvis.trans (hv1.trans (mul_le_mul_of_nonneg_left (hv2.trans
        (mul_le_mul_of_nonneg_right hKc hV0)) (Real.exp_pos _).le))
    have hexp5 : Real.exp (g5 τ) =
        Real.exp τ * (Real.exp (g4 τ) * Real.exp (2 * τ + (τ + 2) ^ 7)) := by
      change Real.exp (τ + g4 τ + (2 * τ + (τ + 2) ^ 7)) = _
      rw [Real.exp_add, Real.exp_add]; ring
    have hpos := Real.exp_pos (g5 τ)
    have hpos1 := Real.exp_pos τ
    have h2 : 1 ≤ Real.exp (g5 τ) * E''.visible b A := by
      rw [hexp5]
      have := mul_le_mul_of_nonneg_left h1 hpos1.le
      rw [mul_inv_cancel₀ hpos1.ne'] at this
      calc (1 : ℝ) ≤ Real.exp τ * (Real.exp (g4 τ) * (Real.exp (2 * τ + (τ + 2) ^ 7) * E''.visible b A)) := this
        _ = _ := by ring
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  -- assemble
  have hBd : ∀ x, x ≤ g1 τ ∨ x ≤ g5 τ ∨ x ≤ gm τ ∨ x ≤ gh τ → 0 ≤ x → x ≤ TauAux.bd C τ :=
    fun x h hx => hFin x hx h
  let Sp₂ : Splitting b A (Real.exp (TauAux.bd C τ)) (Kd * m) U q :=
    { E := Sp.E, Φ := Sp.Φ, R := Sp.R, mul_eq := Sp.mul_eq, E_norm := Sp.E_norm,
      R_norm := Sp.R_norm,
      slow := TauAux.isSlow_mono_bound hApos hE_slow_b
        (Real.exp_le_exp.mpr (hBd _ (Or.inl le_rfl) hg1)),
      mid := Sp.mid, rat := hrat }
  refine ⟨Kd * m, Sp₂, E'', Nat.mul_pos hKd0 hm0,
    hm₂.trans (Real.exp_le_exp.mpr (hBd _ (Or.inr (Or.inr (Or.inl le_rfl))) hgm)), ?_, hE'', ?_⟩
  · intro α
    obtain ⟨k, v, hspan, hh⟩ := hU α
    refine ⟨k, v, hspan, fun i j => ?_⟩
    have := rational_functional_value_logHeight b' (b.coord j) hτ0 hbc'.1
      (fun k' => by rw [Module.Basis.coord_apply]; exact hA j k') (v i) (hh i)
    rw [Module.Basis.coord_apply] at this
    exact this.trans (hBd _ (Or.inr (Or.inr (Or.inr le_rfl))) hgh)
  · exact (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr
      (hBd _ (Or.inr (Or.inl le_rfl)) hg5))).trans hvisb

end Rebase

end W70A

end MultilinearJumps.Nilseq

end
