module

public import MultipleRecurrence.Nilseq.RecordSpaceBasic
public import MultipleRecurrence.Nilseq.CertMotionMain
public import MultipleRecurrence.Nilseq.FixPaths

/-! # Property N4 layer: Step 2, the record space and the witness

`n4_record_space` (`NS/n:sep#record-space`, source lines 316-325): a record `e = (τ, k)` gives, by
`cert_motion` (period one, full spatial interval `[0, N)`, parameter polynomial in `p`), a
splitting of the tuple's product path with a visible time coefficient.  The square mean of the
record is the sum of two brackets `[D(U,U) - D(W,U)] + [D(W,W) - D(U,W)]`, one of modulus at least
`e^{-p}/2`; each `D(a,b)` is the box mean over `[0,N) × [1,a] × [1,b]` of one fixed observable of
the product path (`W73A.mean_probe`).  `motionConcl_iff_witness` repackages `MotionConcl` as the
existence of a `Witness`. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MultilinearJumps.Nilseq

open W73A

open MultilinearJumps in
theorem n4_record_space (s m : ℕ) (S : Finset (Fin m → ℤ)) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (p t : ℝ), 2 ≤ p → p ≤ t →
      ∀ ψ : (i : Fin m) → Ω i → ℤ → ℝ, ∀ (y₀ : ℤ)
      (M : (Σ i, Ω i) → LabelModel s) (obs : ∀ ℓ : (Σ i, Ω i), S → Fin 2 → (M ℓ).D.Space → ℝ),
      LabelPaths S ψ y₀ s t M obs →
      ∀ (H : ℕ), 0 < H → ∀ (N : ℕ), H ≤ N →
      ∀ (τ : LabelTuple Ω) (k : ℕ), IsRecord S ψ p H y₀ N τ k → (t + C) ^ C ≤ (k : ℝ) →
      MotionConcl (piModel M (labelsOf τ)) (Real.exp ((t + C) ^ C)) (qpi M (labelsOf τ)) N (2 ^ k) := by
  classical
  obtain ⟨C₀, hC₀, hcert⟩ := cert_motion.{0} s
  refine ⟨5 * C₀ + m + 3, by omega, ?_⟩
  intro Ω _ _ p t hp hpt ψ y₀ M obs hLP H hH N hHN τ k hrec hk
  obtain ⟨-, c, hcS, U, hU, W, hW, hsq⟩ := hrec
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht2 : 2 ≤ t := hp.trans hpt
  -- the budget
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, t₁ = (t + m + 2) ^ 5 := ⟨_, rfl⟩
  have hx4 : 4 ≤ t + m + 2 := by linarith
  have ht₁ge : t + m + 2 ≤ t₁ := by
    rw [ht₁]
    calc t + m + 2 = (t + m + 2) ^ 1 := (pow_one _).symm
      _ ≤ (t + m + 2) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- scales
  simp only [MultilinearJumps.scaleSet, Finset.mem_filter, Finset.mem_Icc] at hU hW
  have hk2 : 0 < 2 ^ k := pow_pos (by norm_num) k
  have h2kN : 2 ^ k ≤ N := hU.1.1.trans (hU.2.trans hHN)
  -- instances on the product space
  have : FiniteDimensional ℚ (∀ ℓ : labelsOf τ, (M ℓ).L) :=
    (piModel M (labelsOf τ)).basis.finiteDimensional_of_finite
  let : TopologicalSpace (ℝ ⊗[ℚ] (∀ ℓ : labelsOf τ, (M ℓ).L)) :=
    moduleTopology ℝ (ℝ ⊗[ℚ] (∀ ℓ : labelsOf τ, (M ℓ).L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ ℓ : labelsOf τ, (M ℓ).L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ ℓ : labelsOf τ, (M ℓ).L))
  let : T2Space (ℝ ⊗[ℚ] (∀ ℓ : labelsOf τ, (M ℓ).L)) :=
    realification_moduleTopology_t2 (piModel M (labelsOf τ)).basis
  -- the means
  let lp : ℕ → ℤ → ℝ := fun a y => MultilinearJumps.labelProduct ψ c τ a y
  let DD : ℕ → ℕ → ℝ := fun a b => (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico y₀ (y₀ + N), lp a y * lp b y
  have hcard : (Fintype.card (labelsOf τ) : ℝ) ≤ t + m := by
    rw [Fintype.card_coe]
    have := labelsOf_card_le τ
    have h : ((labelsOf τ).card : ℝ) ≤ m := by exact_mod_cast this
    linarith
  have hgeo : ∀ ℓ : labelsOf τ, (M ℓ).D.GeometryComplexityLE (t + m) :=
    fun ℓ => (hLP.geometry ℓ).mono _ (by linarith)
  have hgeoPi : (piModel M (labelsOf τ)).GeometryComplexityLE t₁ := by
    refine (pi_geom M (labelsOf τ) (by linarith) (by linarith : t ≤ t + m) hcard
      (fun ℓ => hLP.geometry ℓ)).mono _ ?_
    rw [ht₁]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hobsReg : ∀ ω, ObsRegular (piModel M (labelsOf τ)) (Real.exp t₁)
      (recObs M τ obs ⟨c, hcS⟩ ω) := by
    intro ω
    have := prodObs_regular M (labelsOf τ) (P := t + m) (K := Real.exp t) (Kf := Real.exp t₁)
      (by linarith) hcard hgeo (fun ℓ κ x => obs ℓ.1 ⟨c, hcS⟩ κ x)
      (fun ℓ κ x => hLP.obs_range ℓ.1 ⟨c, hcS⟩ κ x)
      (fun ℓ κ => hLP.obs_regular ℓ.1 ⟨c, hcS⟩ κ) (Real.exp_nonneg _) (by
        have := budget_exp t (t + m) ht2 (by linarith)
        rw [ht₁]
        convert this using 3)
    exact this
  have hNpos : 0 < N := hH.trans_le hHN
  have hbp := budget_pow t ht2 m C₀
  rw [← ht₁] at hbp
  have he1 : (t₁ + C₀) ^ C₀ ≤ (k : ℝ) / 2 := by linarith
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hB1 : Real.exp ((t₁ + C₀) ^ C₀) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have e : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    push_cast
    rw [e]
    apply Real.exp_le_exp.mpr
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hB2 : Real.exp ((t₁ + C₀) ^ C₀) ≤ (N : ℝ) :=
    hB1.trans (by exact_mod_cast h2kN)
  have hR : ∀ x : ℕ, (2 ^ k ≤ x ∧ x ≤ 2 ^ (k + 1)) → (2 ^ k ≤ x ∧ x ≤ 2 * 2 ^ k) := by
    intro x hx
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hmain : ∀ a₁ b₁ a₂ b₂ : ℕ, (2 ^ k ≤ a₁ ∧ a₁ ≤ 2 ^ (k + 1)) → (2 ^ k ≤ b₁ ∧ b₁ ≤ 2 ^ (k + 1)) →
      (2 ^ k ≤ a₂ ∧ a₂ ≤ 2 ^ (k + 1)) → (2 ^ k ≤ b₂ ∧ b₂ ≤ 2 ^ (k + 1)) →
      Real.exp (-t₁) ≤ |DD a₁ b₁ - DD a₂ b₂| →
      MotionConcl (piModel M (labelsOf τ)) (Real.exp ((t₁ + C₀) ^ C₀)) (qpi M (labelsOf τ)) N (2 ^ k) := by
    intro a₁ b₁ a₂ b₂ h1 h2 h3 h4 hdiff
    have hyp : MotionHyp (piModel M (labelsOf τ)) t₁ (qpi M (labelsOf τ)) N (2 ^ k) 0 N 1
        (recObs M τ obs ⟨c, hcS⟩) ![![a₁, b₁], ![a₂, b₂]] := by
      refine ⟨by linarith, hgeoPi, qpi_normalized M _, hNpos, hk2, ⟨le_rfl, by simp⟩, ?_, le_rfl, ?_,
        hobsReg, ?_, ?_⟩
      · have : Real.exp (-t₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      · simpa using Real.one_le_exp (by linarith : (0 : ℝ) ≤ t₁)
      · intro b i
        fin_cases b <;> fin_cases i
        exacts [hR _ h1, hR _ h2, hR _ h3, hR _ h4]
      · have ha₁ : 0 < a₁ := hk2.trans_le h1.1
        have hb₁ : 0 < b₁ := hk2.trans_le h2.1
        have ha₂ : 0 < a₂ := hk2.trans_le h3.1
        have hb₂ : 0 < b₂ := hk2.trans_le h4.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mean_probe M τ ψ y₀ t obs hLP ⟨c, hcS⟩ N a₁ b₁ hNpos ha₁ hb₁,
          mean_probe M τ ψ y₀ t obs hLP ⟨c, hcS⟩ N a₂ b₂ hNpos ha₂ hb₂, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        exact hdiff
    exact hcert (piModel M (labelsOf τ)) t₁ (qpi M (labelsOf τ)) N (2 ^ k) 0 N 1
      (recObs M τ obs ⟨c, hcS⟩) ![![a₁, b₁], ![a₂, b₂]] hyp hB2 hB1
  have hsum : Real.exp (-p) ≤ (DD U U - DD W U) + (DD W W - DD U W) :=
    hsq.trans_eq (sq_split (N := N) y₀ (fun y => lp U y) (fun y => lp W y))
  have hexp : Real.exp (-t₁) ≤ Real.exp (-p) / 2 := by
    have h1 : Real.exp (-t₁) ≤ Real.exp (-p) * Real.exp (-1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      norm_num
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.exp_pos (-p)
    nlinarith
  have hU' : 2 ^ k ≤ U ∧ U ≤ 2 ^ (k + 1) := ⟨hU.1.1, hU.1.2⟩
  have hW' : 2 ^ k ≤ W ∧ W ≤ 2 ^ (k + 1) := ⟨hW.1.1, hW.1.2⟩
  have hfin : MotionConcl (piModel M (labelsOf τ)) (Real.exp ((t₁ + C₀) ^ C₀)) (qpi M (labelsOf τ))
      N (2 ^ k) := by
    by_cases hb : Real.exp (-p) / 2 ≤ DD U U - DD W U
    · exact hmain U U W U hU' hU' hW' hU' (hexp.trans (hb.trans (le_abs_self _)))
    · have : Real.exp (-p) / 2 ≤ DD W W - DD U W := by linarith
      exact hmain W W U W hW' hW' hU' hW' (hexp.trans (this.trans (le_abs_self _)))
  refine W70A.motionConcl_mono (piModel M (labelsOf τ)) hNpos hk2 (Real.exp_pos _) ?_ hfin
  refine Real.exp_le_exp.mpr ?_
  have : 0 ≤ (t₁ + C₀) ^ C₀ := by
    have : (0 : ℝ) ≤ t₁ := by linarith
    positivity
  linarith

theorem motionConcl_iff_witness {Λ : Type} [Fintype Λ] [DecidableEq Λ] {s : ℕ} (M : Λ → LabelModel s)
    (N k : ℕ) (Λe : Finset Λ) (t : ℝ) :
    MotionConcl (piModel M Λe) (Real.exp t) (qpi M Λe) N (2 ^ k) ↔
      ∃ w : Witness M N t, w.Λe = Λe ∧ w.k = k := by
  constructor
  · rintro ⟨m, U, Sp, hm0, hmB, hU, E', hE', hvis⟩
    refine ⟨⟨Λe, k, U, m, Sp, E', hm0, hmB, ?_, hE', hvis⟩, rfl, rfl⟩
    rwa [Real.log_exp] at hU
  · rintro ⟨⟨Λe', k', U, m, Sp, E', hm0, hmB, hU, hE', hvis⟩, h1, h2⟩
    dsimp only at h1 h2
    subst h1
    subst h2
    exact ⟨m, U, Sp, hm0, hmB, by rwa [Real.log_exp], E', hE', hvis⟩

end MultilinearJumps.Nilseq

end
