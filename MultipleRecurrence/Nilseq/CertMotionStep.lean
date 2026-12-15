module

public import MultipleRecurrence.Nilseq.CertMotionGlue
public import MultipleRecurrence.Nilseq.CertMotionUniform
public import MultipleRecurrence.Nilseq.Residue
public import MultipleRecurrence.Nilseq.SplitSymbol
public import MultipleRecurrence.Nilseq.MotionBase

/-! # Property N4 layer: `cert_motion`, the induction step (adapted bases)

`Spec s C`: the statement of `cert:motion` at degree `s` for nilmanifolds with an adapted declared
basis.  `spec_succ`: `Spec s CI → ∃ C, Spec (s + 1) C`, by the chain
residue/mode → split symbol → (dichotomy) → periodic lattice → quotient observations →
induction hypothesis on the quotient model → controlled lift → lift.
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

/-- `cert:motion` at degree `s` with the constant `C`, for nilmanifolds with an adapted basis. -/
def Spec (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ), AdaptedBasis D w →
    ∀ (t : ℝ) (q : AMap D.filtration) (S T₀ : ℕ) (a₀ : ℤ) (ℓ₀ r : ℕ)
      (F : (Var → ZMod r) → ℝ → D.Space → ℂ) (N : Fin 2 → Fin 2 → ℕ),
      MotionHyp D t q S T₀ a₀ ℓ₀ r F N →
      Real.exp ((t + C) ^ C) ≤ S → Real.exp ((t + C) ^ C) ≤ T₀ →
      MotionConcl D (Real.exp ((t + C) ^ C)) q S T₀

theorem spec_zero : ∃ C : ℕ, 2 ≤ C ∧ Spec.{u} 0 C := by
  obtain ⟨C, hC, hbase⟩ := motion_base.{u}
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D w hw t q S T₀ a₀ ℓ₀ r F N hyp hS hT
  exact (hbase D t q S T₀ a₀ ℓ₀ r F N hyp hT).elim

open NilpotentLieFiltration in
theorem spec_succ (s CI : ℕ) (hCI : 2 ≤ CI) (hI : Spec.{u} s CI) :
    ∃ C : ℕ, 2 ≤ C ∧ Spec.{u} (s + 1) C := by
  obtain ⟨C₁, hC₁, hres⟩ := motion_residue_mode.{u} (s + 1) (by omega)
  obtain ⟨C₂, hC₂, hsplit⟩ := motion_split_symbol.{u} (s + 1) (by omega)
  obtain ⟨C₃, hC₃, hper⟩ := periodicU.{u} s
  obtain ⟨C₄, hC₄, hobsq⟩ := quotObsU.{u} s
  obtain ⟨C₆, hC₆, hpic⟩ := exists_piControlled.{u, 0, 0} s
  obtain ⟨C₇, hC₇, hlift⟩ := motion_lift.{u, 0, 0} s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨Cv, hCv, hbv⟩ := exists_natPolynomial_eval_budget
    ((X + 1 + (X + 1 + 2) ^ 7 + 2) ^ 9)
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = C₁ + C₂ + C₃ + C₄ + C₆ + C₇ + CI + Cv + 8 := ⟨_, rfl⟩
  have hK8 : 8 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  obtain ⟨Cf, hCf, hbound⟩ := (chain_good (K := K) hK1 7).bound
  refine ⟨Cf, hCf, ?_⟩
  intro L _ _ d _ _ _ _ D w hw t q S T₀ a₀ ℓ₀ r F N hyp hS hT
  have ht : 2 ≤ t := hyp.two_le
  have ht0 : 0 ≤ t := by linarith
  have hc0 : ∀ i, 0 ≤ chain K i t := fun i => chain_nonneg hK1 ht0 i
  have hcm : ∀ i j, i ≤ j → chain K i t ≤ chain K j t := fun i j h => chain_mono hK1 ht0 h
  have hcl : ∀ i, 7 * chain K i t + 10 ≤ chain K (i + 1) t := fun i => lin_le_chain hK8 ht0 i
  have hcb : ∀ C i, 1 ≤ C → C ≤ K → TauAux.bd C (chain K i t) ≤ chain K (i + 1) t := by
    intro C i hC hCK; rw [chain_succ]; exact TauAux.bd_mono_C (hc0 i) hC hCK
  have hfin : chain K 7 t ≤ TauAux.bd Cf t := hbound Cf le_rfl t ht
  have hSj : ∀ i, i ≤ 7 → Real.exp (chain K i t) ≤ S := fun i hi =>
    (Real.exp_le_exp.mpr ((hcm i 7 hi).trans hfin)).trans hS
  have hTj : ∀ i, i ≤ 7 → Real.exp (chain K i t) ≤ T₀ := fun i hi =>
    (Real.exp_le_exp.mpr ((hcm i 7 hi).trans hfin)).trans hT
  have hS0 : 0 < S := hyp.S_pos
  have hT0 : 0 < T₀ := hyp.T_pos
  have hApos := sides_pos hS0 hT0
  -- stage 1: residue class and vertical mode
  have hu1 : (t + C₁) ^ C₁ ≤ chain K 1 t := hcb C₁ 0 (by omega) (by omega)
  obtain ⟨a', ℓ', ω₀, η, Fχ, ρ, b₀, ha1, ha2, hℓ1, hηh, hχ, hreg, hρ, hdiff, hmean⟩ :=
    hres D t q S T₀ a₀ ℓ₀ r F N hyp ((Real.exp_le_exp.mpr hu1).trans (hTj 1 (by norm_num)))
  have ha'0 : 0 ≤ a' := hyp.interval.1.trans ha1
  have ha'S : a' + ℓ' ≤ S := ha2.trans hyp.interval.2
  have hℓ'S : ℓ' ≤ S := by omega
  have hc00 : chain K 0 t = t := rfl
  have hlin1 : 7 * t + 10 ≤ chain K 1 t := by have := hcl 0; rwa [hc00] at this
  have ht1 : 2 ≤ chain K 1 t := by linarith
  have hℓ' : Real.exp (-3 * chain K 1 t) / 200 * S ≤ ℓ' := by
    have hKc : ((⌈100 * Real.exp (2 * t)⌉₊ : ℕ) : ℝ) ≤ 100 * Real.exp (2 * t) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hℓ₀ : (ℓ₀ : ℝ) ≤ ℓ' * (⌈100 * Real.exp (2 * t)⌉₊ : ℕ) + (⌈100 * Real.exp (2 * t)⌉₊ : ℕ) := by
      exact_mod_cast hℓ1
    exact interval_bound ht0 hlin1 hKc
      (Nat.cast_nonneg _) hyp.interval_long hℓ₀ (hSj 1 (by norm_num))
  -- stage 2: the splitting of the symbol
  have hg0 : D.GeometryComplexityLE t := hyp.geometry
  have hg1 : D.GeometryComplexityLE (chain K 1 t) := hg0.mono D (hcm 0 1 (by norm_num))
  have hr1 : (r : ℝ) ≤ Real.exp (chain K 1 t) :=
    hyp.r_le.trans (Real.exp_le_exp.mpr (hcm 0 1 (by norm_num)))
  have hη1 : ∀ i, rationalLogHeight (η (D.basis i)) ≤ chain K 1 t := fun i => (hηh i).trans hu1
  have hρ1 : Real.exp (-chain K 1 t) ≤ ρ := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hρ
    have : (t + C₁) ^ C₁ ≤ chain K 1 t := hu1
    linarith
  have hreg1 : ObsRegular D (Real.exp (chain K 1 t)) (fun _ => Fχ) :=
    W67A.obsRegular_mono D (Real.exp_le_exp.mpr hu1) hreg
  have hu2 : (chain K 1 t + C₂) ^ C₂ ≤ chain K 2 t := hcb C₂ 1 (by omega) (by omega)
  obtain ⟨W, m, Sp, hWgr, hWsp, hm0, hmB, hvan, hτ⟩ :=
    hsplit D w hw (chain K 1 t) ht1 hg1 q hyp.normalized S T₀ a' ℓ' r hyp.r_pos hr1 hℓ' hℓ'S ω₀ η hη1
      Fχ ρ (N b₀) hρ1 (hyp.N_range b₀) hreg1 hχ hmean
      ((Real.exp_le_exp.mpr hu2).trans (hTj 2 (by norm_num)))
      ((Real.exp_le_exp.mpr hu2).trans (hSj 2 (by norm_num)))
  -- stage 3: the periodic lattice
  have hg2 : D.GeometryComplexityLE (chain K 2 t) := hg0.mono D (hcm 0 2 (by norm_num))
  have ht2 : 2 ≤ chain K 2 t := ht.trans (hcm 0 2 (by norm_num))
  have hWsp2 : ∃ v : Fin d → D.filtration.AssociatedGraded, Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      ∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hw).repr (v i) j) ≤
        chain K 2 t := by
    obtain ⟨v, hspan, hh⟩ := hWsp
    exact ⟨v, hspan, fun i j => (hh i j).trans hu2⟩
  have hm2 : (m : ℝ) ≤ Real.exp (chain K 2 t) := hmB.trans (Real.exp_le_exp.mpr hu2)
  have hu3 : (chain K 2 t + C₃) ^ C₃ ≤ chain K 3 t := hcb C₃ 2 (by omega) (by omega)
  obtain ⟨r₁, d₁, b', w', hl, Γ', N', hN', hin, hout, hr₁0, hr₁, hbh, hgeom', hperiod, hlat⟩ :=
    hper D W w hw (chain K 2 t) (hc0 2) hg2 hWgr hWsp2 Sp.R m Sp.R_norm hm0 hm2 Sp.rat
  -- the height of `V_W`
  have hVh := vsub_heightLE D W w hw (chain K 2 t) (hc0 2) hg2 hWsp2
  have hvb : (chain K 2 t + 1 + (chain K 2 t + 1 + 2) ^ 7 + 2) ^ 9 ≤ chain K 3 t := by
    have h1 : (chain K 2 t + 1 + (chain K 2 t + 1 + 2) ^ 7 + 2) ^ 9 ≤ (chain K 2 t + Cv) ^ Cv := by
      simpa [X, Polynomial.eval₂_pow] using hbv (chain K 2 t) (hc0 2)
    exact h1.trans (hcb Cv 2 (by omega) (by omega))
  -- the dichotomy
  by_cases hdich : Real.exp (chain K 4 t) * Sp.E.visible D.basis (sides S T₀) ≤ ρ / 8
  swap
  · -- the visible size of `E` is already large
    rw [not_le] at hdich
    have hB27 : Real.exp ((chain K 1 t + C₂) ^ C₂) ≤ Real.exp (chain K 7 t) :=
      Real.exp_le_exp.mpr (hu2.trans (hcm 2 7 (by norm_num)))
    have hconcl : MotionConcl D (Real.exp (chain K 7 t)) q S T₀ := by
      refine ⟨m, MGSub.ofGraded D.filtration W, relax Sp hApos hB27, hm0, hmB.trans hB27, ?_,
        Sp.E, hτ, ?_⟩
      · rw [Real.log_exp]
        exact heightLE_mono hVh (hvb.trans (hcm 3 7 (by norm_num)))
      · refine vis_bound hρ1 hdich ?_
        have h14 := hcm 1 4 (by norm_num)
        have h57 := hcm 5 7 (by norm_num)
        have h45 := hcl 4
        have h4 := hc0 4
        linarith
    exact motionConcl_mono D hS0 hT0 (Real.exp_pos _) (Real.exp_le_exp.mpr hfin) hconcl
  -- the quotient by the last layer
  have hdich' : Real.exp ((chain K 3 t + C₄) ^ C₄) * Sp.E.visible D.basis (sides S T₀) ≤ ρ / 8 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hcb C₄ 3 (by omega) (by omega)))
      (ClosureAux.visible_nonneg D.basis (sides S T₀) Sp.E)).trans hdich
  have ht3 : 2 ≤ chain K 3 t := ht.trans (hcm 0 3 (by norm_num))
  have hg3 : D.GeometryComplexityLE (chain K 3 t) := hg0.mono D (hcm 0 3 (by norm_num))
  have h13 := hcm 1 3 (by norm_num)
  have h23 := hcm 2 3 (by norm_num)
  have h03 := hcm 0 3 (by norm_num)
  have hu4 : (chain K 3 t + C₄) ^ C₄ ≤ chain K 4 t := hcb C₄ 3 (by omega) (by omega)
  have hB23 : Real.exp ((chain K 1 t + C₂) ^ C₂) ≤ Real.exp (chain K 3 t) :=
    Real.exp_le_exp.mpr (hu2.trans h23)
  let _ : TopologicalSpace (ℝ ⊗[ℚ] Hq D.filtration W) := moduleTopology ℝ _
  have : IsTopologicalAddGroup (ℝ ⊗[ℚ] Hq D.filtration W) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  have : ContinuousSMul ℝ (ℝ ⊗[ℚ] Hq D.filtration W) := inferInstance
  have : T2Space (ℝ ⊗[ℚ] Hq D.filtration W) :=
    realification_moduleTopology_t2
      ((FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout).basis
  have hℓ3 : Real.exp (-3 * chain K 3 t) / 200 * S ≤ ℓ' := by
    refine le_trans ?_ hℓ'
    have : Real.exp (-3 * chain K 3 t) ≤ Real.exp (-3 * chain K 1 t) :=
      Real.exp_le_exp.mpr (by linarith)
    have hS' : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    gcongr
  obtain ⟨Fbar, hFobs, hFpt, hFdiff⟩ := hobsq D W w hw (chain K 3 t) ht3 hg3 q S T₀ a' ℓ' r ω₀ η Fχ ρ N m
    (relax Sp hApos hB23) hyp.r_pos (hyp.r_le.trans (Real.exp_le_exp.mpr h03)) hyp.N_range ha'0 ha'S hℓ3
    ((Real.exp_le_exp.mpr hu4).trans (hTj 4 (by norm_num)))
    ((Real.exp_le_exp.mpr hu4).trans (hSj 4 (by norm_num))) hτ hvan hχ
    (W67A.obsRegular_mono D (Real.exp_le_exp.mpr (hu1.trans h13)) hreg)
    (hρ1.trans' (Real.exp_le_exp.mpr (by linarith))) hdich' hdiff r₁ d₁ hr₁0
    (by exact_mod_cast hr₁.trans (Real.exp_le_exp.mpr hu3)) b' w' hl Γ' N' hN' hin hout
    (hgeom'.mono _ hu3) (fun i j => (hbh i j).trans hu3) hperiod hlat
  let Dq := (FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout
  have hgq : Dq.GeometryComplexityLE (chain K 3 t) :=
    topQuotientModel_geometry (FH D.filtration W) b' w' hl Γ' N' hN' hin hout (hc0 3)
      (hgeom'.mono _ hu3)
  have ht5 : 2 ≤ chain K 5 t := ht.trans (hcm 0 5 (by norm_num))
  have h4 := hc0 4
  have h14 := hcm 1 4 (by norm_num)
  have h04 := hcm 0 4 (by norm_num)
  have h34 := hcm 3 4 (by norm_num)
  have h45 := hcl 4
  have hr₁1 : (r₁ : ℝ) ≤ Real.exp (chain K 3 t) := hr₁.trans (Real.exp_le_exp.mpr hu3)
  have hypq : MotionHyp Dq (chain K 5 t) (PiMap D.filtration W Sp.Φ) S T₀ a' ℓ' (r * r₁) Fbar N := by
    refine ⟨ht5, hgq.mono Dq (hcm 3 5 (by norm_num)),
      PiMap_normalized _ _ _ Sp.mid (phi_normalized Sp hyp.normalized), hS0, hT0, ⟨ha'0, ha'S⟩,
      ?_, ?_, ?_, ?_, hyp.N_range, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (exp_neg_le (t₁ := chain K 1 t) (by linarith))
        (Nat.cast_nonneg _)).trans hℓ'
    · exact Nat.mul_pos hyp.r_pos hr₁0
    · push_cast
      calc (r : ℝ) * r₁ ≤ Real.exp t * Real.exp (chain K 3 t) :=
            mul_le_mul hyp.r_le hr₁1 (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (t + chain K 3 t) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hcm 0 3 (by norm_num : 0 ≤ 3), hcm 3 4 (by norm_num : 3 ≤ 4)])
    · exact fun ω => W67A.obsRegular_mono Dq (Real.exp_le_exp.mpr (hu4.trans (hcm 4 5 (by norm_num)))) (hFobs ω)
    · refine (diff_bound (Nat.one_le_cast.mpr hyp.r_pos) hyp.r_le hρ1 ?_).trans hFdiff
      linarith
  -- the induction hypothesis on the quotient model
  have hu6 : (chain K 5 t + CI) ^ CI ≤ chain K 6 t := hcb CI 5 (by omega) (by omega)
  obtain ⟨mb, Ubar, Sb, hmb0, hmbB, hUbar, Ebar', hτb, hvisb⟩ :=
    hI Dq (quotientFinWeight w' {i | s + 1 ≤ w' i})
      (fun j => topQuotientModel_basis_layers (FH D.filtration W) b' w' hl Γ' N' hN' hin hout j)
      (chain K 5 t) (PiMap D.filtration W Sp.Φ) S T₀ a' ℓ' (r * r₁) Fbar N hypq
      ((Real.exp_le_exp.mpr hu6).trans (hSj 6 (by norm_num)))
      ((Real.exp_le_exp.mpr hu6).trans (hTj 6 (by norm_num)))
  have hvis_pos : 0 < Ebar'.visible Dq.basis (sides S T₀) :=
    lt_of_lt_of_le (inv_pos.mpr (Real.exp_pos _)) hvisb
  have hne : Nonempty (Fin (Fintype.card {i : Fin d₁ // ¬ s + 1 ≤ w' i})) :=
    nonempty_of_visible_pos Dq.basis _ Ebar' hvis_pos
  have hbc3 : BasisControlled D.basis (chain K 3 t) :=
    ⟨by rw [Fintype.card_fin]; exact hg3.1, fun i j k => hg3.2.2.1 i j k⟩
  have hPC := hpic D.filtration W D.basis Dq.basis (chain K 3 t) ht3 hbc3 hne d₁ b' w' hl
    (W67A.quotIdx s w')
    (fun k => W67A.quotBasis_apply D.filtration W b' w' hl Γ' N' hN' hin hout k)
    (fun i hi => (W67A.mem_range_quotIdx s w' i).mpr (by omega))
    (fun i j => (hbh i j).trans hu3)
  -- the lift
  have ht6 : 2 ≤ chain K 6 t := ht.trans (hcm 0 6 (by norm_num))
  have hg6 : D.GeometryComplexityLE (chain K 6 t) := hg0.mono D (hcm 0 6 (by norm_num))
  have hgq6 : Dq.GeometryComplexityLE (chain K 6 t) := hgq.mono Dq (hcm 3 6 (by norm_num))
  have hbc6 : BasisControlled D.basis (chain K 6 t) :=
    ⟨by rw [Fintype.card_fin]; exact hg6.1, fun i j k => hg6.2.2.1 i j k⟩
  have hbcq6 : BasisControlled Dq.basis (chain K 6 t) :=
    ⟨by rw [Fintype.card_fin]; exact hgq6.1, fun i j k => hgq6.2.2.1 i j k⟩
  have hPC6 : PiControlled D.filtration W D.basis Dq.basis (chain K 6 t) :=
    piControlled_mono _ _ _ _ hPC
      ((hcb C₆ 3 (by omega) (by omega)).trans (hcm 4 6 (by norm_num)))
  have hVh6 : (Vsub D.filtration W).HeightLE D.basis (chain K 6 t) :=
    heightLE_mono hVh (hvb.trans (hcm 3 6 (by norm_num)))
  have hu7 : (chain K 6 t + C₇) ^ C₇ ≤ chain K 7 t := hcb C₇ 6 (by omega) (by omega)
  have hsides : ∀ i, Real.exp ((chain K 6 t + C₇) ^ C₇) ≤ sides S T₀ i := by
    intro i
    have h1 : Real.exp ((chain K 6 t + C₇) ^ C₇) ≤ Real.exp (chain K 7 t) := Real.exp_le_exp.mpr hu7
    fin_cases i
    · exact h1.trans (hSj 7 le_rfl)
    · exact h1.trans (hTj 7 le_rfl)
    · exact h1.trans (hTj 7 le_rfl)
  have hB26 : Real.exp ((chain K 1 t + C₂) ^ C₂) ≤ Real.exp (chain K 6 t) :=
    Real.exp_le_exp.mpr (hu2.trans (hcm 2 6 (by norm_num)))
  have hB56 : Real.exp ((chain K 5 t + CI) ^ CI) ≤ Real.exp (chain K 6 t) := Real.exp_le_exp.mpr hu6
  obtain ⟨m', Sp', E'', hm'0, hm'B, hU', hτ', hvis'⟩ :=
    hlift D.filtration W D.basis Dq.basis (chain K 6 t) ht6 hbc6 hbcq6 hPC6 hVh6 (sides S T₀) hsides q m
      (relax Sp hApos hB26) (hmB.trans hB26) hτ (Ubar)
      (by rw [Real.log_exp] at hUbar; exact heightLE_mono hUbar hu6) mb (relax Sb hApos hB56)
      Ebar' (hmbB.trans hB56) hτb ((inv_anti₀ (Real.exp_pos _) hB56).trans hvisb)
  have hconcl : MotionConcl D (Real.exp ((chain K 6 t + C₇) ^ C₇)) q S T₀ :=
    ⟨m', MGSub.pullbackPi D.filtration W Ubar, Sp', hm'0, hm'B, by rw [Real.log_exp]; exact hU', E'',
      hτ', hvis'⟩
  exact motionConcl_mono D hS0 hT0 (Real.exp_pos _)
    (Real.exp_le_exp.mpr (hu7.trans hfin)) hconcl

end W70A

end MultilinearJumps.Nilseq

end
