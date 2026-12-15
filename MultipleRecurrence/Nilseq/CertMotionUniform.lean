module

public import MultipleRecurrence.Nilseq.CertMotionBasic
public import MultipleRecurrence.Nilseq.QuotObsMain
public import MultipleRecurrence.Nilseq.PeriodicMain

/-! # Property N4 layer: uniform forms of the periodic-lattice and quotient-observation steps

`motion_periodic_lattice` and `motion_quotient_observations'` are stated with the nilmanifold `D`
before the constant `C`; for the induction of `cert_motion` the constant must be uniform in `D`.
The proofs of the originals use constants that depend only on `s`; we repeat them here with the
quantifiers in the uniform order.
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

open NilpotentLieFiltration in
theorem stage2U (s : ℕ) : ∃ c : ℕ, 2 ≤ c ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (p q₁ : ℝ), 0 ≤ p →
      D.GeometryComplexityLE p → p + 3 ≤ q₁ →
      ∀ (B : ℕ), 1 ≤ B → (B : ℝ) ≤ Real.exp q₁ →
      ∀ (d₁ : ℕ) (b' : Module.Basis (Fin d₁) ℚ (H1 D.filtration W)) (w' : Fin d₁ → ℕ)
        (hl : ∀ j, (FH D.filtration W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i})),
        (∀ i k, RationalHeightLE (D.basis.repr (b' i).1 k) B) →
        ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp p →
        ∃ (Γ' : Subgroup (FH D.filtration W).Group) (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b' Γ')
          (hout : bchSubgroupCoordinates b' Γ' ⊆ denominatorGrid N),
          ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N hN hin hout).GeometryComplexityLE
            (((q₁ + 2) ^ 11 + c) ^ c) ∧
          ∀ r : D.RealGroup, (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m →
            ∀ x ∈ (Γ'.map (H1incl D.filtration W)).map NilpotentLieBCHGroup.realificationHom,
              r⁻¹ * x * r ∈ D.realLattice := by
  obtain ⟨c, hc2, hcover⟩ := RationalFilteredNilmanifold.exists_uniform_conjugated_source_cover.{u, u} (s + 1)
  refine ⟨c, hc2, ?_⟩
  intro L _ _ d _ _ _ _ D W p q₁ hp hD hq₁ B hB1 hBq d₁ b' w' hl hb' m hm hmp
  classical
  have hq0 : 0 ≤ q₁ := by linarith
  let φ := (H1 D.filtration W).incl
  have hφ : Function.Injective φ := by
    intro x y hxy
    exact Subtype.ext hxy
  let H : ℕ := max B ⌈Real.exp p⌉₊
  have hH1 : 1 ≤ H := le_max_of_le_left hB1
  have hHq : (H : ℝ) ≤ Real.exp q₁ := by
    rw [Nat.cast_max]
    refine max_le hBq ?_
    exact (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr (by linarith))
  have hd1 : d₁ ≤ d := D.embedding_basis_card_le b' φ hφ
  have hdp : (d : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hD.1
  have hmat : ∀ i j, RationalHeightLE (LinearMap.toMatrix b' D.basis φ.toLinearMap i j) H := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact (hb' j i).mono (le_max_left _ _)
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => (rationalHeightLE_ceil_exp (hD.2.2.1 i j k)).mono (le_max_right _ _)
  have hdq : (Fintype.card (Fin d) : ℝ) ≤ q₁ := by simp only [Fintype.card_fin]; linarith
  have hd1q : (Fintype.card (Fin d₁) : ℝ) ≤ q₁ := by
    simp only [Fintype.card_fin]; exact_mod_cast (Nat.cast_le.mpr hd1).trans (hdp.trans (by linarith))
  obtain ⟨N₀, hN₀, hN₀b, hin₀, hout₀⟩ := exists_bchSubgroup_comap_grid_of_steps
    (hM := (FH D.filtration W).lowerCentralSeries_eq_bot) b' D.basis φ hφ D.lattice hH1 D.grid_pos hmat
    D.inner_grid D.outer_grid hq0 hdq hd1q hHq (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
  obtain ⟨_, _, _, hbracket⟩ := exists_bounded_lie_embedding_retraction b' D.basis φ hφ hH1 hc hmat
  have hbudget := rationalLieStructureHeight_inverse_budget d d₁ H hq0 (by linarith) (by simpa only [Fintype.card_fin] using hd1q) hHq
  have hq4 : q₁ ≤ (q₁ + 2) ^ 11 := by
    have : 1 ≤ q₁ + 2 := by linarith
    calc q₁ ≤ q₁ + 2 := by linarith
      _ = (q₁ + 2) ^ 1 := (pow_one _).symm
      _ ≤ (q₁ + 2) ^ 11 := pow_le_pow_right₀ this (by norm_num)
  have hq9 : (q₁ + 2) ^ 9 ≤ (q₁ + 2) ^ 11 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hE0 : ((FH D.filtration W).ofAdaptedBasis b' w' hl (D.lattice.comap (NilpotentLieBCHGroup.mapOfSteps (hL := (FH D.filtration W).lowerCentralSeries_eq_bot) φ)) N₀ hN₀ hin₀ hout₀).GeometryComplexityLE
      ((q₁ + 2) ^ 11) := by
    refine NilpotentLieFiltration.ofAdaptedBasis_geometry (FH D.filtration W) b' w' hl _ N₀ hN₀ hin₀ hout₀
      (by positivity) ?_ ?_ ?_
    · simp only [Fintype.card_fin] at hd1q; linarith
    · exact hN₀b.trans (Real.exp_le_exp.mpr hq9)
    · intro i j k
      refine rationalLogHeight_le_of_height (hbracket i j k) ?_
      simpa only [Fintype.card_fin] using hbudget
  set E0 := (FH D.filtration W).ofAdaptedBasis b' w' hl
    (D.lattice.comap (NilpotentLieBCHGroup.mapOfSteps (hL := (FH D.filtration W).lowerCentralSeries_eq_bot) φ))
    N₀ hN₀ hin₀ hout₀ with hE0def
  have hp4 : p ≤ (q₁ + 2) ^ 11 := by linarith
  obtain ⟨Λ, hΛconj, _, _, _, _, _, N, hN, hin, hout, hgeom⟩ := hcover E0 D φ ((q₁ + 2) ^ 11)
    (by positivity) hE0 (hD.mono D hp4)
    (fun i j => rationalLogHeight_le_of_height (hb' j i) (hBq.trans (Real.exp_le_exp.mpr hq4))) m hm
    (hmp.trans (Real.exp_le_exp.mpr hp4))
  refine ⟨Λ, N, hN, hin, hout, ?_, ?_⟩
  · refine NilpotentLieFiltration.ofAdaptedBasis_geometry (FH D.filtration W) b' w' hl Λ N hN hin hout
      (by positivity) ?_ hgeom.2.1 hgeom.2.2.1
    simpa only [Fintype.card_fin] using hgeom.1
  · intro r hr x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hy
    have := RationalFilteredNilmanifold.real_conjugationPullback_property E0 D φ m hm Λ hΛconj r hr
      (NilpotentLieBCHGroup.realificationHom γ)
      (Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩)
    rw [NilpotentLieBCHGroup.realificationMap_realificationHom] at this
    exact this


open NilpotentLieFiltration in
theorem periodicU (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (w : Fin d → ℕ) (hw : AdaptedBasis D w)
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hw) w W.toSubmodule →
      (∃ v : Fin d → D.filtration.AssociatedGraded, Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        ∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hw).repr (v i) j) ≤ p) →
      ∀ (R : AMap D.filtration) (m : ℕ), R.Normalized → 0 < m → (m : ℝ) ≤ Real.exp p →
      R.IsRational D.basis m →
      ∃ (r₁ : ℕ) (d₁ : ℕ) (b' : Module.Basis (Fin d₁) ℚ (H1 D.filtration W)) (w' : Fin d₁ → ℕ)
        (hl : ∀ j, (FH D.filtration W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i}))
        (Γ' : Subgroup (FH D.filtration W).Group) (N : ℕ) (hN : 0 < N)
        (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b' Γ')
        (hout : bchSubgroupCoordinates b' Γ' ⊆ denominatorGrid N),
        0 < r₁ ∧ (r₁ : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (∀ i j, rationalLogHeight (D.basis.repr (b' i).1 j) ≤ (p + C) ^ C) ∧
        ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N hN hin hout).GeometryComplexityLE ((p + C) ^ C) ∧
        (∀ v v' : Var → ℤ, (∀ i, (r₁ : ℤ) ∣ v' i - v i) → R.point D v' = R.point D v) ∧
        (∀ v : Var → ℤ, ∀ x ∈ (Γ'.map (H1incl D.filtration W)).map NilpotentLieBCHGroup.realificationHom,
            (R.val D v)⁻¹ * x * R.val D v ∈ D.realLattice) := by
  obtain ⟨c, hc2, hst⟩ := stage2U.{u} s
  obtain ⟨c', hc'2, hper⟩ := RationalFilteredNilmanifold.exists_native_orbit_rational_period.{0, u} (s + 1)
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (X + 1 + (X + 1 + 2) ^ 7 + 2) ^ 9
  let P5 : Polynomial ℕ := ((Q + 2) ^ 11 + Polynomial.C c) ^ c
  let P6 : Polynomial ℕ := (X + 3 + Polynomial.C c') ^ c'
  obtain ⟨C, hC, hbud⟩ := exists_natPolynomial_eval_budget (Q + P5 + P6)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D W w hw p hp hD _ hv R m _ hm hmp hRrat
  have hsum : (p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 9 +
      ((((p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 9 + 2) ^ 11 + (c : ℝ)) ^ c) +
      (p + 3 + (c' : ℝ)) ^ c' ≤ (p + C) ^ C := by
    simpa [Q, P5, P6, X, Polynomial.eval₂_pow] using hbud p hp
  have hQ0 : 0 ≤ (p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 9 := by positivity
  have hP50 : 0 ≤ ((((p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 9 + 2) ^ 11 + (c : ℝ)) ^ c) := by positivity
  have hP60 : 0 ≤ (p + 3 + (c' : ℝ)) ^ c' := by positivity
  have hq1 : p + 3 ≤ (p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 9 := by
    have h1 : 1 ≤ p + 1 + (p + 1 + 2) ^ 7 + 2 := by
      have : 0 ≤ (p + 1 + 2) ^ 7 := by positivity
      linarith
    calc p + 3 ≤ p + 1 + (p + 1 + 2) ^ 7 + 2 := by
          have : 0 ≤ (p + 1 + 2) ^ 7 := by positivity
          linarith
      _ = (p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  obtain ⟨B, hB1, hBb, d₁, b', w', hl, hb'⟩ := W66B.stage1 D W w hw p hp hD hv
  obtain ⟨Γ', N, hN, hin, hout, hgeom, hconj⟩ := hst D W p _ hp hD hq1 B hB1 hBb d₁ b' w' hl hb' m hm hmp
  obtain ⟨M, hM, hMb, hMper⟩ := hper D (fun _ : Var => 1) (fun _ => one_pos) (p + 3) (by linarith)
    (hD.mono D (by linarith)) (by simp; linarith) m hm (hmp.trans (Real.exp_le_exp.mpr (by linarith)))
  set q₁ : ℝ := (p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 9 with hq₁
  set P5v : ℝ := ((q₁ + 2) ^ 11 + (c : ℝ)) ^ c with hP5v
  set P6v : ℝ := (p + 3 + (c' : ℝ)) ^ c' with hP6v
  clear_value q₁ P5v P6v
  refine ⟨M, d₁, b', w', hl, Γ', N, hN, hin, hout, hM, ?_, ?_, ?_, ?_, ?_⟩
  · exact hMb.trans (Real.exp_le_exp.mpr (by linarith))
  · intro i j
    exact (rationalLogHeight_le_of_height (hb' i j) hBb).trans (by linarith)
  · exact hgeom.mono _ (by linarith)
  · intro v v' hvv'
    exact (hMper (W66B.orb R) (W66B.coefGrid_of_isRational hRrat) v' v hvv').1
  · intro v x hx
    refine hconj _ ?_ x hx
    have := NilpotentLieFiltration.polynomialRationalGrid_value D.filtration D.basis (fun _ : Var => 1) m R
      hRrat.2 v
    rw [W66B.realVal_eq] at this
    exact this


set_option linter.unusedVariables false in
theorem quotObsU (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (w : Fin d → ℕ) (hw : AdaptedBasis D w)
      [TopologicalSpace (ℝ ⊗[ℚ] (Hq D.filtration W))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Hq D.filtration W))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Hq D.filtration W))] [T2Space (ℝ ⊗[ℚ] (Hq D.filtration W))]
      (t : ℝ), 2 ≤ t → D.GeometryComplexityLE t →
      ∀ (q : AMap D.filtration) (S T₀ : ℕ) (a' : ℤ) (ℓ' r : ℕ) (ω₀ : Var → ZMod r) (η : L →ₗ[ℚ] ℚ)
        (Fχ : D.Space → ℂ) (ρ : ℝ) (N : Fin 2 → Fin 2 → ℕ) (m : ℕ)
        (Sp : Splitting D.basis (sides S T₀) (Real.exp t) m (Vsub D.filtration W) q),
        -- size hypotheses: residue proportions `r⁻³ (1 + O(r / min(ℓ', T₀)))`
        1 ≤ r → (r : ℝ) ≤ Real.exp t → (∀ b i, T₀ ≤ N b i ∧ N b i ≤ 2 * T₀) →
        0 ≤ a' → a' + ℓ' ≤ S → Real.exp (-3 * t) / 200 * S ≤ ℓ' →
        Real.exp ((t + C) ^ C) ≤ T₀ → Real.exp ((t + C) ^ C) ≤ S →
        Sp.E.IsTau D.basis (Vsub D.filtration W) Sp.E →
        (∀ α, deg α = s + 1 → ∀ x ∈ (Vsub D.filtration W).U α, η x = 0) →
        (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
          Fχ (z • x) = CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x) →
        ObsRegular D (Real.exp t) (fun _ => Fχ) → Real.exp (-t) ≤ ρ →
        Real.exp ((t + C) ^ C) * Sp.E.visible D.basis (sides S T₀) ≤ ρ / 8 →
        ρ ≤ ‖condMean r ω₀ Fχ q (motionBox a' ℓ' (N 0)) - condMean r ω₀ Fχ q (motionBox a' ℓ' (N 1))‖ →
        ∀ (r₁ d₁ : ℕ), 0 < r₁ → (r₁ : ℝ) ≤ Real.exp t →
          ∀ (b' : Module.Basis (Fin d₁) ℚ (H1 D.filtration W)) (w' : Fin d₁ → ℕ)
          (hl : ∀ j, (FH D.filtration W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i}))
          (Γ' : Subgroup (FH D.filtration W).Group) (N' : ℕ) (hN' : 0 < N')
          (hin : scaledIntegerGrid N' ⊆ bchSubgroupCoordinates b' Γ')
          (hout : bchSubgroupCoordinates b' Γ' ⊆ denominatorGrid N'),
        (((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).GeometryComplexityLE t) →
        (∀ i k, rationalLogHeight (D.basis.repr (b' i).1 k) ≤ t) →
        (∀ v v' : Var → ℤ, (∀ i, (r₁ : ℤ) ∣ v' i - v i) → Sp.R.point D v' = Sp.R.point D v) →
        (∀ v : Var → ℤ, ∀ x ∈ (Γ'.map (H1incl D.filtration W)).map NilpotentLieBCHGroup.realificationHom,
            (Sp.R.val D v)⁻¹ * x * Sp.R.val D v ∈ D.realLattice) →
        ∃ Fbar : (Var → ZMod (r * r₁)) → ℝ →
            ((FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout).Space → ℂ,
          (∀ ω, ObsRegular ((FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout)
              (Real.exp ((t + C) ^ C)) (Fbar ω)) ∧
          (∀ v : Var → ℤ,
            Fbar (fun i => (v i : ZMod (r * r₁))) ((v 0 : ℝ) / S)
              ((PiMap D.filtration W Sp.Φ).point
                ((FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout) v) =
            if (fun i => (v i : ZMod r)) = ω₀ then
              Fχ ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v) else 0) ∧
          ρ / (4 * (r : ℝ) ^ 3) ≤
            ‖(𝔼 v ∈ motionBox a' ℓ' (N 0), probe
                ((FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout) (r * r₁) S Fbar
                (PiMap D.filtration W Sp.Φ) v) -
              𝔼 v ∈ motionBox a' ℓ' (N 1), probe
                ((FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout) (r * r₁) S Fbar
                (PiMap D.filtration W Sp.Φ) v‖ := by
  obtain ⟨C₁, hC₁, hobs⟩ := W67A.fbar_regular.{u} s
  obtain ⟨C₂, hC₂, hmean⟩ := W67A.mean_main.{u} s
  refine ⟨C₁ + C₂, by omega, ?_⟩
  intro L _ _ d _ _ _ _ D W w hw _ _ _ _ t ht hD q S T₀ a' ℓ' r ω₀ η Fχ ρ N m Sp hr hrt hN ha' haS hℓ' hT hS hTau hη hχ hreg
    hρ hvis hdiff r₁ d₁ hr₁ hr₁t b' w' hl Γ' N' hN' hin hout hNgeom hb hper hLat
  have ht0 : 0 ≤ t := by linarith
  have hC1C : (t + C₁) ^ C₁ ≤ (t + ((C₁ + C₂ : ℕ) : ℝ)) ^ (C₁ + C₂) := by
    have := W67A.pow_budget_mono ht0 (C₁ := C₁) (C := C₁ + C₂) (by omega) (by omega)
    simpa using this
  have hC2C : (t + C₂) ^ C₂ ≤ (t + ((C₁ + C₂ : ℕ) : ℝ)) ^ (C₁ + C₂) := by
    have := W67A.pow_budget_mono ht0 (C₁ := C₂) (C := C₁ + C₂) (by omega) (by omega)
    simpa using this
  have hS1r : (1 : ℝ) ≤ S := (Real.one_le_exp (by positivity)).trans hS
  have hS1 : 1 ≤ S := by exact_mod_cast hS1r
  have hSpos : 0 < S := by omega
  have hlat : ∀ ω : Var → ZMod (r * r₁), ∀ γ ∈ (W67A.Nh D W b' w' hl Γ' N' hN' hin hout).realLattice,
      (W67A.gam D Sp.R r r₁ ω)⁻¹ * W67A.iota D W b' w' hl Γ' N' hN' hin hout γ * W67A.gam D Sp.R r r₁ ω ∈
        D.realLattice := fun ω γ hγ =>
    hLat _ _ (W67A.iota_lattice D W b' w' hl Γ' N' hN' hin hout hγ)
  have hΦ : Sp.Φ.InExp (Vsub D.filtration W) := Sp.mid
  refine ⟨fun ω u => W67A.Fb D W b' w' hl Γ' N' hN' hin hout Sp.E Sp.R S r r₁ ω₀ Fχ hlat ω u, ?_, ?_, ?_⟩
  · intro ω
    exact W67A.obsRegular_mono _ (Real.exp_le_exp.mpr hC1C)
      (hobs D W t ht hD Sp.E Sp.R S T₀ hS1 Sp.slow r r₁ ω₀ η Fχ hη hχ hreg b' w' hl Γ' N' hN' hin hout
        hNgeom hb hlat ω)
  · intro v
    exact W67A.fb_point D W b' w' hl Γ' N' hN' hin hout Sp.E Sp.Φ Sp.R hΦ S r r₁ hSpos hr hr₁ ω₀ Fχ hlat
      η hη hχ hper v
  · refine hmean D t ht hD q S T₀ a' ℓ' r ω₀ Fχ ρ N m (Vsub D.filtration W) Sp
      (fun v => probe ((FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout) (r * r₁) S
        (fun ω u => W67A.Fb D W b' w' hl Γ' N' hN' hin hout Sp.E Sp.R S r r₁ ω₀ Fχ hlat ω u)
        (PiMap D.filtration W Sp.Φ) v) hr hrt hN ha' haS hℓ'
      ((Real.exp_le_exp.mpr hC2C).trans hT) ((Real.exp_le_exp.mpr hC2C).trans hS) hreg hρ
      (le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hC2C)
        (ClosureAux.visible_nonneg D.basis (sides S T₀) Sp.E)) hvis) hdiff ?_
    intro v
    exact W67A.fb_point D W b' w' hl Γ' N' hN' hin hout Sp.E Sp.Φ Sp.R hΦ S r r₁ hSpos hr hr₁ ω₀ Fχ hlat
      η hη hχ hper v


end W70A

end MultilinearJumps.Nilseq

end
