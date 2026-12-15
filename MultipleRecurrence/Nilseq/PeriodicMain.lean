module

public import MultipleRecurrence.Nilseq.PeriodicBasis

/-!
# Periodic lattice: the common lattice of `H₁` (`motion_periodic_lattice`)

Assembly of the controlled `H₁` basis, the comap model with a conjugation-stable sublattice, and the
periodicity of the rational orbit `R`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

universe u

namespace MultilinearJumps.Nilseq

namespace W66B

section
variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}

/-- the polynomial orbit of an `AMap` -/
noncomputable def orb (g : AMap F) : F.realification.PolynomialOrbit (fun _ : Var => 1) :=
  F.realification.polynomialOrbitOfLog g.log
    ((F.realification.mem_adaptedSubmodule _ _).mp g.coord.property)

theorem realVal_eq (g : AMap F) (x : Var → ℤ) :
    F.adaptedPolynomialRealValueHom (fun _ : Var => 1) (fun i => (x i : ℝ)) g =
      F.realification.polynomialOrbitEval (fun _ : Var => 1) x (orb g) := by
  apply NilpotentLieBCHGroup.ext
  change eval₂ (fun i => (x i : ℝ)) g.log = eval (fun i => (x i : ℚ)) g.log
  simpa only [map_intCast] using (eval₂_algebraMap (S := ℝ) (fun i => (x i : ℚ)) g.log)

theorem coefGrid_of_isRational {ι : Type*} [Fintype ι] {b : Module.Basis ι ℚ L} {m : ℕ}
    {g : AMap F} (h : g.IsRational b m) :
    CoefficientGrid (b.baseChange ℝ) m g.log := by
  rintro α
  obtain ⟨a, ha⟩ := h.2
  exact ⟨fun i => a (α, i), funext (fun i => congrFun ha (α, i))⟩

end

section
variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)

open NilpotentLieFiltration in
theorem stage1 (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (w : Fin d → ℕ)
    (hw : AdaptedBasis D w) (p : ℝ) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∃ v : Fin d → D.filtration.AssociatedGraded, Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        ∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hw).repr (v i) j) ≤ p) :
    ∃ (B : ℕ), 1 ≤ B ∧ (B : ℝ) ≤ Real.exp ((p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 9) ∧
      ∃ (d₁ : ℕ) (b' : Module.Basis (Fin d₁) ℚ (H1 D.filtration W)) (w' : Fin d₁ → ℕ),
        (∀ j, (FH D.filtration W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i})) ∧
        ∀ i k, RationalHeightLE (D.basis.repr (b' i).1 k) B := by
  obtain ⟨v, hspan, hh⟩ := hv
  have hp1 : 0 ≤ p + 1 := by linarith
  obtain ⟨B, hB1, hBb, he⟩ := D.filtration.exists_uniform_refiltration_layer_bases D.basis w hw W v hspan
    (H := ⌈Real.exp p⌉₊) (one_le_ceil_exp p)
    (fun i k => rationalHeightLE_ceil_exp (hh i k)) (p := p + 1) hp1
    (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith))
    (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith))
    (ceil_exp_le_exp_add_one hp)
  obtain ⟨d₁, b', w', hl, hb'⟩ := W66B.H1_basis D.filtration W D.basis he
  exact ⟨B, hB1, hBb, d₁, b', w', hl, hb'⟩

end

section
variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)

open NilpotentLieFiltration in
theorem stage2 : ∃ c : ℕ, 2 ≤ c ∧
    ∀ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (p q₁ : ℝ), 0 ≤ p →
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
  intro W p q₁ hp hD hq₁ B hB1 hBq d₁ b' w' hl hb' m hm hmp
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

end

end W66B

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)

/-- `NS/cert:motion#periodic-lattice`.  The graded subalgebra `W` is assumed to be spanned by vectors of
log-height `≤ p` in the associated-graded basis: the height of `W` enters the complexity of the `H₁` model. -/
theorem motion_periodic_lattice : ∃ C : ℕ, 2 ≤ C ∧
    ∀ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (w : Fin d → ℕ) (hw : AdaptedBasis D w)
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
  obtain ⟨c, hc2, hst⟩ := W66B.stage2 D
  obtain ⟨c', hc'2, hper⟩ := RationalFilteredNilmanifold.exists_native_orbit_rational_period.{0, u_1} (s + 1)
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ := (X + 1 + (X + 1 + 2) ^ 7 + 2) ^ 9
  let P5 : Polynomial ℕ := ((Q + 2) ^ 11 + Polynomial.C c) ^ c
  let P6 : Polynomial ℕ := (X + 3 + Polynomial.C c') ^ c'
  obtain ⟨C, hC, hbud⟩ := exists_natPolynomial_eval_budget (Q + P5 + P6)
  refine ⟨C, hC, ?_⟩
  intro W w hw p hp hD _ hv R m _ hm hmp hRrat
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
  obtain ⟨Γ', N, hN, hin, hout, hgeom, hconj⟩ := hst W p _ hp hD hq1 B hB1 hBb d₁ b' w' hl hb' m hm hmp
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

end

end MultilinearJumps.Nilseq

end
