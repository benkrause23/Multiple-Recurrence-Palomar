module

public import MultipleRecurrence.Nilseq.QuotObsPoint
public import MultipleRecurrence.Nilseq.QuotObsTime

/-! # Property N4 layer: the quotient observations `F̄_ω`

`F̄_ω(u, π(z)πΛ) = 1_{ω ≡ ω₀ (r)} F_χ(E₀(u) z γ_ω Γ)` is defined by descent (`Fb`) of the frozen
observable `Tfun` on the `H₁` nilmanifold along the reduction `H₁ → H₁/H_s`.  `fbar_regular` shows
that `u ↦ F̄_ω(u, ·)` is one-bounded and jointly Lipschitz with a controlled constant
(`desc_exists`, `a0_dist_exists`, `a0_left_lip_exists`), and `fb_point` is the pointwise orbit
equation. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators NNReal

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

universe u

namespace MultilinearJumps.Nilseq
namespace W67A

open OAI.Erdos3.NilpotentLieBCHGroup OAI.Erdos3.RationalFilteredNilmanifold

section Obs
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
  (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
  [TopologicalSpace (ℝ ⊗[ℚ] (Hq D.filtration W))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Hq D.filtration W))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Hq D.filtration W))] [T2Space (ℝ ⊗[ℚ] (Hq D.filtration W))]
  {d₁ : ℕ} (b' : Module.Basis (Fin d₁) ℚ (H1 D.filtration W)) (w' : Fin d₁ → ℕ)
  (hl : ∀ j, (FH D.filtration W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i}))
  (Γ' : Subgroup (FH D.filtration W).Group) (N' : ℕ) (hN' : 0 < N')
  (hin : scaledIntegerGrid N' ⊆ bchSubgroupCoordinates b' Γ')
  (hout : bchSubgroupCoordinates b' Γ' ⊆ denominatorGrid N')

theorem iota_lattice
    {γ : ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).RealGroup}
    (hγ : γ ∈ ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).realLattice) :
    iota D W b' w' hl Γ' N' hN' hin hout γ ∈
      (Γ'.map (H1incl D.filtration W)).map NilpotentLieBCHGroup.realificationHom := by
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
  refine Subgroup.mem_map.mpr ⟨H1incl D.filtration W g, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
  exact (realificationMap_realificationHom_ofSteps _ g).symm


/-- the `H₁` nilmanifold -/
noncomputable abbrev Nh : RationalFilteredNilmanifold (H1 D.filtration W) (s + 1) d₁ :=
  (FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout

/-- the quotient nilmanifold `H₁ / H_s` -/
noncomputable abbrev Qh : RationalFilteredNilmanifold (Hq D.filtration W) s
    (Fintype.card {i : Fin d₁ // ¬ s + 1 ≤ w' i}) :=
  (FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout

/-- the residue condition `ω ≡ ω₀ (mod r)` -/
def Rcond (r r₁ : ℕ) (ω₀ : Var → ZMod r) (ω : Var → ZMod (r * r₁)) : Prop :=
  (fun i => ZMod.castHom (dvd_mul_right r r₁) (ZMod r) (ω i)) = ω₀

open Classical in
/-- `1_{ω ≡ ω₀ (r)} F_χ` -/
noncomputable def psi (r r₁ : ℕ) (ω₀ : Var → ZMod r) (Fχ : D.Space → ℂ) (ω : Var → ZMod (r * r₁)) :
    D.Space → ℂ := fun x => if Rcond r r₁ ω₀ ω then Fχ x else 0

/-- the frozen right factor `γ_ω = R(v_ω)` -/
noncomputable def gam (R : AMap D.filtration) (r r₁ : ℕ) (ω : Var → ZMod (r * r₁)) : D.RealGroup :=
  R.val D (fun i => ((ω i).val : ℤ))

/-- the frozen observable on the `H₁` nilmanifold, for the time `u` -/
noncomputable def Tfun (E R : AMap D.filtration) (S r r₁ : ℕ) (ω₀ : Var → ZMod r) (Fχ : D.Space → ℂ)
    (hlat : ∀ ω : Var → ZMod (r * r₁), ∀ γ ∈ (Nh D W b' w' hl Γ' N' hN' hin hout).realLattice,
      (gam D R r r₁ ω)⁻¹ * iota D W b' w' hl Γ' N' hN' hin hout γ * gam D R r r₁ ω ∈ D.realLattice)
    (ω : Var → ZMod (r * r₁)) (u : ℝ) : (Nh D W b' w' hl Γ' N' hN' hin hout).Space → ℂ :=
  psi D r r₁ ω₀ Fχ ω ∘ frozenCosetMap (Nh D W b' w' hl Γ' N' hN' hin hout).realLattice D.realLattice
    (iota D W b' w' hl Γ' N' hN' hin hout) (a0 D E S u) (gam D R r r₁ ω) (hlat ω)

theorem Tfun_apply (E R : AMap D.filtration) (S r r₁ : ℕ) (ω₀ : Var → ZMod r) (Fχ : D.Space → ℂ)
    (hlat : ∀ ω : Var → ZMod (r * r₁), ∀ γ ∈ (Nh D W b' w' hl Γ' N' hN' hin hout).realLattice,
      (gam D R r r₁ ω)⁻¹ * iota D W b' w' hl Γ' N' hN' hin hout γ * gam D R r r₁ ω ∈ D.realLattice)
    (ω : Var → ZMod (r * r₁)) (u : ℝ) (g : (Nh D W b' w' hl Γ' N' hN' hin hout).RealGroup) :
    Tfun D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u (QuotientGroup.mk g) =
      psi D r r₁ ω₀ Fχ ω (QuotientGroup.mk (a0 D E S u * iota D W b' w' hl Γ' N' hN' hin hout g *
        gam D R r r₁ ω)) := rfl

/-- the quotient observation `F̄_ω(u, ·)` : descent of the frozen observable -/
noncomputable def Fb (E R : AMap D.filtration) (S r r₁ : ℕ) (ω₀ : Var → ZMod r) (Fχ : D.Space → ℂ)
    (hlat : ∀ ω : Var → ZMod (r * r₁), ∀ γ ∈ (Nh D W b' w' hl Γ' N' hN' hin hout).realLattice,
      (gam D R r r₁ ω)⁻¹ * iota D W b' w' hl Γ' N' hN' hin hout γ * gam D R r r₁ ω ∈ D.realLattice)
    (ω : Var → ZMod (r * r₁)) (u : ℝ) : (Qh D W b' w' hl Γ' N' hN' hin hout).Space → ℂ :=
  descFun (N := Nh D W b' w' hl Γ' N' hN' hin hout) (Q := Qh D W b' w' hl Γ' N' hN' hin hout)
    (Tfun D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u)

theorem Tfun_kerInv (E R : AMap D.filtration) (S r r₁ : ℕ) (ω₀ : Var → ZMod r) (Fχ : D.Space → ℂ)
    (η : L →ₗ[ℚ] ℚ) (hη : ∀ α, deg α = s + 1 → ∀ x ∈ (Vsub D.filtration W).U α, η x = 0)
    (hχ : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      Fχ (z • x) = CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x)
    (hlat : ∀ ω : Var → ZMod (r * r₁), ∀ γ ∈ (Nh D W b' w' hl Γ' N' hN' hin hout).realLattice,
      (gam D R r r₁ ω)⁻¹ * iota D W b' w' hl Γ' N' hN' hin hout γ * gam D R r r₁ ω ∈ D.realLattice)
    (ω : Var → ZMod (r * r₁)) (u : ℝ) :
    KerInv (N := Nh D W b' w' hl Γ' N' hN' hin hout) (Q := Qh D W b' w' hl Γ' N' hN' hin hout)
      (Tfun D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u) := by
  intro k hk x
  have hk' : k ∈ (Nh D W b' w' hl Γ' N' hN' hin hout).filtration.realification.subgroup (s + 1) := by
    apply (realification_mkQ_eq_zero_iff
      ((Nh D W b' w' hl Γ' N' hN' hin hout).filtration.layerIdeal (s + 1)).toSubmodule k.coord).mp
    exact congrArg (fun z : (Qh D W b' w' hl Γ' N' hN' hin hout).RealGroup => z.coord) (MonoidHom.mem_ker.mp hk)
  rw [Tfun_apply, Tfun_apply]
  unfold psi
  split_ifs
  · exact frozen_inv D W b' w' hl Γ' N' hN' hin hout η hη Fχ hχ _ _ hk' x
  · rfl

end Obs

section FrozenDist
variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {s d e : ℕ}

/-- varying the left factor `a` of a frozen coset map moves points by at most `dist a b` -/
theorem frozen_dist_left (N : RationalFilteredNilmanifold M s e) (D : RationalFilteredNilmanifold L s d)
    (φ : M →ₗ⁅ℚ⁆ L) (r a b : D.RealGroup)
    (h : ∀ γ ∈ N.realLattice, r⁻¹ * realificationMap (hnil := N.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) φ γ * r ∈ D.realLattice)
    (x : N.Space) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    letI := D.metricSpace
    dist (frozenCosetMap N.realLattice D.realLattice (realificationMap
      (hnil := N.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot) φ) a r h x)
      (frozenCosetMap N.realLattice D.realLattice (realificationMap
      (hnil := N.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot) φ) b r h x)
      ≤ dist a b := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  exact frozenCosetMap_dist_left N.realLattice D.realLattice D.realLattice_closed_discrete.1 _ r h a b x

end FrozenDist


theorem psi_lip {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d) (r r₁ : ℕ) (ω₀ : Var → ZMod r)
    (Fχ : D.Space → ℂ) (ω : Var → ZMod (r * r₁)) {ℓ : ℝ≥0}
    (hF : letI := D.metricSpace; LipschitzWith ℓ Fχ) :
    letI := D.metricSpace; LipschitzWith ℓ (psi D r r₁ ω₀ Fχ ω) := by
  let := D.metricSpace
  unfold psi
  by_cases h : Rcond r r₁ ω₀ ω
  · simpa [h] using hF
  · simpa [h] using (LipschitzWith.const (0 : ℂ)).weaken (zero_le (a := ℓ))

theorem psi_norm_le {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d) (r r₁ : ℕ) (ω₀ : Var → ZMod r)
    (Fχ : D.Space → ℂ) (ω : Var → ZMod (r * r₁)) (hF : ∀ x, ‖Fχ x‖ ≤ 1) (x : D.Space) :
    ‖psi D r r₁ ω₀ Fχ ω x‖ ≤ 1 := by
  unfold psi
  split_ifs
  · exact hF x
  · simp


theorem fbar_regular (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d)
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
      [TopologicalSpace (ℝ ⊗[ℚ] (Hq D.filtration W))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Hq D.filtration W))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Hq D.filtration W))] [T2Space (ℝ ⊗[ℚ] (Hq D.filtration W))]
      (t : ℝ), 2 ≤ t → D.GeometryComplexityLE t →
      ∀ (E R : AMap D.filtration) (S T₀ : ℕ), 1 ≤ S → E.IsSlow D.basis (sides S T₀) (Real.exp t) →
      ∀ (r r₁ : ℕ) (ω₀ : Var → ZMod r) (η : L →ₗ[ℚ] ℚ) (Fχ : D.Space → ℂ),
      (∀ α, deg α = s + 1 → ∀ x ∈ (Vsub D.filtration W).U α, η x = 0) →
      (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
        Fχ (z • x) = CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x) →
      ObsRegular D (Real.exp t) (fun _ => Fχ) →
      ∀ {d₁ : ℕ} (b' : Module.Basis (Fin d₁) ℚ (H1 D.filtration W)) (w' : Fin d₁ → ℕ)
        (hl : ∀ j, (FH D.filtration W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i}))
        (Γ' : Subgroup (FH D.filtration W).Group) (N' : ℕ) (hN' : 0 < N')
        (hin : scaledIntegerGrid N' ⊆ bchSubgroupCoordinates b' Γ')
        (hout : bchSubgroupCoordinates b' Γ' ⊆ denominatorGrid N'),
      (Nh D W b' w' hl Γ' N' hN' hin hout).GeometryComplexityLE t →
      (∀ i k, rationalLogHeight (D.basis.repr (b' i).1 k) ≤ t) →
      ∀ (hlat : ∀ ω : Var → ZMod (r * r₁), ∀ γ ∈ (Nh D W b' w' hl Γ' N' hN' hin hout).realLattice,
        (gam D R r r₁ ω)⁻¹ * iota D W b' w' hl Γ' N' hN' hin hout γ * gam D R r r₁ ω ∈ D.realLattice)
        (ω : Var → ZMod (r * r₁)),
      ObsRegular (Qh D W b' w' hl Γ' N' hN' hin hout) (Real.exp ((t + C) ^ C))
        (fun u => Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u) := by
  obtain ⟨Cl, hCl, hleft⟩ := a0_left_lip_exists.{u} s
  obtain ⟨Ca, hCa, hdist⟩ := a0_dist_exists.{u} s
  obtain ⟨Cd, hCd, hdesc⟩ := desc_exists.{u, u} s
  let X : Polynomial ℕ := Polynomial.X
  let Pl : Polynomial ℕ := (X + Polynomial.C Cl) ^ Cl
  let P : Polynomial ℕ := (Pl + Polynomial.C Cd) ^ Cd + X + (X + Polynomial.C Ca) ^ Ca + 1
  obtain ⟨C, hC, hbud⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D W _ _ _ _ t ht hD E R S T₀ hS hslow r r₁ ω₀ η Fχ hη hχ hreg d₁ b' w' hl Γ' N' hN'
    hin hout hN hb hlat ω
  have ht0 : 0 ≤ t := by linarith
  set p : ℝ := (t + Cl) ^ Cl with hp
  have hCl1 : (1 : ℝ) ≤ Cl := by exact_mod_cast (by omega : 1 ≤ Cl)
  have htp : t ≤ p := by
    have h1 : t + Cl ≤ (t + Cl) ^ Cl := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t + Cl) (by omega : 1 ≤ Cl)
    linarith
  have hp0 : 0 ≤ p := ht0.trans htp
  let ℓ : ℝ≥0 := Real.toNNReal (Real.exp t)
  have hℓ : (ℓ : ℝ) = Real.exp t := Real.coe_toNNReal _ (Real.exp_pos t).le
  have hFb : ∀ x, ‖Fχ x‖ ≤ 1 := fun x => hreg.1 0 ⟨le_rfl, zero_le_one⟩ x
  have hFlip : letI := D.metricSpace; LipschitzWith ℓ Fχ := by
    let := D.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hreg.2.dist_le_mul (0, x) ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩ (0, y)
      ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩
    simpa [Prod.dist_eq, hℓ, Real.toNNReal_of_nonneg (Real.exp_pos t).le, ℓ] using h
  obtain ⟨A, hA, hALip⟩ := hleft D t ht hD E S T₀ hS hslow
  have hψlip := psi_lip D r r₁ ω₀ Fχ ω hFlip
  have hψb := psi_norm_le D r r₁ ω₀ Fχ ω hFb
  have hN'p : (Nh D W b' w' hl Γ' N' hN' hin hout).GeometryComplexityLE p := hN.mono _ htp
  have hQp : (Qh D W b' w' hl Γ' N' hN' hin hout).GeometryComplexityLE p :=
    (FH D.filtration W).topQuotientModel_geometry b' w' hl Γ' N' hN' hin hout hp0 hN'p
  have hDp : D.GeometryComplexityLE p := hD.mono D htp
  let : TopologicalSpace (ℝ ⊗[ℚ] H1 D.filtration W) := moduleTopology ℝ _
  have : IsTopologicalAddGroup (ℝ ⊗[ℚ] H1 D.filtration W) := IsModuleTopology.isTopologicalAddGroup ℝ _
  have : T2Space (ℝ ⊗[ℚ] H1 D.filtration W) := realification_moduleTopology_t2 b'
  have hφ : ∀ i j, rationalLogHeight (D.basis.repr ((H1 D.filtration W).incl
      ((Nh D W b' w' hl Γ' N' hN' hin hout).basis j)) i) ≤ p := fun i j => (hb j i).trans htp
  have hproj : ∀ i j, rationalLogHeight ((Qh D W b' w' hl Γ' N' hN' hin hout).basis.repr
      (lieQuotientMap ((Nh D W b' w' hl Γ' N' hN' hin hout).filtration.layerIdeal (s + 1))
        ((Nh D W b' w' hl Γ' N' hN' hin hout).basis j)) i) ≤ p := by
    intro i j
    have h := NilpotentLieFiltration.quotientFinBasis_repr_mk b' ((FH D.filtration W).layerIdeal (s + 1))
      {i | s + 1 ≤ w' i} (hl (s + 1)) (b' j) i
    change rationalLogHeight ((NilpotentLieFiltration.quotientFinBasis b' ((FH D.filtration W).layerIdeal (s + 1))
      {i | s + 1 ≤ w' i} (hl (s + 1))).repr (lieQuotientMap ((FH D.filtration W).layerIdeal (s + 1))
        (b' j)) i) ≤ p
    rw [h, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp [rationalLogHeight, hp0]
  have hinv : ∀ u : ℝ, ∀ z ∈ (Nh D W b' w' hl Γ' N' hN' hin hout).filtration.realification.subgroup (s + 1),
      ∀ x : (Nh D W b' w' hl Γ' N' hN' hin hout).RealGroup,
      psi D r r₁ ω₀ Fχ ω (QuotientGroup.mk (a0 D E S u * iota D W b' w' hl Γ' N' hN' hin hout (z * x) *
        gam D R r r₁ ω)) =
      psi D r r₁ ω₀ Fχ ω (QuotientGroup.mk (a0 D E S u * iota D W b' w' hl Γ' N' hN' hin hout x *
        gam D R r r₁ ω)) := by
    intro u z hz x
    unfold psi
    split_ifs
    · exact frozen_inv D W b' w' hl Γ' N' hN' hin hout η hη Fχ hχ _ _ hz x
    · rfl
  let instTQ : TopologicalSpace (ℝ ⊗[ℚ] (H1 D.filtration W ⧸
      (Nh D W b' w' hl Γ' N' hN' hin hout).filtration.layerIdeal (s + 1))) :=
    inferInstanceAs (TopologicalSpace (ℝ ⊗[ℚ] (Hq D.filtration W)))
  let instAQ : IsTopologicalAddGroup (ℝ ⊗[ℚ] (H1 D.filtration W ⧸
      (Nh D W b' w' hl Γ' N' hN' hin hout).filtration.layerIdeal (s + 1))) :=
    inferInstanceAs (IsTopologicalAddGroup (ℝ ⊗[ℚ] (Hq D.filtration W)))
  let instSQ : ContinuousSMul ℝ (ℝ ⊗[ℚ] (H1 D.filtration W ⧸
      (Nh D W b' w' hl Γ' N' hN' hin hout).filtration.layerIdeal (s + 1))) :=
    inferInstanceAs (ContinuousSMul ℝ (ℝ ⊗[ℚ] (Hq D.filtration W)))
  let instT2Q : T2Space (ℝ ⊗[ℚ] (H1 D.filtration W ⧸
      (Nh D W b' w' hl Γ' N' hN' hin hout).filtration.layerIdeal (s + 1))) :=
    inferInstanceAs (T2Space (ℝ ⊗[ℚ] (Hq D.filtration W)))
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + Cd) ^ Cd) ∧
      (letI := (Qh D W b' w' hl Γ' N' hN' hin hout).metricSpace;
       LipschitzWith K (Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u)) ∧
      ∀ y, ‖Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u y‖ ≤ 1 := by
    intro u hu0 hu1
    obtain ⟨f, K, hK, hKlip, hfb, hfeq⟩ := hdesc D (Nh D W b' w' hl Γ' N' hN' hin hout)
      ((H1 D.filtration W).incl) (Qh D W b' w' hl Γ' N' hN' hin hout) rfl hp0 hDp hN'p hQp hφ hproj
      (a0 D E S u) (gam D R r r₁ ω) ℓ A (by rw [hℓ]; exact Real.exp_le_exp.mpr htp)
      hA (hALip u hu0 hu1) (hlat ω) (psi D r r₁ ω₀ Fχ ω) hψlip hψb (hinv u)
    have hfT : Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u = f := by
      funext y
      exact (descFun_unique (hf := fun g => (hfeq g).trans rfl)).symm
    rw [hfT]
    exact ⟨K, hK, hKlip, hfb⟩
  have hbudT := hbud t ht0
  simp only [P, Pl, X, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_one] at hbudT
  push_cast at hbudT
  have hKtot : ∀ K₁ : ℝ≥0, (K₁ : ℝ) ≤ Real.exp ((p + Cd) ^ Cd) →
      (K₁ : ℝ) + ℓ * Real.exp ((t + Ca) ^ Ca) ≤ Real.exp ((t + C) ^ C) := by
    intro K₁ hK₁
    have hx : 0 ≤ (p + Cd) ^ Cd := by positivity
    have hy : 0 ≤ (t + Ca) ^ Ca := by positivity
    have hM : (p + Cd) ^ Cd + t + (t + Ca) ^ Ca + 1 ≤ (t + C) ^ C := by rw [hp]; linarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have e1 : Real.exp ((p + Cd) ^ Cd) ≤ Real.exp ((t + C) ^ C - 1) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : (ℓ : ℝ) * Real.exp ((t + Ca) ^ Ca) ≤ Real.exp ((t + C) ^ C - 1) := by
      rw [hℓ, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc (K₁ : ℝ) + ℓ * Real.exp ((t + Ca) ^ Ca) ≤ Real.exp ((t + C) ^ C - 1) + Real.exp ((t + C) ^ C - 1) :=
          add_le_add (hK₁.trans e1) e2
      _ = 2 * Real.exp ((t + C) ^ C - 1) := by ring
      _ ≤ Real.exp 1 * Real.exp ((t + C) ^ C - 1) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp ((t + C) ^ C) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨fun u hu x => ?_, ?_⟩
  · obtain ⟨K₁, _, _, hb1⟩ := key u hu.1 hu.2
    exact hb1 x
  · let := (Qh D W b' w' hl Γ' N' hN' hin hout).metricSpace
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨u, x⟩ ⟨hu, -⟩ ⟨u', y⟩ ⟨hu', -⟩
    obtain ⟨K₁, hK₁, hlip₁, -⟩ := key u hu.1 hu.2
    obtain ⟨g, rfl⟩ := rho_surjective (Nh D W b' w' hl Γ' N' hN' hin hout)
      (Qh D W b' w' hl Γ' N' hN' hin hout) y
    have hFu : ∀ v : ℝ, Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω v
        (rho (Nh D W b' w' hl Γ' N' hN' hin hout) (Qh D W b' w' hl Γ' N' hN' hin hout) g) =
        psi D r r₁ ω₀ Fχ ω (frozenCosetMap (Nh D W b' w' hl Γ' N' hN' hin hout).realLattice D.realLattice
          (iota D W b' w' hl Γ' N' hN' hin hout) (a0 D E S v) (gam D R r r₁ ω) (hlat ω)
          (QuotientGroup.mk g)) := fun v =>
      descFun_rho rfl (Tfun_kerInv D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ η hη hχ hlat ω v) g
    have hvar : dist (Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u
          (rho (Nh D W b' w' hl Γ' N' hN' hin hout) (Qh D W b' w' hl Γ' N' hN' hin hout) g))
        (Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u'
          (rho (Nh D W b' w' hl Γ' N' hN' hin hout) (Qh D W b' w' hl Γ' N' hN' hin hout) g)) ≤
        ℓ * (Real.exp ((t + Ca) ^ Ca) * |u - u'|) := by
      rw [hFu u, hFu u']
      let := D.metricSpace
      refine (hψlip.dist_le_mul _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ ℓ.coe_nonneg
      refine (frozen_dist_left (Nh D W b' w' hl Γ' N' hN' hin hout) D (H1 D.filtration W).incl
        (gam D R r r₁ ω) (a0 D E S u) (a0 D E S u') (hlat ω) _).trans ?_
      exact hdist D t ht hD E S T₀ hS hslow u u' hu.1 hu.2 hu'.1 hu'.2
    have hdx := hlip₁.dist_le_mul x (rho (Nh D W b' w' hl Γ' N' hN' hin hout)
      (Qh D W b' w' hl Γ' N' hN' hin hout) g)
    have hmax : dist (u, x) (u', rho (Nh D W b' w' hl Γ' N' hN' hin hout)
        (Qh D W b' w' hl Γ' N' hN' hin hout) g) =
        max |u - u'| (dist x (rho (Nh D W b' w' hl Γ' N' hN' hin hout)
          (Qh D W b' w' hl Γ' N' hN' hin hout) g)) := by
      rw [Prod.dist_eq, Real.dist_eq]
    rw [hmax]
    have hK0 : (0 : ℝ) ≤ K₁ := K₁.coe_nonneg
    have hl0 : (0 : ℝ) ≤ ℓ * Real.exp ((t + Ca) ^ Ca) := mul_nonneg ℓ.coe_nonneg (Real.exp_pos _).le
    calc dist (Function.uncurry (fun u => Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u) (u, x))
          (Function.uncurry (fun u => Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u)
            (u', rho (Nh D W b' w' hl Γ' N' hN' hin hout) (Qh D W b' w' hl Γ' N' hN' hin hout) g))
        ≤ K₁ * dist x (rho (Nh D W b' w' hl Γ' N' hN' hin hout) (Qh D W b' w' hl Γ' N' hN' hin hout) g) +
          ℓ * Real.exp ((t + Ca) ^ Ca) * |u - u'| := by
          refine (dist_triangle _ (Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat ω u
            (rho (Nh D W b' w' hl Γ' N' hN' hin hout) (Qh D W b' w' hl Γ' N' hN' hin hout) g)) _).trans ?_
          refine add_le_add hdx ?_
          calc _ ≤ _ := hvar
            _ = _ := by ring
      _ ≤ (K₁ + ℓ * Real.exp ((t + Ca) ^ Ca)) *
          max |u - u'| (dist x (rho (Nh D W b' w' hl Γ' N' hN' hin hout)
            (Qh D W b' w' hl Γ' N' hN' hin hout) g)) := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hK0)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hl0)
      _ ≤ (Real.toNNReal (Real.exp ((t + C) ^ C)) : ℝ) *
          max |u - u'| (dist x (rho (Nh D W b' w' hl Γ' N' hN' hin hout)
            (Qh D W b' w' hl Γ' N' hN' hin hout) g)) := by
          apply mul_le_mul_of_nonneg_right _ (le_max_of_le_left (abs_nonneg _))
          exact (hKtot K₁ hK₁).trans (Real.coe_toNNReal _ (Real.exp_pos _).le).symm.le


theorem fb_point {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    [TopologicalSpace (ℝ ⊗[ℚ] (Hq D.filtration W))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Hq D.filtration W))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Hq D.filtration W))] [T2Space (ℝ ⊗[ℚ] (Hq D.filtration W))]
    {d₁ : ℕ} (b' : Module.Basis (Fin d₁) ℚ (H1 D.filtration W)) (w' : Fin d₁ → ℕ)
    (hl : ∀ j, (FH D.filtration W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i}))
    (Γ' : Subgroup (FH D.filtration W).Group) (N' : ℕ) (hN' : 0 < N')
    (hin : scaledIntegerGrid N' ⊆ bchSubgroupCoordinates b' Γ')
    (hout : bchSubgroupCoordinates b' Γ' ⊆ denominatorGrid N')
    (E Φ R : AMap D.filtration) (hΦ : Φ.InExp (Vsub D.filtration W)) (S r r₁ : ℕ) (hS : 0 < S)
    (hr : 1 ≤ r) (hr₁ : 0 < r₁) (ω₀ : Var → ZMod r) (Fχ : D.Space → ℂ)
    (hlat : ∀ ω : Var → ZMod (r * r₁), ∀ γ ∈ (Nh D W b' w' hl Γ' N' hN' hin hout).realLattice,
      (gam D R r r₁ ω)⁻¹ * iota D W b' w' hl Γ' N' hN' hin hout γ * gam D R r r₁ ω ∈ D.realLattice)
    (η : L →ₗ[ℚ] ℚ) (hη : ∀ α, deg α = s + 1 → ∀ x ∈ (Vsub D.filtration W).U α, η x = 0)
    (hχ : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      Fχ (z • x) = CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x)
    (hper : ∀ v v' : Var → ℤ, (∀ i, (r₁ : ℤ) ∣ v' i - v i) → R.point D v' = R.point D v)
    (v : Var → ℤ) :
    Fb D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ hlat (fun i => (v i : ZMod (r * r₁)))
      ((v 0 : ℝ) / S) ((PiMap D.filtration W Φ).point (Qh D W b' w' hl Γ' N' hN' hin hout) v) =
    if (fun i => (v i : ZMod r)) = ω₀ then Fχ ((E.timeFree * Φ * R).point D v) else 0 := by
  have : NeZero (r * r₁) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  set ω : Var → ZMod (r * r₁) := fun i => (v i : ZMod (r * r₁)) with hω
  rw [point_Pi D W b' w' hl Γ' N' hN' hin hout Φ hΦ v]
  have h1 := descFun_rho (N := Nh D W b' w' hl Γ' N' hN' hin hout) (Q := Qh D W b' w' hl Γ' N' hN' hin hout)
    rfl (Tfun_kerInv D W b' w' hl Γ' N' hN' hin hout E R S r r₁ ω₀ Fχ η hη hχ hlat ω ((v 0 : ℝ) / S))
    (hv D W b' w' hl Γ' N' hN' hin hout Φ v)
  change descFun _ _ = _ at h1
  unfold Fb
  rw [h1, Tfun_apply]
  -- the three factors
  have hI := iota_hv D W b' w' hl Γ' N' hN' hin hout Φ hΦ v
  have hA := a0_eq_orb D E S hS v
  -- compare gam ω and R.val v
  have hgam : (QuotientGroup.mk (gam D R r r₁ ω) : D.Space) = QuotientGroup.mk (R.val D v) := by
    have : R.point D (fun i => (((ω i).val : ℕ) : ℤ)) = R.point D v := by
      apply hper
      intro i
      have h2 : ((((ω i).val : ℕ) : ℤ) : ZMod (r * r₁)) = ((v i : ℤ) : ZMod (r * r₁)) := by
        simp [hω]
      have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2.symm
      exact (Dvd.intro_left r (by push_cast; ring) : (r₁ : ℤ) ∣ ((r * r₁ : ℕ) : ℤ)).trans h3
    exact this
  have hlam : (gam D R r r₁ ω)⁻¹ * R.val D v ∈ D.realLattice := QuotientGroup.eq.mp hgam
  have hXmul : ∀ g h : AMap D.filtration,
      D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v (W62C.orb (g * h)) =
      D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v (W62C.orb g) *
        D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v (W62C.orb h) := fun g h => by
    simp only [W62C.orb_mul, map_mul]
  have hpt : (E.timeFree * Φ * R).point D v = QuotientGroup.mk
      (D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v (W62C.orb E.timeFree) *
        D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v (W62C.orb Φ) * R.val D v) := by
    change QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v
      (W62C.orb (E.timeFree * Φ * R))) = _
    rw [hXmul, hXmul]; rfl
  have hmk : ∀ y : D.RealGroup, (QuotientGroup.mk (y * gam D R r r₁ ω) : D.Space) =
      QuotientGroup.mk (y * R.val D v) := by
    intro y
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using hlam
  have hRc : Rcond r r₁ ω₀ ω ↔ (fun i => (v i : ZMod r)) = ω₀ := by
    unfold Rcond
    simp [hω, map_intCast]
  rw [hpt]
  change psi D r r₁ ω₀ Fχ ω _ = _
  rw [show iota D W b' w' hl Γ' N' hN' hin hout (hv D W b' w' hl Γ' N' hN' hin hout Φ v) = _ from hI, hA,
    hmk]
  unfold psi
  by_cases h : (fun i => (v i : ZMod r)) = ω₀
  · simp [hRc.mpr h, h]
  · simp [h, show ¬ Rcond r r₁ ω₀ ω from fun h' => h (hRc.mp h')]


end W67A
end MultilinearJumps.Nilseq

end
