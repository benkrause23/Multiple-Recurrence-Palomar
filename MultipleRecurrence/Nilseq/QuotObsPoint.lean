module

public import MultipleRecurrence.Nilseq.QuotObsDesc
public import MultipleRecurrence.Nilseq.SlowTime

/-! # Property N4 layer: quotient observations, points of the quotient orbit

The lift `hv Φ v` of `Φ(v)` to the real group of the `H₁` nilmanifold, the identities `ι (hv Φ v)
= Φ(v)` and `(ΠΦ)(v)Γ̄ = ρ (hv Φ v)`, and the invariance of the frozen observable under the top
layer (`frozen_inv`). -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators NNReal

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W67A

open OAI.Erdos3.NilpotentLieBCHGroup OAI.Erdos3.RationalFilteredNilmanifold

section Pt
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

/-- the lift of `Φ(v)` to the real group of the `H₁` nilmanifold -/
noncomputable def hv (Φ : AMap D.filtration) (v : Var → ℤ) :
    ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).RealGroup :=
  ⟨eval (fun j => (v j : ℚ)) (W62C.preP D.filtration W Φ)⟩

theorem iota_hv (Φ : AMap D.filtration) (hΦ : Φ.InExp (Vsub D.filtration W)) (v : Var → ℤ) :
    realificationMap (hnil := ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) (H1 D.filtration W).incl
      (hv D W b' w' hl Γ' N' hN' hin hout Φ v) =
    D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v (W62C.orb Φ) := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (H1 D.filtration W).incl (eval (fun j => (v j : ℚ)) (W62C.preP D.filtration W Φ)) =
    eval (fun j => (v j : ℚ)) Φ.log
  rw [W62C.log_eq_preP D.filtration W hΦ, W62C.mapLie_apply, eval_map]
  rfl


theorem point_Pi (Φ : AMap D.filtration) (hΦ : Φ.InExp (Vsub D.filtration W)) (v : Var → ℤ) :
    (PiMap D.filtration W Φ).point ((FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout) v =
      rho ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout)
        ((FH D.filtration W).topQuotientModel b' w' hl Γ' N' hN' hin hout)
        (hv D W b' w' hl Γ' N' hN' hin hout Φ v) := by
  unfold rho AMap.point
  congr 1
  apply NilpotentLieBCHGroup.ext
  change eval (fun j => (v j : ℚ)) (PiMap D.filtration W Φ).log = _
  rw [W62C.logPi_eq_preP D.filtration W hΦ, W62C.mapLie_apply, eval_map]
  rfl


/-- the inclusion `H₁ ⊆ 𝔤` on the real groups -/
noncomputable abbrev iota : ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).RealGroup →* D.RealGroup :=
  realificationMap (hnil := ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) (H1 D.filtration W).incl

theorem iota_mem_top {z : ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).RealGroup}
    (hz : z ∈ ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).filtration.realification.subgroup (s + 1)) :
    iota D W b' w' hl Γ' N' hN' hin hout z ∈ D.filtration.realification.subgroup (s + 1) := by
  have hz' : z.coord ∈ W62C.layerR D.filtration W (s + 1) := hz
  exact W62C.inclR_layerR_le D.filtration W hz'

theorem eta_iota (η : L →ₗ[ℚ] ℚ) (hη : ∀ α, deg α = s + 1 → ∀ x ∈ (Vsub D.filtration W).U α, η x = 0)
    {z : ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).RealGroup}
    (hz : z ∈ ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).filtration.realification.subgroup (s + 1)) :
    realifyFunctional η (iota D W b' w' hl Γ' N' hN' hin hout z).coord = 0 := by
  have hz' : z.coord ∈ W62C.layerR D.filtration W (s + 1) := hz
  have hker : W62C.layerR D.filtration W (s + 1) ≤
      LinearMap.ker ((realifyFunctional η).comp (inclR D.filtration W)) := by
    unfold W62C.layerR
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have h1 : (inclR D.filtration W) (TensorProduct.mk ℚ ℝ (H1 D.filtration W) 1 y) = (1 : ℝ) ⊗ₜ[ℚ] (y : L) := rfl
    simp only [LinearMap.comp_apply, h1, realifyFunctional_tmul, one_mul]
    have hd : deg (Finsupp.single (0 : Var) (s + 1)) = s + 1 := by
      rw [deg, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp
    have hyU : (y : L) ∈ (Vsub D.filtration W).U (Finsupp.single (0 : Var) (s + 1)) := by
      rw [W62C.Vsub_U_eq D.filtration W (by simp), hd]
      exact ⟨y, hy, rfl⟩
    simp [hη _ hd _ hyU]
  exact hker hz'


theorem top_central {c : D.RealGroup} (hc : c ∈ D.filtration.realification.subgroup (s + 1))
    (g : D.RealGroup) : c * g = g * c := by
  have h1 : (c * g * c⁻¹ * g⁻¹).coord ∈ D.filtration.realification.layer (s + 1 + 1) :=
    D.filtration.realification.commutator_mem (i := s + 1) (j := 1) hc
      (by rw [D.filtration.realification.one_eq_top]; trivial)
  rw [D.filtration.realification.terminal, Submodule.mem_bot] at h1
  have h2 : c * g * c⁻¹ * g⁻¹ = 1 := NilpotentLieBCHGroup.ext (by simpa using h1)
  calc c * g = (c * g * c⁻¹ * g⁻¹) * (g * c) := by group
    _ = g * c := by rw [h2, one_mul]

theorem frozen_inv (η : L →ₗ[ℚ] ℚ) (hη : ∀ α, deg α = s + 1 → ∀ x ∈ (Vsub D.filtration W).U α, η x = 0)
    (Fχ : D.Space → ℂ)
    (hχ : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      Fχ (z • x) = CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x)
    (a r : D.RealGroup)
    {z : ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).RealGroup}
    (hz : z ∈ ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).filtration.realification.subgroup (s + 1))
    (x : ((FH D.filtration W).ofAdaptedBasis b' w' hl Γ' N' hN' hin hout).RealGroup) :
    Fχ (QuotientGroup.mk (a * iota D W b' w' hl Γ' N' hN' hin hout (z * x) * r)) =
      Fχ (QuotientGroup.mk (a * iota D W b' w' hl Γ' N' hN' hin hout x * r)) := by
  have hc := iota_mem_top D W b' w' hl Γ' N' hN' hin hout hz
  have he := eta_iota D W b' w' hl Γ' N' hN' hin hout η hη hz
  have hcent := top_central D hc
  have key : a * iota D W b' w' hl Γ' N' hN' hin hout (z * x) * r =
      iota D W b' w' hl Γ' N' hN' hin hout z * (a * iota D W b' w' hl Γ' N' hN' hin hout x * r) := by
    rw [map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hcent a]
  rw [key]
  have := hχ _ hc (QuotientGroup.mk (a * iota D W b' w' hl Γ' N' hN' hin hout x * r))
  rw [he] at this
  simpa [CircleFourier.character_zero] using this

end Pt

end W67A
end MultilinearJumps.Nilseq

end
