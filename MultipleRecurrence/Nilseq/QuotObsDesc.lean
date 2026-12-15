module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Nilseq.PeriodicMain
public import OAI.Combinatorics.Progressions.Estimates.NativeSharedFrozenCorrelations
public import OAI.Combinatorics.Progressions.Dynamics.ReconstructionBudget
public import OAI.Combinatorics.Progressions.Estimates.UniformFrozenDescent
public import OAI.Combinatorics.Progressions.Nilpotent.BCHUniformQuotientCharts

/-! # Property N4 layer: quotient observations, descent of frozen observables

Abstract part of `motion_quotient_observations'`: a Lipschitz observable `ψ` on the nilmanifold of
`D`, frozen by `x ↦ a ι(x) r` along a nilmanifold map `ι : N → D`, and invariant under the top
layer of `N`, descends to the quotient model `Q` of `N` by its top layer with a controlled
Lipschitz constant (`desc_exists`, a quantitative form of the vendored
`exists_lipschitz_realification_reconstruction`), and the descended function is unique and equals
a canonical section formula (`descFun`). -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators NNReal

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W67A

open OAI.Erdos3.NilpotentLieBCHGroup OAI.Erdos3.RationalFilteredNilmanifold

theorem desc_exists (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d e n : ℕ}
      (D : RationalFilteredNilmanifold L (s + 1) d) (N : RationalFilteredNilmanifold M (s + 1) e)
      (φ : M →ₗ⁅ℚ⁆ L)
      [TopologicalSpace (ℝ ⊗[ℚ] (M ⧸ N.filtration.layerIdeal (s + 1)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (M ⧸ N.filtration.layerIdeal (s + 1)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (M ⧸ N.filtration.layerIdeal (s + 1)))]
      [T2Space (ℝ ⊗[ℚ] (M ⧸ N.filtration.layerIdeal (s + 1)))]
      (Q : RationalFilteredNilmanifold (M ⧸ N.filtration.layerIdeal (s + 1)) s n)
      (_hQL : Q.lattice = N.lattice.map
        (N.filtration.quotientStepHom (N.filtration.layerIdeal (s + 1)) le_rfl))
      {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → N.GeometryComplexityLE p →
      Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (φ (N.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr
        (lieQuotientMap (N.filtration.layerIdeal (s + 1)) (N.basis j)) i) ≤ p) →
      ∀ (a r : D.RealGroup) (ℓ A : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p → (A : ℝ) ≤ Real.exp p →
      (letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ); LipschitzWith A (fun x => a * x)) →
      (∀ γ ∈ N.realLattice, r⁻¹ * realificationMap (hnil := N.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) φ γ * r ∈ D.realLattice) →
      ∀ ψ : D.Space → ℂ, (letI := D.metricSpace; LipschitzWith ℓ ψ) → (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ z ∈ N.filtration.realification.subgroup (s + 1), ∀ x : N.RealGroup,
        ψ (QuotientGroup.mk (a * realificationMap (hnil := N.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot) φ (z * x) * r)) =
        ψ (QuotientGroup.mk (a * realificationMap (hnil := N.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot) φ x * r))) →
      ∃ (f : Q.Space → ℂ) (K : ℝ≥0), (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (letI := Q.metricSpace; LipschitzWith K f) ∧ (∀ y, ‖f y‖ ≤ 1) ∧
        ∀ x : N.RealGroup, f (QuotientGroup.mk (realificationMap
          (hnil := N.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap (N.filtration.layerIdeal (s + 1))) x)) =
          ψ (QuotientGroup.mk (a * realificationMap (hnil := N.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot) φ x * r)) := by
  obtain ⟨a₁, ha₁, hrec⟩ := exists_rationalReconstructionLipschitzBound_exp s
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := ((X + 3) ^ 2 + 2 * X + Polynomial.C a₁) ^ a₁
  obtain ⟨C, hC, hbud⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e n D N φ _ _ _ _ Q hQL p hp hD hN hQ hφ hproj a r ℓ A hℓ hA ha h
    ψ hψ hψb hinv
  let Hh := ⌈Real.exp p⌉₊
  have hH1 : 1 ≤ Hh := one_le_ceil_exp p
  have hHp : (Hh : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hp1 : 0 ≤ p + 1 := by linarith
  let := rightMetricSpace (hnil := N.filtration.realification.lowerCentralSeries_eq_bot)
    (N.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  obtain ⟨B, _, hB, hBLip⟩ := exists_realificationMap_lipschitz_exp_bound
    (hnil := N.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot)
    N.basis D.basis φ Hh hp1 (by simpa only [Fintype.card_fin] using hN.1.trans (by linarith))
    (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith)) hHp
    (fun i j => rationalHeightLE_ceil_exp (hφ i j))
  have hf := N.lipschitz_native_frozenCosetMap D φ a r h hBLip ha
  let f := frozenCosetMap N.realLattice D.realLattice
    (realificationMap (hnil := N.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) φ) a r h
  let T : N.Space → ℂ := ψ ∘ f
  have hTlip : letI := N.metricSpace; LipschitzWith (ℓ * (A * B)) T := by
    let := N.metricSpace
    let := D.metricSpace
    exact hψ.comp hf
  have hTb : ∀ x, ‖T x‖ ≤ (1 : ℝ≥0) := fun x => by simpa [T] using hψb (f x)
  have hker : ∀ k ∈ (realificationMap (hnil := N.filtration.lowerCentralSeries_eq_bot)
      (hM := Q.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap (N.filtration.layerIdeal (s + 1)))).ker, ∀ x,
      T (QuotientGroup.mk (k * x)) = T (QuotientGroup.mk x) := by
    intro k hk x
    have hk' : k ∈ N.filtration.realification.subgroup (s + 1) := by
      apply (realification_mkQ_eq_zero_iff
        (N.filtration.layerIdeal (s + 1)).toSubmodule k.coord).mp
      exact congrArg (fun z : Q.RealGroup => z.coord) (MonoidHom.mem_ker.mp hk)
    exact hinv k hk' x
  have hcover : Q.lattice ≤ N.lattice.map
      (mapOfSteps (lieQuotientMap (N.filtration.layerIdeal (s + 1)))) := by
    rw [hQL]
    exact le_rfl
  obtain ⟨v, hv, hvLip, hvb⟩ := exists_lipschitz_realification_reconstruction
    N.basis Q.basis (lieQuotientMap (N.filtration.layerIdeal (s + 1)))
    (lieQuotientMap_surjective _) N.lattice Q.lattice hcover
    N.grid Q.grid Hh N.grid_pos Q.grid_pos hH1 N.outer_grid Q.outer_grid
    (fun i j => rationalHeightLE_ceil_exp (hproj i j))
    (fun i j k => rationalHeightLE_ceil_exp (hQ.2.2.1 i j k))
    T hker (ℓ * (A * B)) 1 hTlip hTb
  refine ⟨v, rationalReconstructionLipschitzBound s (Fintype.card (Fin e)) (Fintype.card (Fin n)) Hh
    (ℓ * (A * B)) 1, ?_, ?_, fun y => by simpa using hvb y, fun x => (hv x).trans rfl⟩
  · have hp3 : p + 1 + 2 = p + 3 := by ring
    have hpq : p ≤ (p + 3) ^ 2 + 2 * p := by nlinarith
    have hq0 : 0 ≤ (p + 3) ^ 2 + 2 * p := by positivity
    have hℓAB : ((ℓ * (A * B) : ℝ≥0) : ℝ) ≤ Real.exp ((p + 3) ^ 2 + 2 * p) := by
      have hB' : (B : ℝ) ≤ Real.exp ((p + 3) ^ 2) := by simpa [hp3] using hB
      push_cast
      calc (ℓ : ℝ) * ((A : ℝ) * B) ≤ Real.exp p * (Real.exp p * Real.exp ((p + 3) ^ 2)) :=
            mul_le_mul hℓ (mul_le_mul hA hB' B.coe_nonneg (Real.exp_pos _).le)
              (mul_nonneg A.coe_nonneg B.coe_nonneg) (Real.exp_pos _).le
        _ = Real.exp ((p + 3) ^ 2 + 2 * p) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hk := hrec e n Hh (ℓ * (A * B)) 1 ((p + 3) ^ 2 + 2 * p) hq0
      (by simpa only [Fintype.card_fin] using hN.1.trans hpq)
      (by simpa only [Fintype.card_fin] using hQ.1.trans hpq)
      (hHp.trans (Real.exp_le_exp.mpr (by nlinarith))) hℓAB
      (by simpa using Real.one_le_exp hq0)
    simp only [Fintype.card_fin] at hvLip ⊢
    refine hk.trans (Real.exp_le_exp.mpr ?_)
    simpa [P, X, Polynomial.eval₂_pow] using hbud p hp
  · exact hvLip


section DescFun

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s e n : ℕ}
  (N : RationalFilteredNilmanifold M (s + 1) e)
  (Q : RationalFilteredNilmanifold (M ⧸ N.filtration.layerIdeal (s + 1)) s n)

/-- the reduction homomorphism `N`-real group `→` `Q`-real group -/
noncomputable def rho0 : N.RealGroup →* Q.RealGroup :=
  realificationMap (hnil := N.filtration.lowerCentralSeries_eq_bot)
    (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap (N.filtration.layerIdeal (s + 1)))

/-- the induced map to the quotient nilmanifold -/
noncomputable def rho (g : N.RealGroup) : Q.Space := QuotientGroup.mk (rho0 N Q g)

theorem rho0_surjective : Function.Surjective (rho0 N Q) := by
  intro y
  have hs : Function.Surjective ((lieQuotientMap (N.filtration.layerIdeal (s + 1))).toLinearMap.baseChange ℝ) :=
    LinearMap.baseChange_surjective ℝ (lieQuotientMap_surjective _)
  obtain ⟨x, hx⟩ := hs y.coord
  refine ⟨⟨x⟩, NilpotentLieBCHGroup.ext ?_⟩
  exact hx

theorem rho_surjective : Function.Surjective (rho N Q) := fun y => by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y
  obtain ⟨x, rfl⟩ := rho0_surjective N Q g
  exact ⟨x, by simp [rho, hg]⟩

variable {N Q}

/-- a function on `N.Space` invariant under left translation by the kernel of `rho0` -/
def KerInv (T : N.Space → ℂ) : Prop :=
  ∀ k ∈ (rho0 N Q).ker, ∀ x : N.RealGroup, T (QuotientGroup.mk (k * x)) = T (QuotientGroup.mk x)

/-- the canonical descent of `T` along a section of `rho` -/
noncomputable def descFun (T : N.Space → ℂ) : Q.Space → ℂ :=
  fun y => T (QuotientGroup.mk (Function.surjInv (rho_surjective N Q) y))

theorem descFun_rho (hQL : Q.lattice = N.lattice.map
      (N.filtration.quotientStepHom (N.filtration.layerIdeal (s + 1)) le_rfl))
    {T : N.Space → ℂ} (hT : KerInv (Q := Q) T) (g : N.RealGroup) :
    descFun (Q := Q) T (rho N Q g) = T (QuotientGroup.mk g) := by
  set g' := Function.surjInv (rho_surjective N Q) (rho N Q g) with hg'
  have hg'rho : rho N Q g' = rho N Q g := Function.surjInv_eq (rho_surjective N Q) _
  unfold rho at hg'rho
  have hlam : (rho0 N Q g')⁻¹ * rho0 N Q g ∈ Q.realLattice := QuotientGroup.eq.mp hg'rho
  obtain ⟨c, hc, hcl⟩ := Subgroup.mem_map.mp hlam
  rw [hQL] at hc
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hc
  have h1 : rho0 N Q (realificationHom γ) = realificationHom
      (N.filtration.quotientStepHom (N.filtration.layerIdeal (s + 1)) le_rfl γ) :=
    realificationMap_realificationHom_ofSteps _ γ
  have hγN : (realificationHom γ : N.RealGroup) ∈ N.realLattice := Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩
  have hg : g = g' * realificationHom γ * ((g' * realificationHom γ)⁻¹ * g) := by group
  have hk : ((g' * realificationHom γ)⁻¹ * g) ∈ (rho0 N Q).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, h1]
    have : realificationHom
        (N.filtration.quotientStepHom (N.filtration.layerIdeal (s + 1)) le_rfl γ) =
        (rho0 N Q g')⁻¹ * rho0 N Q g := hcl
    rw [this]; group
  have hconj : (g' * realificationHom γ) * ((g' * realificationHom γ)⁻¹ * g) * (g' * realificationHom γ)⁻¹ ∈ (rho0 N Q).ker := by
    exact (rho0 N Q).normal_ker.conj_mem _ hk _
  have hg2 : g = ((g' * realificationHom γ) * ((g' * realificationHom γ)⁻¹ * g) * (g' * realificationHom γ)⁻¹) * (g' * realificationHom γ) := by group
  have hmk : (QuotientGroup.mk (g' * realificationHom γ) : N.Space) = QuotientGroup.mk g' := by
    rw [QuotientGroup.eq]; simpa using N.realLattice.inv_mem hγN |> fun h => by simpa using h
  calc descFun (Q := Q) T (rho N Q g) = T (QuotientGroup.mk g') := rfl
    _ = T (QuotientGroup.mk (g' * realificationHom γ)) := by rw [hmk]
    _ = T (QuotientGroup.mk g) := by
        conv_rhs => rw [hg2]
        exact (hT _ hconj _).symm

theorem descFun_unique {T : N.Space → ℂ} {f : Q.Space → ℂ}
    (hf : ∀ g : N.RealGroup, f (rho N Q g) = T (QuotientGroup.mk g)) {y : Q.Space} :
    f y = T (QuotientGroup.mk (Function.surjInv (rho_surjective N Q) y)) := by
  rw [← hf, Function.surjInv_eq (rho_surjective N Q) y]

end DescFun

end W67A
end MultilinearJumps.Nilseq

end
