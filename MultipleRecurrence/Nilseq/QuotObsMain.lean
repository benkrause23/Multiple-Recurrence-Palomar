module

public import MultipleRecurrence.Nilseq.QuotObsFbar
public import MultipleRecurrence.Nilseq.QuotObsMean

/-! # Property N4 layer: `motion_quotient_observations'`

`NS/cert:motion#quotient-observations`.  The observations `F̄_ω` are the descent `Fb` of the
frozen observable (`QuotObsFbar`); the pointwise orbit equation is `fb_point`; the lower bound for
the means is `mean_main` (`QuotObsMean`).  Public lemmas for the quotient basis of
`topQuotientModel`: `quotBasis_apply`, `quotIdx_injective`, `mem_range_quotIdx`. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace W67A

theorem pow_budget_mono {t : ℝ} (ht : 0 ≤ t) {C₁ C : ℕ} (hC : 1 ≤ C) (h : C₁ ≤ C) :
    (t + C₁) ^ C₁ ≤ (t + C) ^ C := by
  have h1 : (1 : ℝ) ≤ t + C := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  have h2 : (t + C₁ : ℝ) ≤ t + C := add_le_add_right (Nat.cast_le.mpr h) t
  calc (t + C₁) ^ C₁ ≤ (t + C) ^ C₁ := pow_le_pow_left₀ (by positivity) h2 _
    _ ≤ (t + C) ^ C := pow_le_pow_right₀ h1 h

theorem obsRegular_mono {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) {K K' : ℝ} (hK : K ≤ K') {F : ℝ → D.Space → ℂ}
    (h : ObsRegular D K F) : ObsRegular D K' F := by
  refine ⟨h.1, ?_⟩
  let := D.metricSpace
  exact LipschitzOnWith.weaken h.2 (Real.toNNReal_le_toNNReal hK)

section Basis
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
  {d₁ : ℕ} (b' : Module.Basis (Fin d₁) ℚ (H1 F W)) (w' : Fin d₁ → ℕ)
  (hl : ∀ j, (FH F W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i}))

end Basis

/-- the index map `e` of the quotient basis: the `k`-th basis vector of `H₁/H_s` is the image of
`b' (e k)` -/
noncomputable def quotIdx {d₁ : ℕ} (s : ℕ) (w' : Fin d₁ → ℕ)
    (k : Fin (Fintype.card {i : Fin d₁ // ¬ s + 1 ≤ w' i})) : Fin d₁ :=
  (((Fintype.equivFin {i : Fin d₁ // i ∉ {i | s + 1 ≤ w' i}}).symm k :
    {i : Fin d₁ // i ∉ {i | s + 1 ≤ w' i}}) : Fin d₁)

theorem quotIdx_injective {d₁ : ℕ} (s : ℕ) (w' : Fin d₁ → ℕ) : Function.Injective (quotIdx s w') := by
  intro k k' h
  unfold quotIdx at h
  exact (Fintype.equivFin {i : Fin d₁ // i ∉ {i | s + 1 ≤ w' i}}).symm.injective (Subtype.ext h)

/-- the index map `e` hits exactly the basis indices of weight `≤ s` (surjectivity of `e` onto the
basis of `H₁/H_s`) -/
theorem mem_range_quotIdx {d₁ : ℕ} (s : ℕ) (w' : Fin d₁ → ℕ) (i : Fin d₁) :
    i ∈ Set.range (quotIdx s w') ↔ ¬ s + 1 ≤ w' i := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ((Fintype.equivFin {i : Fin d₁ // i ∉ {i | s + 1 ≤ w' i}}).symm k).2
  · intro hi
    refine ⟨(Fintype.equivFin {i : Fin d₁ // i ∉ {i | s + 1 ≤ w' i}}) ⟨i, hi⟩, ?_⟩
    simp [quotIdx]

section Basis2
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
  {d₁ : ℕ} (b' : Module.Basis (Fin d₁) ℚ (H1 F W)) (w' : Fin d₁ → ℕ)
  (hl : ∀ j, (FH F W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i}))
  (Γ' : Subgroup (FH F W).Group) (N' : ℕ) (hN' : 0 < N')
  (hin : scaledIntegerGrid N' ⊆ bchSubgroupCoordinates b' Γ')
  (hout : bchSubgroupCoordinates b' Γ' ⊆ denominatorGrid N')

/-- the basis of `topQuotientModel` is `k ↦ redQ (b' (e k))` (`b̄ k = Π b'_{e k}`) -/
theorem quotBasis_apply (k : Fin (Fintype.card {i : Fin d₁ // ¬ s + 1 ≤ w' i})) :
    ((FH F W).topQuotientModel b' w' hl Γ' N' hN' hin hout).basis k =
      redQ F W (b' (quotIdx s w' k)) := by
  change (NilpotentLieFiltration.quotientFinBasis b' ((FH F W).layerIdeal (s + 1))
    {i | s + 1 ≤ w' i} (hl (s + 1))) k = _
  unfold NilpotentLieFiltration.quotientFinBasis
  rw [Module.Basis.reindex_apply]
  exact supportedQuotientBasis_apply b' ((FH F W).layerIdeal (s + 1)).toSubmodule
    {i | s + 1 ≤ w' i} (hl (s + 1)) _

end Basis2

end W67A

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)

set_option linter.unusedVariables false in
/-- `NS/cert:motion#quotient-observations`: the observations `F̄_ω` on the quotient nilmanifold
`H₁/H_s` of degree `≤ s`, determined along the orbit by
`F̄_{v mod r r₁}(v₀/S, (ΠΦ)(v)Γ̄) = 1_{v ≡ ω₀ (r)} F_χ(E₀(v₀/S)Φ(v)R(v)Γ)`, are one-bounded with
Lipschitz bound controlled, and the means of `ΠΦ` on the two full time boxes with spatial part `I'`
still differ by `≥ ρ/(4r³)`.  The residue proportions are `r⁻³(1+O(r/min(|I'|,T₀)))`
(source L291), which needs the size hypotheses `1 ≤ r ≤ e^t`, `T₀ ≤ N b i ≤ 2T₀`,
`e^{-3t} S/200 ≤ ℓ' ≤ S`, `e^{(t+C)^C} ≤ T₀, S` (without them the lower bound `ρ/(4r³)` is false, e.g.
`r = 2` with `T₀` small); also `0 < r₁ ≤ e^t` and `0 ≤ a'`, `a' + ℓ' ≤ S`. -/
theorem motion_quotient_observations' : ∃ C : ℕ, 2 ≤ C ∧
    ∀ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (w : Fin d → ℕ) (hw : AdaptedBasis D w)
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
  obtain ⟨C₁, hC₁, hobs⟩ := W67A.fbar_regular.{u_1} s
  obtain ⟨C₂, hC₂, hmean⟩ := W67A.mean_main.{u_1} s
  refine ⟨C₁ + C₂, by omega, ?_⟩
  intro W w hw _ _ _ _ t ht hD q S T₀ a' ℓ' r ω₀ η Fχ ρ N m Sp hr hrt hN ha' haS hℓ' hT hS hTau hη hχ hreg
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

end

end MultilinearJumps.Nilseq

end
