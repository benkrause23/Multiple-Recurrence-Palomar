module

public import MultipleRecurrence.Nilseq.Quot
public import MultipleRecurrence.Tests.Records

/-!
# Property N4 layer: labels, product paths and annihilators

`LabelModel`, the product model `piModel`, the product path `qpi`, `restrictLabels`, `extendLabels`,
coordinates, `Padding`, `annihilator`, `LabelPaths`, `Witness`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

section Labels

/-- finite set of the multi-indices `α ≠ 0`, `|α| ≤ s`.  The coordinate module `⊕_{α ∈ Idx s} v^α L`
(coordinates `Idx s × ι`) contains the coefficient algebra `𝔞 = ⊕_α v^α 𝔤_{|α|}` of the source
(`𝔤_{|α|} ⊆ L`); the dual of `𝔞` is a quotient of its dual, and all multigraded subalgebras `U` of the
statement live in `𝔞`, so annihilators computed in the larger coordinate module imply the source
statement. -/
noncomputable def idxSet (s : ℕ) : Finset MultiIndex := (idxBox s).filter fun α => α ≠ 0 ∧ deg α ≤ s
abbrev Idx (s : ℕ) : Type := {α // α ∈ idxSet s}

/-- Per-label data fixed once and for all (source lines 308-315): a model of the product path, and the
normalized path `q_ℓ ∈ 𝒜`. -/
structure LabelModel (s : ℕ) where
  L : Type
  [lieRing : LieRing L]
  [lieAlg : LieAlgebra ℚ L]
  dim : ℕ
  D : RationalFilteredNilmanifold L s dim
  [top : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [addGroup : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [smul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [t2 : T2Space (ℝ ⊗[ℚ] L)]
  q : AMap D.filtration
  q_norm : q.Normalized

attribute [instance] LabelModel.lieRing LabelModel.lieAlg LabelModel.top LabelModel.addGroup
  LabelModel.smul LabelModel.t2

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {s : ℕ} (M : Λ → LabelModel s)

/-- the product model over a finite set of labels (library: `RationalFilteredNilmanifold.pi`). -/
noncomputable def piModel (Λ' : Finset Λ) :
    RationalFilteredNilmanifold (∀ ℓ : Λ', (M ℓ).L) s (Fintype.card (Σ ℓ : Λ', Fin ((M ℓ).dim))) :=
  RationalFilteredNilmanifold.pi (fun ℓ : Λ' => (M ℓ).D)

/-- the product path `(q_ℓ)_{ℓ ∈ Λ'}` (source line 331: "the paths of the labels in the product"), as the
library product orbit `piRealOrbit` of the label orbits (coefficients are the label coefficients placed
in the corresponding factor). -/
noncomputable def qpi (Λ' : Finset Λ) : AMap (piModel M Λ').filtration :=
  let g : ∀ ℓ : Λ', (M ℓ).D.filtration.realification.PolynomialOrbit (fun _ : Var => 1) :=
    fun ℓ => NilpotentLieFiltration.polynomialOrbitOfLog (M ℓ).q.log
      (((M ℓ).D.filtration.realification.mem_adaptedSubmodule (fun _ : Var => 1) _).mp
        (M ℓ).q.coord.property)
  let o := NilpotentLieFiltration.piRealOrbit (fun ℓ : Λ' => (M ℓ).D.filtration) g
  ⟨⟨o.log, o.property⟩⟩

/-- characterization of `qpi`: its `α`-coefficient projects to the `α`-coefficient of `q_ℓ` in each
factor `ℓ ∈ Λ'` (and these projections determine it). -/
theorem qpi_coefficient (Λ' : Finset Λ) (ℓ : Λ') (α : MultiIndex) :
    realificationLieHom (liePiEval ℓ) (coefficients (qpi M Λ').log α) = coefficients (M ℓ).q.log α :=
  NilpotentLieFiltration.piRealOrbit_coefficient (fun ℓ : Λ' => (M ℓ).D.filtration) _ α ℓ

/-- the real group element `qpi(v)` projects to the real group element `q_ℓ(v)` in each factor
(this is the point-level characterization of `qpi`: `qpi(v)Γ = (q_ℓ(v)Γ_ℓ)_ℓ`, source line 331). -/
theorem qpi_eval (Λ' : Finset Λ) (ℓ : Λ') (v : Var → ℤ) :
    NilpotentLieBCHGroup.realificationMap
      (hnil := (piModel M Λ').filtration.lowerCentralSeries_eq_bot)
      (hM := (M ℓ).D.filtration.lowerCentralSeries_eq_bot) (liePiEval ℓ)
      ((piModel M Λ').filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v
        (NilpotentLieFiltration.polynomialOrbitOfLog (qpi M Λ').log
          (((piModel M Λ').filtration.realification.mem_adaptedSubmodule (fun _ : Var => 1) _).mp
            (qpi M Λ').coord.property))) =
    (M ℓ).D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v
      (NilpotentLieFiltration.polynomialOrbitOfLog (M ℓ).q.log
        (((M ℓ).D.filtration.realification.mem_adaptedSubmodule (fun _ : Var => 1) _).mp
          (M ℓ).q.coord.property)) :=
  NilpotentLieFiltration.piRealOrbit_eval (fun ℓ : Λ' => (M ℓ).D.filtration) _ v ℓ

/-- NEW: projection onto a smaller set of labels, a homomorphism of `𝒜`'s (the library group map
`realPolynomialGroupMap` of the coordinate projection `⊕_{Λ₂} → ⊕_{Λ₁}`). -/
noncomputable def restrictLabels {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) :
    AMap (piModel M Λ₂).filtration →* AMap (piModel M Λ₁).filtration :=
  NilpotentLieFiltration.realPolynomialGroupMap
    (NilpotentLieFiltration.pi (fun ℓ : Λ₂ => (M ℓ).D.filtration))
    (NilpotentLieFiltration.pi (fun ℓ : Λ₁ => (M ℓ).D.filtration))
    (liePiMap (fun ℓ : Λ₁ => liePiEval (R := ℚ) (M := fun ℓ : Λ₂ => (M ℓ).L) ⟨ℓ.1, h ℓ.2⟩))
    (fun j x hx => by
      rw [NilpotentLieFiltration.mem_pi_layer] at hx ⊢
      exact fun ℓ => hx ⟨ℓ.1, h ℓ.2⟩) (fun _ : Var => 1)

/-- the Lie projection `⊕_{Λ₂} 𝔤_ℓ → ⊕_{Λ₁} 𝔤_ℓ` -/
noncomputable def projLie {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) :
    (∀ ℓ : Λ₂, (M ℓ).L) →ₗ⁅ℚ⁆ (∀ ℓ : Λ₁, (M ℓ).L) :=
  liePiMap (fun ℓ : Λ₁ => liePiEval (R := ℚ) (M := fun ℓ : Λ₂ => (M ℓ).L) ⟨ℓ.1, h ℓ.2⟩)

/-- `restrictLabels` acts on coefficients by the coordinate projection. -/
theorem restrictLabels_coef {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (g : AMap (piModel M Λ₂).filtration)
    (α : MultiIndex) :
    coefficients (restrictLabels M h g).log α =
      realificationLieHom (projLie M h) (coefficients g.log α) := by
  change coefficients (VectorPolynomial.map
    ((realificationLieHom (projLie M h)).toLinearMap.restrictScalars ℚ) g.log) α = _
  rw [coefficients_map]
  rfl

/-- NEW: `U ↦ U ⊕ (full blocks of the missing labels)` (source line 331):
`(extendLabels U)_α = {x ∈ ⊕_{Λ₂} 𝔤_{ℓ,|α|} : x|_{Λ₁} ∈ U_α}` for `α ≠ 0`, and `0` for `α = 0`. -/
noncomputable def extendLabels {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (U : MGSub (piModel M Λ₁).filtration) :
    MGSub (piModel M Λ₂).filtration where
  U α := if α = 0 then ⊥ else
    (piModel M Λ₂).filtration.layer (deg α) ⊓ (U.U α).comap (projLie M h).toLinearMap
  le_layer α := by
    by_cases ha : α = 0
    · simp [ha]
    · simp only [ha, ite_false]
      exact inf_le_left
  zero_eq := by simp
  lie_mem := by
    intro α β x y hx hy
    by_cases ha : α = 0
    · simp only [ha, ite_true, Submodule.mem_bot] at hx
      subst hx
      simp
    · by_cases hb : β = 0
      · simp only [hb, ite_true, Submodule.mem_bot] at hy
        subst hy
        simp
      · have hab : α + β ≠ 0 := fun h => ha (add_eq_zero.mp h).1
        simp only [ha, hb, hab, ite_false, Submodule.mem_inf, Submodule.mem_comap] at hx hy ⊢
        have hd : deg (α + β) = deg α + deg β := map_add _ _ _
        rw [hd]
        refine ⟨(piModel M Λ₂).filtration.lie_mem hx.1 hy.1, ?_⟩
        have : (projLie M h).toLinearMap ⁅x, y⁆ = ⁅(projLie M h).toLinearMap x, (projLie M h).toLinearMap y⁆ :=
          (projLie M h).map_lie x y
        rw [this]
        exact U.lie_mem hx.2 hy.2

theorem extendLabels_U {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (U : MGSub (piModel M Λ₁).filtration)
    (α : MultiIndex) (hα : α ≠ 0) (x : ∀ ℓ : Λ₂, (M ℓ).L) :
    x ∈ (extendLabels M h U).U α ↔
      x ∈ (piModel M Λ₂).filtration.layer (deg α) ∧ projLie M h x ∈ U.U α := by
  simp [extendLabels, hα]


/-- coordinates over the labels `Λ'`, indexed by `(ℓ, α, i)`, of the full module `⊕_α v^α L_ℓ ⊇ 𝔞_{Λ'}`
(see `idxSet`). -/
abbrev Coord (Λ' : Finset Λ) : Type := (Σ ℓ : Λ', Idx s × Fin ((M ℓ).dim)) → ℝ

/-- the coordinate vector of `y` in degree `α`: the element of `ℝ ⊗ ⊕_ℓ 𝔤_ℓ` with the `y`-coordinates
in the basis of the product model. -/
noncomputable def coordVec {Λ' : Finset Λ} (α : Idx s) :
    Coord M Λ' →ₗ[ℝ] ℝ ⊗[ℚ] (∀ ℓ : Λ', (M ℓ).L) :=
  (((piModel M Λ').basis).baseChange ℝ).repr.symm.toLinearMap ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (Fintype.card (Σ ℓ : Λ', Fin ((M ℓ).dim))))).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℝ ℝ
      (fun j : Fin (Fintype.card (Σ ℓ : Λ', Fin ((M ℓ).dim))) =>
        (⟨((Fintype.equivFin _).symm j).1, α, ((Fintype.equivFin _).symm j).2⟩ :
          Σ ℓ : Λ', Idx s × Fin ((M ℓ).dim)))

/-- the real coordinate space of `ℝ ⊗ U ⊆ 𝔞_ℝ ⊆ ⊕_α v^α (ℝ ⊗ L)` (in the basis of the product model): a
coordinate vector `y` lies in it iff for each `α` its degree-`α` part lies in `ℝ ⊗ U_α`. -/
noncomputable def coordSpace {Λ' : Finset Λ} (U : MGSub (piModel M Λ').filtration) :
    Submodule ℝ (Coord M Λ') :=
  ⨅ α : Idx s, (U.real α.1).comap (coordVec M α)

/-- NEW: the fixed ambient coordinates: zero-padded embedding `⊕_ℓ ℝ^{Idx × Fin dim_ℓ} ↪ ⊕_ℓ ℝ^d`,
chosen once (injective on each label). -/
structure Padding (d : ℕ) where
  emb : ∀ ℓ : Λ, (Idx s × Fin ((M ℓ).dim)) ↪ Fin d

noncomputable def Padding.ext {d : ℕ} (P : Padding M d) :
    ((Σ ℓ : Λ, Idx s × Fin ((M ℓ).dim)) → ℝ) →ₗ[ℝ] (Λ → Fin d → ℝ) where
  toFun x ℓ j := ∑ a, if P.emb ℓ a = j then x ⟨ℓ, a⟩ else 0
  map_add' := by
    intro x y
    funext ℓ j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  map_smul' := by
    intro c x
    funext ℓ j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-- functionals on `𝔞_{Λ'}` vanishing on `U`, extended by zero off `Λ'`, in the labelled coordinates. -/
noncomputable def annCoord {Λ' : Finset Λ} (U : MGSub (piModel M Λ').filtration) :
    Submodule ℝ ((Σ ℓ : Λ, Idx s × Fin ((M ℓ).dim)) → ℝ) where
  carrier := {x | (∀ j : (Σ ℓ : Λ, Idx s × Fin ((M ℓ).dim)), j.1 ∉ Λ' → x j = 0) ∧
      ∀ y ∈ coordSpace M U, ∑ j : (Σ ℓ : Λ', Idx s × Fin ((M ℓ).dim)), x ⟨j.1.1, j.2⟩ * y j = 0}
  add_mem' := by
    intro x y hx hy
    refine ⟨fun j hj => by simp [hx.1 j hj, hy.1 j hj], fun z hz => ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx.2 z hz, hy.2 z hz, add_zero]
  zero_mem' := by
    refine ⟨fun j _ => rfl, fun z _ => ?_⟩
    simp
  smul_mem' := by
    intro c x hx
    refine ⟨fun j hj => by simp [hx.1 j hj], fun z hz => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx.2 z hz, mul_zero]

/-- `L_e := U_e°` in the fixed coordinates `⊕_ℓ ℝ^d` of the statement: the functionals on the *coefficient
algebra* `𝔞_{Λ'}` (source: the dual of `𝔞`; here the coordinates `Idx s × ι` of `⊕_{1≤|α|≤s} v^α L`,
the full coefficient module, not only of `⊕_α v^α 𝔤_{|α|}`) that vanish on `ℝ ⊗ U`, extended by zero
off `Λ'` and padded.  Since `U_α ⊆ 𝔤_{|α|}`, this is the annihilator of `U` in the larger space
`⊕ v^α L`; the source statement for the smaller `𝔞` is implied (restriction of functionals). -/
noncomputable def annihilator {d : ℕ} (P : Padding M d) {Λ' : Finset Λ}
    (U : MGSub (piModel M Λ').filtration) : Submodule ℝ (Λ → Fin d → ℝ) :=
  Submodule.map (P.ext M) (annCoord M U)

/-- the labels `(i,u)` selected by a tuple -/
noncomputable def labelsOf {m : ℕ} {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (τ : MultilinearJumps.LabelTuple Ω) : Finset (Σ i, Ω i) :=
  Finset.univ.filter fun ℓ => τ ℓ.1 = some ℓ.2

/-- the first assertion of `SeparationStatement`: `L_e ⊆ ⊕_{i∈V} E_{i,u_i}` (extension by zero off the
tuple's labels; source line 270-273). -/
theorem annihilator_le_tupleCoordinates {m : ℕ} {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (M : (Σ i, Ω i) → LabelModel s) {d : ℕ} (P : Padding M d)
    (τ : MultilinearJumps.LabelTuple Ω) (U : MGSub (piModel M (labelsOf τ)).filtration) :
    annihilator M P U ≤ MultilinearJumps.tupleCoordinates d τ := by
  rintro _ ⟨z, hz, rfl⟩ ℓ hℓ
  have hz0 : ∀ a, z ⟨ℓ, a⟩ = 0 := fun a => hz.1 ⟨ℓ, a⟩ (by simpa [labelsOf] using hℓ)
  funext j
  simp [Padding.ext, hz0]

/-- The conclusions of `NS/n:sep#fix-label-paths` (source lines 308-315), the input of the later steps:
for every label an observable `obs ℓ c κ` for slope `c ∈ 𝒮` and copy `κ ∈ {1,2}` on the nilmanifold of
the product path `q_ℓ`, with
`ψ_ℓ(y₀ + v₀ + c_i v_κ) = obs ℓ c κ (q_ℓ(v)Γ)` for all `v ∈ ℤ³`. -/
structure LabelPaths {m : ℕ} {Ω : Fin m → Type} (S : Finset (Fin m → ℤ))
    (ψ : (i : Fin m) → Ω i → ℤ → ℝ) (y₀ : ℤ) (s : ℕ) (t : ℝ)
    (M : (Σ i, Ω i) → LabelModel s) (obs : ∀ ℓ : (Σ i, Ω i), S → Fin 2 → (M ℓ).D.Space → ℝ) : Prop where
  geometry : ∀ ℓ, (M ℓ).D.GeometryComplexityLE t
  obs_range : ∀ ℓ c κ x, 0 ≤ obs ℓ c κ x ∧ obs ℓ c κ x ≤ 1
  obs_regular : ∀ ℓ c κ, ObsRegular (M ℓ).D (Real.exp t) (fun _ x => (obs ℓ c κ x : ℂ))
  link : ∀ (ℓ : Σ i, Ω i) (c : S) (v : Var → ℤ),
    ψ ℓ.1 ℓ.2 (y₀ + v 0 + c.1 ℓ.1 * v 1) = obs ℓ c 0 ((M ℓ).q.point (M ℓ).D v) ∧
    ψ ℓ.1 ℓ.2 (y₀ + v 0 + c.1 ℓ.1 * v 2) = obs ℓ c 1 ((M ℓ).q.point (M ℓ).D v)

/-- a splitting witnessing a record (the data behind `MotionConcl`, kept explicit so that `U_e` can be
named and the annihilator `L_e` defined) -/
structure Witness {Λ : Type} [Fintype Λ] [DecidableEq Λ] {s : ℕ} (M : Λ → LabelModel s) (N : ℕ) (t : ℝ) where
  Λe : Finset Λ
  k : ℕ
  U : MGSub (piModel M Λe).filtration
  m : ℕ
  Sp : Splitting (piModel M Λe).basis (sides N (2 ^ k)) (Real.exp t) m U (qpi M Λe)
  E' : AMap (piModel M Λe).filtration
  m_pos : 0 < m
  m_le : (m : ℝ) ≤ Real.exp t
  height : U.HeightLE (piModel M Λe).basis t
  tau : Sp.E.IsTau (piModel M Λe).basis U E'
  visible : (Real.exp t)⁻¹ ≤ E'.visible (piModel M Λe).basis (sides N (2 ^ k))

end Labels

end MultilinearJumps.Nilseq
