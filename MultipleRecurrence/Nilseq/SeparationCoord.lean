module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import MultipleRecurrence.Nilseq.LabelExt
public import MultipleRecurrence.Nilseq.TauExists
public import MultipleRecurrence.Nilseq.CompatGroup

/-! # Property N4 layer: Step 3, coordinates of the label products

Coordinates of the product models `piModel M Λ'` in terms of the label models, the inclusion
`inclLabels` of a smaller set of labels into a larger one (the section of `restrictLabels`), and the
transfer of normalization, slowness, rationality and splittings along both maps.  Used by
`n4_separation_argument` (`NS/n:sep#separation-argument`). -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace W72A

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {s : ℕ} (M : Λ → LabelModel s)

/-- the index of the basis coordinate `(ℓ, i)` of the product model over `Λ'` -/
noncomputable def bidx (Λ' : Finset Λ) (ℓ : Λ') (i : Fin (M ℓ).dim) :
    Fin (Fintype.card (Σ ℓ : Λ', Fin ((M ℓ).dim))) := Fintype.equivFin _ ⟨ℓ, i⟩

theorem exists_bidx (Λ' : Finset Λ) (ι : Fin (Fintype.card (Σ ℓ : Λ', Fin ((M ℓ).dim)))) :
    ∃ (ℓ : Λ') (i : Fin (M ℓ).dim), ι = bidx M Λ' ℓ i :=
  ⟨((Fintype.equivFin _).symm ι).1, ((Fintype.equivFin _).symm ι).2, by simp [bidx]⟩

theorem repr_rat (Λ' : Finset Λ) (v : ∀ ℓ : Λ', (M ℓ).L) (ℓ : Λ') (i : Fin (M ℓ).dim) :
    (piModel M Λ').basis.repr v (bidx M Λ' ℓ i) = (M ℓ).D.basis.repr (v ℓ) i := by
  change ((Pi.basis (fun ℓ : Λ' => (M ℓ).D.basis)).reindex (Fintype.equivFin _)).repr v _ = _
  rw [Module.Basis.repr_reindex_apply]
  simp [bidx]

theorem repr_proj (Λ' : Finset Λ) (x : ℝ ⊗[ℚ] (∀ ℓ : Λ', (M ℓ).L)) (ℓ : Λ') (i : Fin (M ℓ).dim) :
    ((piModel M Λ').basis.baseChange ℝ).repr x (bidx M Λ' ℓ i) =
      ((M ℓ).D.basis.baseChange ℝ).repr (realificationLieHom (liePiEval (R := ℚ) ℓ) x) i := by
  induction x using TensorProduct.inductionOn with
  | tmul r f =>
    rw [Module.Basis.baseChange_repr_tmul]
    change _ = ((M ℓ).D.basis.baseChange ℝ).repr (r ⊗ₜ[ℚ] f ℓ) i
    rw [Module.Basis.baseChange_repr_tmul, repr_rat]
  | add x y hx hy => simp [hx, hy]

/-- a vector of `ℝ ⊗ ∏ L_ℓ` is determined by its coordinates `(ℓ, i)` -/
theorem ext_repr (Λ' : Finset Λ) {x y : ℝ ⊗[ℚ] (∀ ℓ : Λ', (M ℓ).L)}
    (h : ∀ (ℓ : Λ') (i : Fin (M ℓ).dim), ((piModel M Λ').basis.baseChange ℝ).repr x (bidx M Λ' ℓ i) =
      ((piModel M Λ').basis.baseChange ℝ).repr y (bidx M Λ' ℓ i)) : x = y := by
  apply ((piModel M Λ').basis.baseChange ℝ).repr.injective
  ext ι
  obtain ⟨ℓ, i, rfl⟩ := exists_bidx M Λ' ι
  exact h ℓ i

/-! ### the inclusion of labels -/

/-- the Lie inclusion `⊕_{Λ₁} 𝔤_ℓ → ⊕_{Λ₂} 𝔤_ℓ` (zero on the labels not in `Λ₁`) -/
noncomputable def inclLie {Λ₁ Λ₂ : Finset Λ} (_h : Λ₁ ⊆ Λ₂) :
    (∀ ℓ : Λ₁, (M ℓ).L) →ₗ⁅ℚ⁆ (∀ ℓ : Λ₂, (M ℓ).L) where
  toFun x ℓ' := if h' : ℓ'.1 ∈ Λ₁ then x ⟨ℓ'.1, h'⟩ else 0
  map_add' x y := by
    funext ℓ'
    by_cases h' : ℓ'.1 ∈ Λ₁ <;> simp [h']
  map_smul' c x := by
    funext ℓ'
    by_cases h' : ℓ'.1 ∈ Λ₁ <;> simp [h']
  map_lie' {x y} := by
    funext ℓ'
    by_cases h' : ℓ'.1 ∈ Λ₁ <;> simp [h']

theorem inclLie_apply {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (x : ∀ ℓ : Λ₁, (M ℓ).L) (ℓ' : Λ₂) :
    inclLie M h x ℓ' = if h' : ℓ'.1 ∈ Λ₁ then x ⟨ℓ'.1, h'⟩ else 0 := rfl

theorem projLie_inclLie {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (x : ∀ ℓ : Λ₁, (M ℓ).L) :
    projLie M h (inclLie M h x) = x := by
  funext ℓ
  change inclLie M h x ⟨ℓ.1, h ℓ.2⟩ = x ℓ
  rw [inclLie_apply]
  simp

theorem realif_proj_incl {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (x : ℝ ⊗[ℚ] (∀ ℓ : Λ₁, (M ℓ).L)) :
    realificationLieHom (projLie M h) (realificationLieHom (inclLie M h) x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r f =>
    change r ⊗ₜ[ℚ] projLie M h (inclLie M h f) = r ⊗ₜ[ℚ] f
    rw [projLie_inclLie]
  | add x y hx hy => simp [hx, hy]

theorem realif_eval_incl {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (ℓ' : Λ₂)
    (x : ℝ ⊗[ℚ] (∀ ℓ : Λ₁, (M ℓ).L)) :
    realificationLieHom (liePiEval (R := ℚ) ℓ') (realificationLieHom (inclLie M h) x) =
      if h' : ℓ'.1 ∈ Λ₁ then realificationLieHom (liePiEval (R := ℚ) (⟨ℓ'.1, h'⟩ : Λ₁)) x else 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r f =>
    by_cases h' : ℓ'.1 ∈ Λ₁
    · simp only [h', dite_true]
      change r ⊗ₜ[ℚ] inclLie M h f ℓ' = r ⊗ₜ[ℚ] f ⟨ℓ'.1, h'⟩
      rw [inclLie_apply]; simp [h']
    · simp only [h', dite_false]
      change r ⊗ₜ[ℚ] inclLie M h f ℓ' = 0
      rw [inclLie_apply]; simp [h']
  | add x y hx hy => split_ifs <;> simp_all

/-- NEW: the inclusion of `𝒜`'s for a smaller set of labels (zero on the missing labels); a section of
`restrictLabels`. -/
noncomputable def inclLabels {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) :
    AMap (piModel M Λ₁).filtration →* AMap (piModel M Λ₂).filtration :=
  NilpotentLieFiltration.realPolynomialGroupMap
    (NilpotentLieFiltration.pi (fun ℓ : Λ₁ => (M ℓ).D.filtration))
    (NilpotentLieFiltration.pi (fun ℓ : Λ₂ => (M ℓ).D.filtration))
    (inclLie M h)
    (fun j x hx => by
      rw [NilpotentLieFiltration.mem_pi_layer] at hx ⊢
      intro ℓ'
      rw [inclLie_apply]
      by_cases h' : ℓ'.1 ∈ Λ₁
      · simp only [h', dite_true]; exact hx ⟨ℓ'.1, h'⟩
      · simp only [h', dite_false]; exact Submodule.zero_mem _) (fun _ : Var => 1)

theorem inclLabels_coef {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (g : AMap (piModel M Λ₁).filtration)
    (α : MultiIndex) :
    coefficients (inclLabels M h g).log α =
      realificationLieHom (inclLie M h) (coefficients g.log α) := by
  change coefficients (VectorPolynomial.map
    ((realificationLieHom (inclLie M h)).toLinearMap.restrictScalars ℚ) g.log) α = _
  rw [coefficients_map]
  rfl

theorem restrictLabels_inclLabels {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂)
    (g : AMap (piModel M Λ₁).filtration) : restrictLabels M h (inclLabels M h g) = g := by
  apply W66A.AMap_ext'
  intro α
  rw [restrictLabels_coef, inclLabels_coef, realif_proj_incl]

/-! ### coordinates of restricted and included maps -/

/-- the coordinate of `restrictLabels` -/
theorem coef_restrict {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (g : AMap (piModel M Λ₂).filtration)
    (α : MultiIndex) (ℓ : Λ₁) (i : Fin (M ℓ).dim) :
    (restrictLabels M h g).coef (piModel M Λ₁).basis α (bidx M Λ₁ ℓ i) =
      g.coef (piModel M Λ₂).basis α (bidx M Λ₂ ⟨ℓ.1, h ℓ.2⟩ i) := by
  unfold AMap.coef
  rw [restrictLabels_coef, repr_proj M Λ₁, W66A.realificationLieHom_eval_projLie,
    repr_proj M Λ₂ _ ⟨ℓ.1, h ℓ.2⟩ i]

theorem coef_incl_mem {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (g : AMap (piModel M Λ₁).filtration)
    (α : MultiIndex) (ℓ : Λ₂) (hℓ : ℓ.1 ∈ Λ₁) (i : Fin (M ℓ).dim) :
    (inclLabels M h g).coef (piModel M Λ₂).basis α (bidx M Λ₂ ℓ i) =
      g.coef (piModel M Λ₁).basis α (bidx M Λ₁ ⟨ℓ.1, hℓ⟩ i) := by
  unfold AMap.coef
  rw [inclLabels_coef, repr_proj M Λ₂, realif_eval_incl]
  simp only [hℓ, ↓reduceDIte]
  rw [repr_proj M Λ₁ _ ⟨ℓ.1, hℓ⟩ i]

theorem coef_incl_notMem {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (g : AMap (piModel M Λ₁).filtration)
    (α : MultiIndex) (ℓ : Λ₂) (hℓ : ℓ.1 ∉ Λ₁) (i : Fin (M ℓ).dim) :
    (inclLabels M h g).coef (piModel M Λ₂).basis α (bidx M Λ₂ ℓ i) = 0 := by
  unfold AMap.coef
  rw [inclLabels_coef, repr_proj M Λ₂, realif_eval_incl]
  simp only [hℓ, ↓reduceDIte]
  simp


theorem qpi_normalized (Λ' : Finset Λ) : (qpi M Λ').Normalized := by
  unfold AMap.Normalized
  apply W66A.pi_ext_real
  intro ℓ
  rw [qpi_coefficient M Λ' ℓ 0]
  exact ((M ℓ).q_norm).trans (map_zero _).symm

theorem normalized_restrict {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) {g : AMap (piModel M Λ₂).filtration}
    (hg : g.Normalized) : (restrictLabels M h g).Normalized := by
  unfold AMap.Normalized at *
  rw [restrictLabels_coef, hg, map_zero]

theorem normalized_incl {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) {g : AMap (piModel M Λ₁).filtration}
    (hg : g.Normalized) : (inclLabels M h g).Normalized := by
  unfold AMap.Normalized at *
  rw [inclLabels_coef, hg, map_zero]

theorem normalized_of_inExp {Λ' : Finset Λ} {U : MGSub (piModel M Λ').filtration}
    {g : AMap (piModel M Λ').filtration} (hg : g.InExp U) : g.Normalized :=
  (TauAux.normalized_iff_vanish g).mpr (TauAux.vanish_of_inExp U hg)

/-- the index of the restricted coordinate -/
noncomputable def restrIdx {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂)
    (ι : Fin (Fintype.card (Σ ℓ : Λ₁, Fin ((M ℓ).dim)))) :
    Fin (Fintype.card (Σ ℓ : Λ₂, Fin ((M ℓ).dim))) :=
  Fintype.equivFin _ (Sigma.map (fun ℓ : Λ₁ => (⟨ℓ.1, h ℓ.2⟩ : Λ₂)) (fun _ i => i)
    ((Fintype.equivFin _).symm ι))

theorem coef_restrict' {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (g : AMap (piModel M Λ₂).filtration)
    (α : MultiIndex) (ι : Fin (Fintype.card (Σ ℓ : Λ₁, Fin ((M ℓ).dim)))) :
    (restrictLabels M h g).coef (piModel M Λ₁).basis α ι =
      g.coef (piModel M Λ₂).basis α (restrIdx M h ι) := by
  obtain ⟨ℓ, i, rfl⟩ := exists_bidx M Λ₁ ι
  rw [coef_restrict]
  simp [restrIdx, bidx]
  rfl

theorem monomialScale_pos {A : Var → ℝ} (hA : ∀ i, 0 < A i) (α : MultiIndex) :
    0 < monomialScale A α := Finset.prod_pos (fun j _ => pow_pos (hA j) _)

/-- restriction of a splitting to a smaller set of labels -/
noncomputable def splitRestrict {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) {A : Var → ℝ} {B : ℝ} {m : ℕ}
    (U₁ : MGSub (piModel M Λ₁).filtration) (U₂ : MGSub (piModel M Λ₂).filtration)
    (hU : ∀ α, U₂.U α ≤ (extendLabels M h U₁).U α)
    (Sp : Splitting (piModel M Λ₂).basis A B m U₂ (qpi M Λ₂)) :
    Splitting (piModel M Λ₁).basis A B m U₁ (qpi M Λ₁) where
  E := restrictLabels M h Sp.E
  Φ := restrictLabels M h Sp.Φ
  R := restrictLabels M h Sp.R
  mul_eq := by rw [← map_mul, ← map_mul, Sp.mul_eq, restrictLabels_qpi]
  E_norm := normalized_restrict M h Sp.E_norm
  R_norm := normalized_restrict M h Sp.R_norm
  slow := by
    intro α ι
    rw [coef_restrict']
    exact Sp.slow α _
  mid := by
    have hn : Sp.Φ.Normalized := normalized_of_inExp M Sp.mid
    rw [← inExp_extendLabels M h U₁ Sp.Φ hn]
    intro α
    exact Submodule.baseChange_mono ℝ (hU α) (Sp.mid α)
  rat := by
    refine ⟨Sp.rat.1, ?_⟩
    obtain ⟨z, hz⟩ := Sp.rat.2
    refine ⟨fun p => z (p.1, restrIdx M h p.2), ?_⟩
    funext p
    have := congrFun hz (p.1, restrIdx M h p.2)
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [coef_restrict']
    exact this

theorem normalized_mul {L : Type*} [LieRing L] [LieAlgebra ℚ L] {n : ℕ} {F : NilpotentLieFiltration L n}
    {g h : AMap F} (hg : g.Normalized) (hh : h.Normalized) : (g * h).Normalized :=
  (TauAux.normalized_iff_vanish _).mpr
    (TauAux.vanish_mul ((TauAux.normalized_iff_vanish g).mp hg) ((TauAux.normalized_iff_vanish h).mp hh))

theorem normalized_inv {L : Type*} [LieRing L] [LieAlgebra ℚ L] {n : ℕ} {F : NilpotentLieFiltration L n}
    {g : AMap F} (hg : g.Normalized) : (g⁻¹).Normalized :=
  (TauAux.normalized_iff_vanish _).mpr
    (fun β hβ => by
      rw [CompatAux.coefficients_inv, (TauAux.normalized_iff_vanish g).mp hg β hβ, neg_zero])

theorem coef_one {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {n : ℕ}
    {F : NilpotentLieFiltration L n} (b : Module.Basis ι ℚ L) (α : MultiIndex) (i : ι) :
    (1 : AMap F).coef b α i = 0 := by
  have : coefficients (1 : AMap F).log α = 0 := by
    change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α = 0
    simp
  simp [AMap.coef, this]

/-- the partial inverse of the inclusion of coordinates -/
noncomputable def incIdx {Λ₁ Λ₂ : Finset Λ} (_h : Λ₁ ⊆ Λ₂) (x : Σ ℓ : Λ₂, Fin ((M ℓ).dim)) :
    Option (Σ ℓ : Λ₁, Fin ((M ℓ).dim)) :=
  if h' : x.1.1 ∈ Λ₁ then some ⟨⟨x.1.1, h'⟩, x.2⟩ else none

theorem incIdx_bidx_mem {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (ℓ : Λ₂) (hℓ : ℓ.1 ∈ Λ₁) (i : Fin (M ℓ).dim) :
    incIdx M h ((Fintype.equivFin _).symm (bidx M Λ₂ ℓ i)) = some ⟨⟨ℓ.1, hℓ⟩, i⟩ := by
  rw [bidx, Equiv.symm_apply_apply]
  simp [incIdx, hℓ]

theorem incIdx_bidx_notMem {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (ℓ : Λ₂) (hℓ : ℓ.1 ∉ Λ₁) (i : Fin (M ℓ).dim) :
    incIdx M h ((Fintype.equivFin _).symm (bidx M Λ₂ ℓ i)) = none := by
  rw [bidx, Equiv.symm_apply_apply]
  simp [incIdx, hℓ]

/-- extension of a splitting to a larger set of labels (zero on the missing labels, `Φ = q` there) -/
noncomputable def splitExtend {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) {A : Var → ℝ} {B : ℝ} {m : ℕ}
    (hA : ∀ i, 0 < A i) (hB : 0 ≤ B) (U₁ : MGSub (piModel M Λ₁).filtration)
    (Sp : Splitting (piModel M Λ₁).basis A B m U₁ (qpi M Λ₁)) :
    Splitting (piModel M Λ₂).basis A B m (extendLabels M h U₁) (qpi M Λ₂) where
  E := inclLabels M h Sp.E
  Φ := (inclLabels M h Sp.E)⁻¹ * qpi M Λ₂ * (inclLabels M h Sp.R)⁻¹
  R := inclLabels M h Sp.R
  mul_eq := by simp [mul_assoc]
  E_norm := normalized_incl M h Sp.E_norm
  R_norm := normalized_incl M h Sp.R_norm
  slow := by
    intro α ι
    obtain ⟨ℓ, i, rfl⟩ := exists_bidx M Λ₂ ι
    by_cases hℓ : ℓ.1 ∈ Λ₁
    · rw [coef_incl_mem M h _ α ℓ hℓ]
      exact Sp.slow α _
    · rw [coef_incl_notMem M h _ α ℓ hℓ]
      simp only [abs_zero]
      exact div_nonneg hB (monomialScale_pos hA α).le
  mid := by
    have hn : ((inclLabels M h Sp.E)⁻¹ * qpi M Λ₂ * (inclLabels M h Sp.R)⁻¹).Normalized :=
      normalized_mul (normalized_mul (normalized_inv (normalized_incl M h Sp.E_norm))
        (qpi_normalized M Λ₂)) (normalized_inv (normalized_incl M h Sp.R_norm))
    rw [inExp_extendLabels M h U₁ _ hn]
    have hΦ : Sp.Φ = Sp.E⁻¹ * qpi M Λ₁ * Sp.R⁻¹ := by
      have h1 : Sp.Φ = Sp.E⁻¹ * (Sp.E * Sp.Φ * Sp.R) * Sp.R⁻¹ := by simp [mul_assoc]
      rwa [Sp.mul_eq] at h1
    rw [map_mul, map_mul, map_inv, map_inv, restrictLabels_inclLabels, restrictLabels_inclLabels,
      restrictLabels_qpi, ← hΦ]
    exact Sp.mid
  rat := by
    refine ⟨Sp.rat.1, ?_⟩
    obtain ⟨z, hz⟩ := Sp.rat.2
    classical
    refine ⟨fun p => ((incIdx M h ((Fintype.equivFin _).symm p.2)).elim 0
      (fun y => z (p.1, Fintype.equivFin _ y))), ?_⟩
    funext p
    obtain ⟨α, ι⟩ := p
    obtain ⟨ℓ, i, rfl⟩ := exists_bidx M Λ₂ ι
    by_cases hℓ : ℓ.1 ∈ Λ₁
    · have := congrFun hz (α, bidx M Λ₁ ⟨ℓ.1, hℓ⟩ i)
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [incIdx_bidx_mem M h ℓ hℓ i]
      have h2 := coef_incl_mem M h Sp.R α ℓ hℓ i
      simp only [bidx] at h2 this ⊢
      rw [h2]
      exact this
    · dsimp only
      rw [incIdx_bidx_notMem M h ℓ hℓ i]
      have h2 := coef_incl_notMem M h Sp.R α ℓ hℓ i
      simp [h2]

/-- the trivial splitting `1 · q · 1` of a map in `exp U` -/
noncomputable def splitTrivial {Λ' : Finset Λ} {A : Var → ℝ} {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i, 0 < A i)
    (U : MGSub (piModel M Λ').filtration) (hq : (qpi M Λ').InExp U) :
    Splitting (piModel M Λ').basis A B 1 U (qpi M Λ') where
  E := 1
  Φ := qpi M Λ'
  R := 1
  mul_eq := by simp
  E_norm := normalized_of_inExp M (U := U) (fun α => by
    change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] _)) α ∈ _
    simp)
  R_norm := normalized_of_inExp M (U := U) (fun α => by
    change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] _)) α ∈ _
    simp)
  slow := by
    intro α ι
    rw [coef_one]
    simp only [abs_zero]
    exact div_nonneg hB (monomialScale_pos hA α).le
  mid := hq
  rat := by
    refine ⟨Nat.one_pos, ⟨fun _ => 0, ?_⟩⟩
    funext p
    simp [coef_one]

section SplitMono
variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {n : ℕ}
  {F : NilpotentLieFiltration L n} {b : Module.Basis ι ℚ L} {U : MGSub F} {q : AMap F}

/-- relax the slowness bound of a splitting -/
def splitRelax {A : Var → ℝ} {B B' : ℝ} {m : ℕ} (hA : ∀ i, 0 < A i) (hB : B ≤ B')
    (Sp : Splitting b A B m U q) : Splitting b A B' m U q :=
  { Sp with
    slow := fun α i => (Sp.slow α i).trans
      (div_le_div_of_nonneg_right hB (monomialScale_pos hA α).le) }

/-- decrease the sides of a splitting -/
def splitMonoSides {A A' : Var → ℝ} {B : ℝ} {m : ℕ} (hA' : ∀ i, 0 < A' i) (hle : ∀ i, A' i ≤ A i)
    (Sp : Splitting b A B m U q) : Splitting b A' B m U q :=
  { Sp with slow := Sp.slow.mono_sides hA' hle }

theorem splitRelax_E {A : Var → ℝ} {B B' : ℝ} {m : ℕ} (hA : ∀ i, 0 < A i) (hB : B ≤ B')
    (Sp : Splitting b A B m U q) : (splitRelax hA hB Sp).E = Sp.E := rfl

theorem splitMonoSides_E {A A' : Var → ℝ} {B : ℝ} {m : ℕ} (hA' : ∀ i, 0 < A' i)
    (hle : ∀ i, A' i ≤ A i) (Sp : Splitting b A B m U q) : (splitMonoSides hA' hle Sp).E = Sp.E := rfl

end SplitMono

end
end W72A

end MultilinearJumps.Nilseq

end
