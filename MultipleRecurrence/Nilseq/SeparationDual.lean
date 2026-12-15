module

public import MultipleRecurrence.Nilseq.SeparationCoord
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import MultipleRecurrence.Nilseq.ClosureModel
public import OAI.Combinatorics.Progressions.Estimates.SquarefreePermutationFiltration
public import MultipleRecurrence.Nilseq.LabelExt

/-! # Property N4 layer: Step 3, duality

Passing from the inclusion of annihilators `L_e ⊆ Σ_j L_{e_j}` (in the fixed padded coordinates) to
the inclusion `⋂_j U_j^{ext} ∩ layer ⊆ U_e^{ext}` of the real extended algebras on a common set of
labels (source line 331: "taking annihilators gives `⋂_j U_{e_j} ⊆ U_e`"). -/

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

/-- all coordinates, on all labels -/
abbrev GCoord : Type := Σ ℓ : Λ, Idx s × Fin ((M ℓ).dim)

/-- restriction of global coordinates to the labels of `Λ'` -/
def restr (Λ' : Finset Λ) (Y : GCoord M → ℝ) : Coord M Λ' := fun j => Y ⟨j.1.1, j.2⟩

theorem ext_injective {d : ℕ} (P : Padding M d) : Function.Injective (P.ext M) := by
  intro x y hxy
  funext ⟨ℓ, a⟩
  have := congrFun (congrFun hxy ℓ) (P.emb ℓ a)
  simp only [Padding.ext, LinearMap.coe_mk, AddHom.coe_mk] at this
  have key : ∀ z : GCoord M → ℝ,
      (∑ b, if P.emb ℓ b = P.emb ℓ a then z ⟨ℓ, b⟩ else 0) = z ⟨ℓ, a⟩ := by
    intro z
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [(P.emb ℓ).injective.ne hb]
    · simp
  rwa [key, key] at this

theorem sum_sub (Λ' : Finset Λ) (X Y : GCoord M → ℝ) (hX : ∀ j : GCoord M, j.1 ∉ Λ' → X j = 0) :
    ∑ j : (Σ ℓ : Λ', Idx s × Fin ((M ℓ).dim)), X ⟨j.1.1, j.2⟩ * Y ⟨j.1.1, j.2⟩ =
      ∑ j : GCoord M, X j * Y j := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  rw [Finset.sum_coe_sort Λ' (fun ℓ => ∑ a : Idx s × Fin ((M ℓ).dim), X ⟨ℓ, a⟩ * Y ⟨ℓ, a⟩)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro ℓ _ hℓ
  exact Finset.sum_eq_zero fun a _ => by rw [hX ⟨ℓ, a⟩ hℓ, zero_mul]

theorem repr_coordVec {Λ' : Finset Λ} (α : Idx s) (z : Coord M Λ') (ℓ : Λ') (i : Fin (M ℓ).dim) :
    ((piModel M Λ').basis.baseChange ℝ).repr (coordVec M α z) (bidx M Λ' ℓ i) = z ⟨ℓ, α, i⟩ := by
  have e : (Fintype.equivFin (Σ ℓ : Λ', Fin ((M ℓ).dim))).symm (bidx M Λ' ℓ i) = ⟨ℓ, i⟩ :=
    Equiv.symm_apply_apply _ _
  have hz : ∀ j, ((piModel M Λ').basis.baseChange ℝ).repr (coordVec M α z) j =
      z ⟨((Fintype.equivFin (Σ ℓ : Λ', Fin ((M ℓ).dim))).symm j).1, α,
        ((Fintype.equivFin (Σ ℓ : Λ', Fin ((M ℓ).dim))).symm j).2⟩ := by
    intro j
    simp [coordVec]
  rw [hz, e]

theorem mem_coordSpace_iff {Λ' : Finset Λ} (U : MGSub (piModel M Λ').filtration) (z : Coord M Λ') :
    z ∈ coordSpace M U ↔ ∀ β : Idx s, coordVec M β z ∈ U.real β.1 := by
  simp [coordSpace, Submodule.mem_iInf]

/-- the global coordinates of a real vector `x` in degree `α` -/
noncomputable def Ygl (Λ' : Finset Λ) (α : MultiIndex) (x : ℝ ⊗[ℚ] (∀ ℓ : Λ', (M ℓ).L)) :
    GCoord M → ℝ := fun j =>
  if hj : j.1 ∈ Λ' ∧ j.2.1.1 = α then
    ((piModel M Λ').basis.baseChange ℝ).repr x (bidx M Λ' ⟨j.1, hj.1⟩ j.2.2) else 0

theorem coordVec_Ygl {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (α : MultiIndex)
    (x : ℝ ⊗[ℚ] (∀ ℓ : Λ₂, (M ℓ).L)) (β : Idx s) :
    coordVec M β (restr M Λ₁ (Ygl M Λ₂ α x)) =
      if β.1 = α then realificationLieHom (projLie M h) x else 0 := by
  by_cases hβ : β.1 = α
  · simp only [hβ, ↓reduceIte]
    apply ext_repr M Λ₁
    intro ℓ i
    rw [repr_coordVec, repr_proj M Λ₁, W66A.realificationLieHom_eval_projLie,
      ← repr_proj M Λ₂ x ⟨ℓ.1, h ℓ.2⟩ i]
    simp [restr, Ygl, hβ, h ℓ.2]
  · simp only [hβ, ↓reduceIte]
    apply ext_repr M Λ₁
    intro ℓ i
    rw [repr_coordVec]
    simp [restr, Ygl, hβ]

theorem restr_mem_of_ann {d : ℕ} (P : Padding M d) {κ : Type} {Λe : Finset Λ} {Λk : κ → Finset Λ}
    (Ue : MGSub (piModel M Λe).filtration) (Uk : ∀ k, MGSub (piModel M (Λk k)).filtration)
    (hann : annihilator M P Ue ≤ ⨆ k, annihilator M P (Uk k))
    (Y : GCoord M → ℝ) (hY : ∀ k, restr M (Λk k) Y ∈ coordSpace M (Uk k)) :
    restr M Λe Y ∈ coordSpace M Ue := by
  classical
  have h1 : annCoord M Ue ≤ ⨆ k, annCoord M (Uk k) := by
    have := hann
    unfold annihilator at this
    rw [← Submodule.map_iSup, Submodule.map_le_map_iff_of_injective (ext_injective M P)] at this
    exact this
  by_contra hz
  obtain ⟨f, hf0, hfb⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  let xe : GCoord M → ℝ := fun j =>
    if h : j.1 ∈ Λe then
      f (fun k => if (⟨⟨j.1, h⟩, j.2⟩ : Σ ℓ : Λe, Idx s × Fin ((M ℓ).dim)) = k then 1 else 0)
    else 0
  have hxe : xe ∈ annCoord M Ue := by
    refine ⟨fun j hj => by simp [xe, hj], fun y hy => ?_⟩
    have hfy : f y = 0 := by
      have hm : f y ∈ (coordSpace M Ue).map f := ⟨y, hy, rfl⟩
      rw [hfb] at hm
      exact (Submodule.mem_bot ℝ).mp hm
    rw [LinearMap.pi_apply_eq_sum_univ f y] at hfy
    rw [← hfy]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (⟨⟨j.1.1, j.1.2⟩, j.2⟩ : Σ ℓ : Λe, Idx s × Fin ((M ℓ).dim)) = j := rfl
    simp only [xe, j.1.2, ↓reduceDIte, hj, smul_eq_mul, mul_comm]
  have h2 := h1 hxe
  have hpair : ∀ x ∈ ⨆ k, annCoord M (Uk k), ∑ j : GCoord M, x j * Y j = 0 := by
    intro x hx
    refine Submodule.iSup_induction _ (motive := fun x => ∑ j, x j * Y j = 0) hx ?_ ?_ ?_
    · intro k x hx
      rw [← sum_sub M (Λk k) x Y hx.1]
      exact hx.2 _ (hY k)
    · simp
    · intro x y hx hy
      simp [add_mul, Finset.sum_add_distrib, hx, hy]
  have h3 := hpair xe h2
  rw [← sum_sub M Λe xe Y (fun j hj => by simp [xe, hj])] at h3
  apply hf0
  rw [LinearMap.pi_apply_eq_sum_univ f]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h3
  have hj : (⟨⟨j.1.1, j.1.2⟩, j.2⟩ : Σ ℓ : Λe, Idx s × Fin ((M ℓ).dim)) = j := rfl
  simp only [xe, j.1.2, ↓reduceDIte, hj, smul_eq_mul, restr, mul_comm]

/-- the duality step: on the labels `Λs ⊇ Λe, Λ_k`, a real vector of the layer lying in every extended
`U_k` lies in the extended `U_e` as soon as `L_e ⊆ Σ_k L_k`. -/
theorem duality {d : ℕ} (P : Padding M d) {κ : Type} {Λe Λs : Finset Λ} {Λk : κ → Finset Λ}
    (he : Λe ⊆ Λs) (hk : ∀ k, Λk k ⊆ Λs)
    (Ue : MGSub (piModel M Λe).filtration) (Uk : ∀ k, MGSub (piModel M (Λk k)).filtration)
    (hann : annihilator M P Ue ≤ ⨆ k, annihilator M P (Uk k))
    (α : MultiIndex) (hα : α ≠ 0) (x : ℝ ⊗[ℚ] (∀ ℓ : Λs, (M ℓ).L))
    (hxl : x ∈ ((piModel M Λs).filtration.layer (deg α)).baseChange ℝ)
    (hx : ∀ k, x ∈ (extendLabels M (hk k) (Uk k)).real α) :
    x ∈ (extendLabels M he Ue).real α := by
  by_cases hmem : α ∈ idxSet s
  · let β0 : Idx s := ⟨α, hmem⟩
    have hY : ∀ k, restr M (Λk k) (Ygl M Λs α x) ∈ coordSpace M (Uk k) := by
      intro k
      rw [mem_coordSpace_iff]
      intro β
      rw [coordVec_Ygl M (hk k)]
      by_cases hβ : β.1 = α
      · simp only [hβ, ↓reduceIte]
        exact ((W66A.mem_real_extendLabels M (hk k) (Uk k) α hα x).mp (hx k)).2
      · simp only [hβ, ↓reduceIte]
        exact Submodule.zero_mem _
    have := restr_mem_of_ann M P Ue Uk hann _ hY
    rw [mem_coordSpace_iff] at this
    have h0 := this β0
    rw [coordVec_Ygl M he] at h0
    simp only [β0, ↓reduceIte] at h0
    exact (W66A.mem_real_extendLabels M he Ue α hα x).mpr ⟨hxl, h0⟩
  · have hdeg : s < deg α := by
      by_contra hle
      apply hmem
      simp only [idxSet, Finset.mem_filter]
      exact ⟨ClosureAux.mem_idxBox_of_deg_le (not_lt.mp hle), hα, not_lt.mp hle⟩
    have hbot : (piModel M Λs).filtration.layer (deg α) = ⊥ :=
      NilpotentLieFiltration.layer_eq_bot_above_step _ hdeg
    rw [hbot, Submodule.baseChange_bot, Submodule.mem_bot] at hxl
    rw [hxl]
    exact Submodule.zero_mem _

end
end W72A

end MultilinearJumps.Nilseq

end
