module

public import MultipleRecurrence.Nilseq.ClosureVisible
public import MultipleRecurrence.Nilseq.TauBracket

/-!
# Normal representative `τ_U`: Euclidean projections and degree slices

* `cvec`, `vnorm`, `proj`: the coordinates of `ℝ ⊗ L` in the basis `b`, the Euclidean norm, and the
  orthogonal projection onto a real subspace (a contraction of `vnorm`).
* `isPerp_iff`: `IsPerp` means orthogonality to the real span `U.real α`.
* `sliceA`, `addSlice`: adapted maps with prescribed coefficients in a single total degree.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace TauAux

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L)

/-- the coordinates of `ℝ ⊗ L` in the Euclidean space of the basis `b` -/
noncomputable def cvec : (ℝ ⊗[ℚ] L) ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
  ((b.baseChange ℝ).equivFun).trans (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm

theorem cvec_apply (v : ℝ ⊗[ℚ] L) (i : ι) : cvec b v i = (b.baseChange ℝ).repr v i := rfl

/-- Euclidean norm of the coordinates -/
noncomputable def vnorm (v : ℝ ⊗[ℚ] L) : ℝ := ‖cvec b v‖

theorem vnorm_eq (v : ℝ ⊗[ℚ] L) :
    vnorm b v = Real.sqrt (∑ i, ((b.baseChange ℝ).repr v i) ^ 2) := by
  unfold vnorm
  rw [EuclideanSpace.norm_eq]
  simp [cvec_apply, sq_abs]

theorem vnorm_nonneg (v : ℝ ⊗[ℚ] L) : 0 ≤ vnorm b v := norm_nonneg _

theorem vnorm_add_le (v w : ℝ ⊗[ℚ] L) : vnorm b (v + w) ≤ vnorm b v + vnorm b w := by
  unfold vnorm
  rw [map_add]
  exact norm_add_le _ _

theorem vnorm_sub_le (v w : ℝ ⊗[ℚ] L) : vnorm b (v - w) ≤ vnorm b v + vnorm b w := by
  unfold vnorm
  rw [map_sub]
  exact norm_sub_le _ _

theorem abs_repr_le_vnorm (v : ℝ ⊗[ℚ] L) (i : ι) : |(b.baseChange ℝ).repr v i| ≤ vnorm b v := by
  rw [vnorm_eq]
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => ((b.baseChange ℝ).repr v j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem vnorm_le_sum (v : ℝ ⊗[ℚ] L) : vnorm b v ≤ ∑ i, |(b.baseChange ℝ).repr v i| := by
  rw [vnorm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => |(b.baseChange ℝ).repr v i|) (fun _ _ => abs_nonneg _)
  simpa only [sq_abs] using this

theorem inner_cvec (v w : ℝ ⊗[ℚ] L) :
    inner ℝ (cvec b v) (cvec b w) = ∑ i, (b.baseChange ℝ).repr v i * (b.baseChange ℝ).repr w i := by
  simp [PiLp.inner_apply, cvec_apply, mul_comm]

/-- the orthogonal projection onto a real subspace, in the coordinates of `b` -/
noncomputable def proj (K : Submodule ℝ (ℝ ⊗[ℚ] L)) (x : ℝ ⊗[ℚ] L) : ℝ ⊗[ℚ] L :=
  (cvec b).symm ((K.map (cvec b).toLinearMap).starProjection (cvec b x))

theorem proj_mem (K : Submodule ℝ (ℝ ⊗[ℚ] L)) (x : ℝ ⊗[ℚ] L) : proj b K x ∈ K := by
  have h := Submodule.starProjection_apply_mem (K.map (cvec b).toLinearMap) (cvec b x)
  obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.mp h
  have : y = proj b K x := by
    apply (cvec b).injective
    rw [proj, LinearEquiv.apply_symm_apply]
    exact hy'
  rwa [← this]

theorem proj_perp (K : Submodule ℝ (ℝ ⊗[ℚ] L)) (x : ℝ ⊗[ℚ] L) {k : ℝ ⊗[ℚ] L} (hk : k ∈ K) :
    ∑ i, (b.baseChange ℝ).repr k i * (b.baseChange ℝ).repr (x - proj b K x) i = 0 := by
  rw [← inner_cvec]
  have h := Submodule.starProjection_inner_eq_zero (K := K.map (cvec b).toLinearMap) (cvec b x)
    (cvec b k) (Submodule.mem_map_of_mem hk)
  rw [real_inner_comm]
  simpa [proj] using h

theorem vnorm_proj_le (K : Submodule ℝ (ℝ ⊗[ℚ] L)) (x : ℝ ⊗[ℚ] L) :
    vnorm b (proj b K x) ≤ vnorm b x := by
  unfold vnorm proj
  rw [LinearEquiv.apply_symm_apply]
  exact Submodule.norm_starProjection_apply_le _ _

theorem vnorm_sub_proj_le (K : Submodule ℝ (ℝ ⊗[ℚ] L)) (x : ℝ ⊗[ℚ] L) :
    vnorm b (x - proj b K x) ≤ vnorm b x := by
  unfold vnorm proj
  rw [map_sub, LinearEquiv.apply_symm_apply]
  have := Submodule.norm_starProjection_apply_le (K.map (cvec b).toLinearMap)ᗮ (cvec b x)
  rwa [Submodule.starProjection_orthogonal_val] at this

theorem eq_zero_of_mem_of_perp (K : Submodule ℝ (ℝ ⊗[ℚ] L)) {y z : ℝ ⊗[ℚ] L} (hy : y ∈ K)
    (hz : ∀ k ∈ K, ∑ i, (b.baseChange ℝ).repr k i * (b.baseChange ℝ).repr z i = 0)
    (h : y + z = 0) : y = 0 ∧ z = 0 := by
  have hz' : z = -y := eq_neg_of_add_eq_zero_right h
  have h1 := hz y hy
  rw [hz', map_neg] at h1
  have h2 : ∑ i, ((b.baseChange ℝ).repr y i) ^ 2 = 0 := by
    simp only [Finsupp.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h1
    simpa [sq] using h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h2
  have hy0 : y = 0 := by
    apply (b.baseChange ℝ).ext_elem
    intro i
    have := h3 i (Finset.mem_univ i)
    simpa using this
  exact ⟨hy0, by rw [hz', hy0, neg_zero]⟩
end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι]

/-- an adapted map with prescribed logarithm -/
noncomputable def mkA (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L))
    (h : ∀ β, coefficients p β ∈ F.realification.layer (deg β)) : AMap F :=
  ⟨⟨p, (mem_adapted_iff p).mpr h⟩⟩

theorem mkA_log (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L))
    (h : ∀ β, coefficients p β ∈ F.realification.layer (deg β)) : (mkA p h : AMap F).log = p := rfl

theorem coefficients_log_mem (g : AMap F) (β : MultiIndex) :
    coefficients g.log β ∈ F.realification.layer (deg β) :=
  (mem_adapted_iff _).mp g.coord.property β

/-- the monomials of degree exactly `n` with prescribed coefficients -/
noncomputable def slicePoly (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L) :
    VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L) :=
  ∑ α ∈ (idxBox n).filter (fun α => deg α = n), monomial α (c α)

theorem coefficients_slicePoly (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L) (β : MultiIndex) :
    coefficients (slicePoly n c) β = if deg β = n then c β else 0 := by
  classical
  unfold slicePoly
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [coefficients_monomial, Finsupp.single_apply]
  by_cases h : deg β = n
  · have hmem : β ∈ (idxBox n).filter (fun α => deg α = n) :=
      Finset.mem_filter.mpr ⟨ClosureAux.mem_idxBox_of_deg_le h.le, h⟩
    rw [Finset.sum_ite_eq' _ β]
    simp [hmem, h]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun α hα => ?_
    have : α ≠ β := by
      rintro rfl
      exact h (Finset.mem_filter.mp hα).2
    simp only [this, ↓reduceIte]

/-- `g` plus the degree-`n` slice with coefficients `c` -/
noncomputable def addSlice (g : AMap F) (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L)
    (hc : ∀ β, c β ∈ F.realification.layer (deg β)) : AMap F :=
  mkA (g.log + slicePoly n c) (by
    intro β
    rw [map_add, Finsupp.add_apply, coefficients_slicePoly]
    refine Submodule.add_mem _ (coefficients_log_mem g β) ?_
    split_ifs
    · exact hc β
    · exact Submodule.zero_mem _)

theorem coefficients_addSlice (g : AMap F) (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L)
    (hc : ∀ β, c β ∈ F.realification.layer (deg β)) (β : MultiIndex) :
    coefficients (addSlice g n c hc).log β =
      coefficients g.log β + if deg β = n then c β else 0 := by
  change coefficients (g.log + slicePoly n c) β = _
  rw [map_add, Finsupp.add_apply, coefficients_slicePoly]

/-- the slice alone -/
noncomputable def sliceA (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L)
    (hc : ∀ β, c β ∈ F.realification.layer (deg β)) : AMap F :=
  mkA (slicePoly n c) (by
    intro β
    rw [coefficients_slicePoly]
    split_ifs
    · exact hc β
    · exact Submodule.zero_mem _)

theorem coefficients_sliceA (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L)
    (hc : ∀ β, c β ∈ F.realification.layer (deg β)) (β : MultiIndex) :
    coefficients (sliceA (F := F) n c hc).log β = if deg β = n then c β else 0 :=
  coefficients_slicePoly n c β

end

end TauAux

end MultilinearJumps.Nilseq

end
