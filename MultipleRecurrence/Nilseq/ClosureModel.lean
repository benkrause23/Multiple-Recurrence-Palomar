module

public import MultipleRecurrence.Nilseq.ClosureRg

/-!
# Closure layer: the model Lie algebra `Rg ⊗ L`

The Lie algebra `Rg ⊗[ℚ] L` (`Rg = ℝ[v₀,v₁,v₂]`) has the finite basis `b.baseChange Rg` over `Rg`.
The adapted polynomial maps `AMap F` embed into it, and the coordinates of a product of maps are
polynomials (the BCH coordinate polynomials) in the coordinates of the factors, with values in `Rg`.
The coefficient of `v^α` of the `i`-th coordinate is the library coefficient `AMap.coef b g α i`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace ClosureAux

/-- the `ℚ`-algebra map `ℚ[v] → ℝ[v]` -/
noncomputable def ratToRg : MvPolynomial Var ℚ →ₐ[ℚ] Rg where
  toRingHom := (Rg.toMv.symm : MvPolynomial Var ℝ ≃ₐ[ℝ] Rg).toRingEquiv.toRingHom.comp
    (MvPolynomial.map (algebraMap ℚ ℝ))
  commutes' q := by
    apply Rg.toMv.injective
    change Rg.toMv (Rg.toMv.symm (MvPolynomial.map (algebraMap ℚ ℝ)
      (algebraMap ℚ (MvPolynomial Var ℚ) q))) = Rg.toMv (algebraMap ℚ Rg q)
    rw [AlgEquiv.apply_symm_apply]
    change _ = algebraMap ℚ (MvPolynomial Var ℝ) q
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, MvPolynomial.map_C]
    rfl

theorem coeff_ratToRg (α : MultiIndex) (p : MvPolynomial Var ℚ) :
    Rg.coeff α (ratToRg p) = ((p.coeff α : ℚ) : ℝ) := by
  change (Rg.toMv (Rg.toMv.symm (MvPolynomial.map (algebraMap ℚ ℝ) p))).coeff α = _
  rw [AlgEquiv.apply_symm_apply]
  exact MvPolynomial.coeff_map (algebraMap ℚ ℝ) p α

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- `ℝ ⊗ L → Rg ⊗ L`, constants -/
noncomputable def psiLin : (ℝ ⊗[ℚ] L) →ₗ[ℚ] (Rg ⊗[ℚ] L) :=
  TensorProduct.map ((Algebra.linearMap ℝ Rg).restrictScalars ℚ) LinearMap.id

@[simp] theorem psiLin_tmul (a : ℝ) (l : L) :
    psiLin (a ⊗ₜ[ℚ] l) = (algebraMap ℝ Rg a) ⊗ₜ[ℚ] l := rfl

theorem psiLin_lie (x y : ℝ ⊗[ℚ] L) : psiLin ⁅x, y⁆ = ⁅psiLin x, psiLin y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul a l =>
    induction y using TensorProduct.inductionOn with
    | tmul b m =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, psiLin_tmul, map_mul]
    | add y y' hy hy' => rw [lie_add, map_add, hy, hy', map_add, lie_add]
  | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]

/-- the pairing `ℚ[v] × (ℝ ⊗ L) → Rg ⊗ L` -/
noncomputable def PsiBil : MvPolynomial Var ℚ →ₗ[ℚ] (ℝ ⊗[ℚ] L) →ₗ[ℚ] (Rg ⊗[ℚ] L) :=
  LinearMap.mk₂ ℚ (fun p w => ratToRg p • psiLin w)
    (fun p q w => by simp only [map_add, add_smul])
    (fun c p w => by simp only [map_smul, smul_assoc])
    (fun p w w' => by simp only [map_add, smul_add])
    (fun c p w => by simp only [map_smul]; exact smul_comm _ _ _)

/-- the transfer of `ℚ[v] ⊗ (ℝ ⊗ L)` into `Rg ⊗ L` -/
noncomputable def PsiLin : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L) →ₗ[ℚ] (Rg ⊗[ℚ] L) :=
  TensorProduct.lift PsiBil

theorem PsiLin_tmul (p : MvPolynomial Var ℚ) (w : ℝ ⊗[ℚ] L) :
    PsiLin (p ⊗ₜ[ℚ] w) = ratToRg p • psiLin w := by
  simp [PsiLin, PsiBil]

theorem vlie_add (x y z : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ :=
  lie_add x y z

theorem vadd_lie (x y z : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ :=
  add_lie x y z

theorem PsiLin_lie (x y : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) :
    PsiLin ⁅x, y⁆ = ⁅PsiLin x, PsiLin y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul p w =>
    induction y using TensorProduct.inductionOn with
    | tmul q v =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, PsiLin_tmul, map_mul, psiLin_lie,
        smul_lie, lie_smul, smul_smul]
      rw [mul_comm]
    | add y y' hy hy' => rw [vlie_add, map_add, hy, hy', map_add, lie_add]
  | add x x' hx hx' => rw [vadd_lie, map_add, hx, hx', map_add, add_lie]

/-- the Lie homomorphism `ℚ[v] ⊗ (ℝ ⊗ L) → Rg ⊗ L` -/
noncomputable def Psi : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L) →ₗ⁅ℚ⁆ (Rg ⊗[ℚ] L) :=
  { PsiLin with map_lie' := fun {x y} => PsiLin_lie x y }


section Coordinates
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L)

theorem coeff_repr_Psi (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) (α : MultiIndex) (i : ι) :
    Rg.coeff α ((b.baseChange Rg).repr (Psi p) i) =
      (b.baseChange ℝ).repr (coefficients p α) i := by
  induction p using TensorProduct.inductionOn with
  | tmul q w =>
    induction w using TensorProduct.inductionOn with
    | tmul r l =>
      change Rg.coeff α ((b.baseChange Rg).repr (PsiLin (q ⊗ₜ[ℚ] (r ⊗ₜ[ℚ] l))) i) = _
      rw [PsiLin_tmul, psiLin_tmul, TensorProduct.smul_tmul', Module.Basis.baseChange_repr_tmul,
        coefficients_tmul, ← algebraMap_smul ℝ (q.coeff α), map_smul, Finsupp.smul_apply,
        Module.Basis.baseChange_repr_tmul]
      rw [Algebra.smul_def, Rg.coeff_ratCast_mul, smul_eq_mul, mul_comm (ratToRg q),
        ← (show Rg.const r = algebraMap ℝ Rg r from rfl), Rg.coeff_const_mul, coeff_ratToRg]
      simp only [eq_ratCast, smul_eq_mul, Rat.smul_def]
      ring
    | add w w' hw hw' =>
      simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, Rg.coeff_add] at hw hw' ⊢
      rw [hw, hw']
  | add p p' hp hp' =>
    simp only [map_add, Finsupp.add_apply, Rg.coeff_add] at hp hp' ⊢
    rw [hp, hp']

end Coordinates

theorem rgNil {s : ℕ} (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    LieModule.lowerCentralSeries ℚ (Rg ⊗[ℚ] L) (Rg ⊗[ℚ] L) s = ⊥ := by
  have hreal : LieModule.lowerCentralSeries Rg (Rg ⊗[ℚ] L) (Rg ⊗[ℚ] L) s = ⊥ := by
    rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, hnil, LieSubmodule.baseChange_bot]
  apply SetLike.coe_injective
  change (LieModule.lowerCentralSeries ℚ (Rg ⊗[ℚ] L) (Rg ⊗[ℚ] L) s : Set (Rg ⊗[ℚ] L)) = {0}
  rw [LieModule.coe_lowerCentralSeries_eq_int,
    ← LieModule.coe_lowerCentralSeries_eq_int Rg (Rg ⊗[ℚ] L) (Rg ⊗[ℚ] L) s, hreal]
  rfl

end

section AMapPart
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι]

/-- the coordinates of an adapted map in `Rg`: `xc b g i = ∑_α (g.coef b α i) v^α` -/
noncomputable def xc (b : Module.Basis ι ℚ L) (g : AMap F) (i : ι) : Rg :=
  (b.baseChange Rg).repr (Psi g.log) i

theorem coeff_xc (b : Module.Basis ι ℚ L) (g : AMap F) (α : MultiIndex) (i : ι) :
    Rg.coeff α (xc b g i) = g.coef b α i :=
  coeff_repr_Psi b g.log α i

theorem coefficients_log_eq_zero (g : AMap F) (α : MultiIndex) (h : s < deg α) :
    coefficients g.log α = 0 := by
  have h1 := (mem_adapted_iff (F := F) _).mp g.coord.property α
  have h2 : F.realification.layer (deg α) ≤ F.realification.layer (s + 1) :=
    F.realification.antitone h
  have h3 := h2 h1
  rw [F.realification.terminal] at h3
  exact h3

theorem coef_eq_zero_of_deg (b : Module.Basis ι ℚ L) (g : AMap F) (α : MultiIndex) (i : ι)
    (h : s < deg α) : g.coef b α i = 0 := by
  simp [AMap.coef, coefficients_log_eq_zero g α h]

theorem deg_eq_sum (α : MultiIndex) : deg α = ∑ i, α i := by
  unfold deg
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

theorem mem_idxBox_of_deg_le {α : MultiIndex} (h : deg α ≤ s) : α ∈ idxBox s := by
  unfold idxBox
  rw [Finset.mem_Iic]
  intro j
  have : α j ≤ deg α := by
    rw [deg_eq_sum]
    exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simpa using this.trans h

theorem supp_xc_subset (b : Module.Basis ι ℚ L) (g : AMap F) (i : ι) :
    Rg.supp (xc b g i) ⊆ idxBox s := by
  intro α hα
  rw [Rg.mem_supp, coeff_xc] at hα
  apply mem_idxBox_of_deg_le
  by_contra hdeg
  exact hα (coef_eq_zero_of_deg b g α i (not_le.mp hdeg))

theorem card_idxBox_le (s : ℕ) : (idxBox s).card ≤ (s + 1) ^ 3 := by
  unfold idxBox
  rw [Finsupp.card_Iic]
  simp only [Nat.card_Iic]
  calc ∏ i ∈ (Finsupp.equivFunOnFinite.symm (fun _ : Var => s)).support,
        ((Finsupp.equivFunOnFinite.symm (fun _ : Var => s)) i + 1)
      = ∏ i ∈ (Finsupp.equivFunOnFinite.symm (fun _ : Var => s)).support, (s + 1) := by simp
    _ = (s + 1) ^ (Finsupp.equivFunOnFinite.symm (fun _ : Var => s)).support.card := by simp
    _ ≤ (s + 1) ^ 3 := by
        apply Nat.pow_le_pow_right (by omega)
        calc _ ≤ (Finset.univ : Finset Var).card := Finset.card_le_univ _
          _ = 3 := by simp

/-- the group homomorphism into the model -/
noncomputable def toModel (F : NilpotentLieFiltration L s) :
    AMap F →* NilpotentLieBCHGroup (Rg ⊗[ℚ] L) s (rgNil F.lowerCentralSeries_eq_bot) :=
  NilpotentLieBCHGroup.map (Psi.comp (LieSubalgebra.incl _))

theorem toModel_coord (g : AMap F) : (toModel F g).coord = Psi g.log := rfl

end AMapPart

end ClosureAux
end MultilinearJumps.Nilseq

end
