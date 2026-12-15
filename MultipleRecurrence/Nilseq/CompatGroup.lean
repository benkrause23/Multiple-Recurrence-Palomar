module

public import MultipleRecurrence.Nilseq.TauQuant

/-! # Compatibility of splittings: low-degree membership in `exp U`

`InExpTo U j g` says that the logarithm of `g` has its coefficients of total degree `≤ j` in `U`.
These maps form a subgroup (`InExpTo.mul`, `InExpTo.inv`), and the degree `j+1` coefficient of a
product of two of them is the sum of the coefficients modulo `U` (`coefficients_mul_sub_mem`).
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace CompatAux

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}

/-- the low-degree coefficients of the logarithm lie in `U` -/
def InExpTo (U : MGSub F) (j : ℕ) (g : AMap F) : Prop :=
  ∀ α, deg α ≤ j → coefficients g.log α ∈ U.real α

variable {U : MGSub F} {j k : ℕ} {g h : AMap F}

theorem inExp_inExpTo (hg : g.InExp U) (j : ℕ) : InExpTo U j g := fun α _ => hg α

theorem InExpTo.mono (hg : InExpTo U j g) (hk : k ≤ j) : InExpTo U k g :=
  fun α hα => hg α (hα.trans hk)

theorem InExpTo.vanish (hg : InExpTo U j g) : TauAux.Vanish 0 g := by
  intro β hβ
  have : β = 0 := (TauAux.deg_eq_zero_iff β).mp (Nat.le_zero.mp hβ)
  subst this
  have h := hg 0 (by simp [TauAux.deg_zero])
  rw [MGSub.real, U.zero_eq, Submodule.baseChange_bot] at h
  exact (Submodule.mem_bot ℝ).mp h

theorem log_inv (g : AMap F) : (g⁻¹).log = -g.log := by
  simp [AMap.log, NilpotentLieBCHGroup.coord_inv]

theorem coefficients_inv (g : AMap F) (α : MultiIndex) :
    coefficients (g⁻¹).log α = -coefficients g.log α := by
  rw [log_inv, map_neg, Finsupp.neg_apply]

theorem inExpTo_one : InExpTo U j (1 : AMap F) := by
  intro α _
  change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α ∈ _
  simp

theorem InExpTo.inv (hg : InExpTo U j g) : InExpTo U j g⁻¹ := by
  intro α hα
  rw [coefficients_inv]
  exact Submodule.neg_mem _ (hg α hα)

/-- the Lie subalgebra of maps whose logarithm lies in `U` through degree `j` -/
def expSubTo (U : MGSub F) (j : ℕ) : LieSubalgebra ℚ (TauAux.AlgL F) where
  carrier := {x | ∀ α, deg α ≤ j →
    coefficients (x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α ∈ U.real α}
  add_mem' := by
    intro x y hx hy α hα
    simp only [AddMemClass.coe_add, map_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hx α hα) (hy α hα)
  zero_mem' := by
    intro α _
    change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α ∈ _
    simp
  smul_mem' := by
    intro r x hx α hα
    have : coefficients ((r • x : TauAux.AlgL F) : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α =
        r • coefficients (x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α := by
      simp
    rw [this]
    exact Submodule.smul_of_tower_mem _ r (hx α hα)
  lie_mem' := by
    intro x y hx hy γ hγ
    change coefficients ⁅(x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)),
      (y : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L))⁆ γ ∈ _
    rw [TauAux.coefficients_lie]
    refine Submodule.sum_mem _ fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have h1 : deg q.1 ≤ j := by
      have := TauAux.le_deg_left q.1 q.2
      rw [hq'] at this
      omega
    have h2 : deg q.2 ≤ j := by
      have := TauAux.le_deg_left q.2 q.1
      rw [add_comm, hq'] at this
      omega
    rw [← hq']
    exact TauAux.real_lie_mem U (hx q.1 h1) (hy q.2 h2)

theorem InExpTo.mul (hg : InExpTo U j g) (hh : InExpTo U j h) : InExpTo U j (g * h) :=
  lieBCH_mem (expSubTo U j) s hg hh

/-- the truncation of a coefficient family at total degree `≤ n` -/
noncomputable def truncPoly (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L) :
    VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L) :=
  ∑ α ∈ (idxBox n).filter (fun α => deg α ≤ n), monomial α (c α)

theorem coefficients_truncPoly (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L) (β : MultiIndex) :
    coefficients (truncPoly n c) β = if deg β ≤ n then c β else 0 := by
  classical
  unfold truncPoly
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [coefficients_monomial, Finsupp.single_apply]
  by_cases h : deg β ≤ n
  · have hmem : β ∈ (idxBox n).filter (fun α => deg α ≤ n) :=
      Finset.mem_filter.mpr ⟨ClosureAux.mem_idxBox_of_deg_le h, h⟩
    rw [Finset.sum_ite_eq' _ β]
    simp [hmem, h]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun α hα => ?_
    have : α ≠ β := by
      rintro rfl
      exact h (Finset.mem_filter.mp hα).2
    simp only [this, ↓reduceIte]

/-- the truncation of `g` at total degree `≤ n` -/
noncomputable def truncA (n : ℕ) (g : AMap F) : AMap F :=
  TauAux.mkA (truncPoly n (fun β => coefficients g.log β)) (by
    intro β
    rw [coefficients_truncPoly]
    split_ifs
    · exact TauAux.coefficients_log_mem g β
    · exact Submodule.zero_mem _)

theorem coefficients_truncA (n : ℕ) (g : AMap F) (β : MultiIndex) :
    coefficients (truncA n g).log β = if deg β ≤ n then coefficients g.log β else 0 :=
  coefficients_truncPoly n _ β

theorem truncA_agree (n : ℕ) (g : AMap F) : AMap.AgreeUpTo n (truncA n g) g := by
  intro β hβ
  rw [coefficients_truncA]
  simp only [hβ, ↓reduceIte]

theorem InExpTo.truncA_inExp (hg : InExpTo U j g) : (truncA j g).InExp U := by
  intro α
  rw [coefficients_truncA]
  split_ifs with h
  · exact hg α h
  · exact Submodule.zero_mem _

/-- the degree `j+1` coefficient of a product depends only on the lower coefficients, additively
in the top one. -/
theorem prod_mod {g g'' h h'' : AMap F} (hg0 : TauAux.Vanish 0 g'') (hh0 : TauAux.Vanish 0 h'')
    (hgg : AMap.AgreeUpTo j g'' g) (hhh : AMap.AgreeUpTo j h'' h) (α : MultiIndex)
    (hα : deg α = j + 1) :
    coefficients (g * h).log α - coefficients g.log α - coefficients h.log α =
      coefficients (g'' * h'').log α - coefficients g''.log α - coefficients h''.log α := by
  obtain ⟨t, htd⟩ : ∃ t, t = g''⁻¹ * g := ⟨_, rfl⟩
  obtain ⟨u, hud⟩ : ∃ u, u = h''⁻¹ * h := ⟨_, rfl⟩
  have ht : TauAux.Vanish j t := htd ▸ TauAux.agree_vanish_inv_mul hgg
  have hu : TauAux.Vanish j u := hud ▸ TauAux.agree_vanish_inv_mul hhh
  have hgt : g = g'' * t := by rw [htd, mul_inv_cancel_left]
  have hhu : h = h'' * u := by rw [hud, mul_inv_cancel_left]
  have hcomm : Commute (TauAux.piHom (F := F) (j + 1) t) (TauAux.piHom (F := F) (j + 1) h'') :=
    TauAux.commute_piHom (TauAux.bracket_mem_of_vanish ht hh0 (k := j + 1) (by omega))
  have hw0 : TauAux.Vanish 0 (g'' * h'') := TauAux.vanish_mul hg0 hh0
  have hwt0 : TauAux.Vanish 0 (g'' * h'' * t) := TauAux.vanish_mul hw0 (ht.mono (Nat.zero_le _))
  have key : AMap.AgreeUpTo (j + 1) (g * h) (g'' * h'' * t * u) := by
    apply TauAux.piHom_eq_iff.mp
    rw [hgt, hhu]
    simp only [map_mul]
    calc TauAux.piHom (F := F) (j + 1) g'' * TauAux.piHom (F := F) (j + 1) t *
          (TauAux.piHom (F := F) (j + 1) h'' * TauAux.piHom (F := F) (j + 1) u)
        = TauAux.piHom (F := F) (j + 1) g'' *
          (TauAux.piHom (F := F) (j + 1) t * TauAux.piHom (F := F) (j + 1) h'') *
          TauAux.piHom (F := F) (j + 1) u := by simp only [mul_assoc]
      _ = _ := by rw [hcomm.eq]; simp only [mul_assoc]
  have e1 : coefficients (g'' * h'' * t * u).log α =
      coefficients (g'' * h'').log α + coefficients t.log α + coefficients u.log α := by
    rw [TauAux.coefficients_mul_add' (k := j + 1) (a := 0) (b := j) hwt0 hu (by omega) α hα.le,
      TauAux.coefficients_mul_add' (k := j + 1) (a := 0) (b := j) hw0 ht (by omega) α hα.le]
  have e2 : coefficients g.log α = coefficients g''.log α + coefficients t.log α := by
    conv_lhs => rw [hgt]
    exact TauAux.coefficients_mul_add' (k := j + 1) (a := 0) (b := j) hg0 ht (by omega) α hα.le
  have e3 : coefficients h.log α = coefficients h''.log α + coefficients u.log α := by
    conv_lhs => rw [hhu]
    exact TauAux.coefficients_mul_add' (k := j + 1) (a := 0) (b := j) hh0 hu (by omega) α hα.le
  rw [key α hα.le, e1, e2, e3]
  abel

/-- (B2) for `g, h` in `exp U` through degree `j`, the degree `j+1` coefficient of the product is
the sum of the coefficients up to `U`. -/
theorem coefficients_mul_sub_mem (hg : InExpTo U j g) (hh : InExpTo U j h) (α : MultiIndex)
    (hα : deg α = j + 1) :
    coefficients (g * h).log α - coefficients g.log α - coefficients h.log α ∈ U.real α := by
  have hg' := hg.truncA_inExp
  have hh' := hh.truncA_inExp
  have := prod_mod (g := g) (h := h) (g'' := truncA j g) (h'' := truncA j h)
    (TauAux.vanish_of_inExp U hg') (TauAux.vanish_of_inExp U hh') (truncA_agree j g)
    (truncA_agree j h) α hα
  have h1 : ¬ deg α ≤ j := by omega
  rw [this, coefficients_truncA, coefficients_truncA]
  simp only [h1, ↓reduceIte, sub_zero]
  exact TauAux.inExp_mul U hg' hh' α

end

end CompatAux

end MultilinearJumps.Nilseq

end
