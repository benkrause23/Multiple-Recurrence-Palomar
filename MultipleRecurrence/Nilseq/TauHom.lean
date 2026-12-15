module

public import MultipleRecurrence.Nilseq.ClosureVisible
public import MultipleRecurrence.Nilseq.TauExists

/-!
# Normal representative `τ_U`: dilations, time-free part and cosets

A coefficientwise multiplicative twist `c : MultiIndex → ℝ` (`c (β + β') = c β * c β'`) of the
logarithm of an adapted map is a Lie algebra endomorphism of the adapted polynomial maps, hence a
group endomorphism `twistHom` of `AMap F`.  The dilation `𝒟_A` (`c = A^·`) and the restriction to
`v₁ = v₂ = 0` (`c` the indicator of the time-independent indices) are such twists; a twist keeps
orthogonality to `U_α` and membership in `exp U`, so it preserves the relation `IsTau`
(`AMap.IsTau.dil`, `AMap.IsTau.timeFree`).  The set `exp U` is closed under the BCH product
(`inExp_mul`), which gives `AMap.IsTau.congr_coset`.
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
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι]

theorem coefficients_ext {p q : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)}
    (h : ∀ γ, coefficients p γ = coefficients q γ) : p = q :=
  coefficients.injective (Finsupp.ext h)

/-- multiply the coefficient of `v^α` by `c α` -/
noncomputable def twistPoly (c : MultiIndex → ℝ) (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) :
    VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L) :=
  (coefficients p).sum fun α v => monomial α (c α • v)

theorem coefficients_twistPoly (c : MultiIndex → ℝ) (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L))
    (α : MultiIndex) : coefficients (twistPoly c p) α = c α • coefficients p α := by
  classical
  unfold twistPoly
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  simp only [coefficients_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h]; simp

theorem twistPoly_add (c : MultiIndex → ℝ) (p q : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) :
    twistPoly c (p + q) = twistPoly c p + twistPoly c q := by
  apply coefficients_ext
  intro γ
  simp only [coefficients_twistPoly, map_add, Finsupp.add_apply, smul_add]

theorem twistPoly_smul (c : MultiIndex → ℝ) (r : ℚ) (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) :
    twistPoly c (r • p) = r • twistPoly c p := by
  apply coefficients_ext
  intro γ
  simp only [coefficients_twistPoly, map_smul, Finsupp.smul_apply]
  exact smul_comm _ _ _

theorem twistPoly_lie (c : MultiIndex → ℝ) (hc : ∀ β β', c (β + β') = c β * c β')
    (x y : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) :
    twistPoly c ⁅x, y⁆ = ⁅twistPoly c x, twistPoly c y⁆ := by
  apply coefficients_ext
  intro γ
  rw [coefficients_twistPoly, coefficients_lie, coefficients_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [coefficients_twistPoly, coefficients_twistPoly, smul_lie, lie_smul, smul_smul, ← hc, hq']

/-- the twist as a map of the group of adapted maps -/
noncomputable def twistA (c : MultiIndex → ℝ) (g : AMap F) : AMap F :=
  mkA (twistPoly c g.log) (by
    intro β
    rw [coefficients_twistPoly]
    have h := coefficients_log_mem g β
    exact (F.realLayer (deg β)).toSubmodule.smul_mem (c β) h)

theorem coefficients_twistA (c : MultiIndex → ℝ) (g : AMap F) (β : MultiIndex) :
    coefficients (twistA c g).log β = c β • coefficients g.log β :=
  coefficients_twistPoly c g.log β

/-- the twist as a Lie algebra endomorphism -/
noncomputable def twistLie (c : MultiIndex → ℝ) (hc : ∀ β β', c (β + β') = c β * c β') :
    AlgL F →ₗ⁅ℚ⁆ AlgL F where
  toFun x := (twistA c (⟨x⟩ : AMap F)).coord
  map_add' x y := by
    apply Subtype.ext
    exact twistPoly_add c _ _
  map_smul' r x := by
    apply Subtype.ext
    exact twistPoly_smul c r _
  map_lie' {x y} := by
    apply Subtype.ext
    exact twistPoly_lie c hc _ _

/-- the twist is a group endomorphism -/
noncomputable def twistHom (c : MultiIndex → ℝ) (hc : ∀ β β', c (β + β') = c β * c β') :
    AMap F →* AMap F :=
  NilpotentLieBCHGroup.map (twistLie c hc)

theorem twistHom_apply (c : MultiIndex → ℝ) (hc : ∀ β β', c (β + β') = c β * c β') (g : AMap F) :
    twistHom c hc g = twistA c g := rfl


theorem twist_isTau (b : Module.Basis ι ℚ L) (U : MGSub F) (c : MultiIndex → ℝ)
    (hc : ∀ β β', c (β + β') = c β * c β') {E E' : AMap F} (h : E.IsTau b U E') :
    (twistHom c hc E).IsTau b U (twistHom c hc E') := by
  obtain ⟨hp, D, hD, e⟩ := h
  refine ⟨?_, twistHom c hc D, ?_, ?_⟩
  · intro α u hu
    have h0 := hp α u hu
    simp only [AMap.coef, twistHom_apply, coefficients_twistA, map_smul, Finsupp.smul_apply,
      smul_eq_mul] at h0 ⊢
    simp only [mul_assoc, ← Finset.mul_sum, h0, mul_zero]
  · intro α
    rw [twistHom_apply, coefficients_twistA]
    exact Submodule.smul_mem _ _ (hD α)
  · rw [e, map_mul]

theorem dil_eq_twist (A : Var → ℝ) (g : AMap F) :
    g.dil A = twistHom (monomialScale A) (monomialScale_add A) g := by
  apply coefficients_log_ext
  intro α
  rw [twistHom_apply, coefficients_twistA]
  exact coefficients_dilPoly A g.log α

/-- the indicator of the time-independent indices -/
noncomputable def tfc (α : MultiIndex) : ℝ := if α 1 = 0 ∧ α 2 = 0 then 1 else 0

theorem tfc_add (β β' : MultiIndex) : tfc (β + β') = tfc β * tfc β' := by
  unfold tfc
  simp only [Finsupp.add_apply, add_eq_zero]
  by_cases a1 : β 1 = 0 <;> by_cases a2 : β 2 = 0 <;> by_cases b1 : β' 1 = 0 <;>
    by_cases b2 : β' 2 = 0 <;> simp [a1, a2, b1, b2]

theorem timeFree_eq_twist (g : AMap F) : g.timeFree = twistHom tfc tfc_add g := by
  apply coefficients_log_ext
  intro α
  rw [twistHom_apply, coefficients_twistA]
  change coefficients (timeFreePoly g.log) α = _
  rw [coefficients_timeFreePoly]
  unfold tfc
  split_ifs <;> simp


/-- the bracket of `ℝ ⊗ L` as an `ℝ`-bilinear map -/
noncomputable def lieBil : (ℝ ⊗[ℚ] L) →ₗ[ℝ] (ℝ ⊗[ℚ] L) →ₗ[ℝ] (ℝ ⊗[ℚ] L) :=
  LinearMap.mk₂ ℝ (fun x y => ⁅x, y⁆) (fun x x' y => add_lie x x' y)
    (fun a x y => smul_lie a x y) (fun x y y' => lie_add x y y') (fun a x y => lie_smul a x y)

theorem real_lie_mem (U : MGSub F) {α β : MultiIndex} {x y : ℝ ⊗[ℚ] L} (hx : x ∈ U.real α)
    (hy : y ∈ U.real β) : ⁅x, y⁆ ∈ U.real (α + β) := by
  unfold MGSub.real at hx hy ⊢
  rw [Submodule.baseChange_eq_span] at hx hy ⊢
  have h := Submodule.apply_mem_map₂ lieBil hx hy
  rw [Submodule.map₂_span_span] at h
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨⁅u, w⁆, U.lie_mem hu hw, ?_⟩
  simp [lieBil, LieAlgebra.ExtendScalars.bracket_tmul]

/-- the Lie subalgebra `exp U` in logarithmic coordinates -/
def expSub (U : MGSub F) : LieSubalgebra ℚ (AlgL F) where
  carrier := {x | ∀ α, coefficients (x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α ∈ U.real α}
  add_mem' := by
    intro x y hx hy α
    simp only [AddMemClass.coe_add, map_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hx α) (hy α)
  zero_mem' := by
    intro α
    change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α ∈ _
    simp
  smul_mem' := by
    intro r x hx α
    have : coefficients ((r • x : AlgL F) : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α =
        r • coefficients (x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α := by
      simp
    rw [this]
    exact Submodule.smul_of_tower_mem _ r (hx α)
  lie_mem' := by
    intro x y hx hy γ
    change coefficients ⁅(x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)), (y : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L))⁆ γ ∈ _
    rw [coefficients_lie]
    refine Submodule.sum_mem _ fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [← hq']
    exact real_lie_mem U (hx q.1) (hy q.2)

theorem inExp_mul (U : MGSub F) {g h : AMap F} (hg : g.InExp U) (hh : h.InExp U) :
    (g * h).InExp U :=
  lieBCH_mem (expSub U) s hg hh

end
end TauAux

theorem AMap.IsTau.dil {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} {b : Module.Basis ι ℚ L} {U : MGSub F} {E E' : AMap F}
    (h : E.IsTau b U E') (A : Var → ℝ) (hA : ∀ i, 0 < A i) :
    (E.dil A).IsTau b U (E'.dil A) := by
  have _ := hA
  rw [TauAux.dil_eq_twist, TauAux.dil_eq_twist]
  exact TauAux.twist_isTau b U _ _ h

theorem AMap.IsTau.timeFree {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} {b : Module.Basis ι ℚ L} {U : MGSub F} {E E' : AMap F}
    (h : E.IsTau b U E') : E.timeFree.IsTau b U E'.timeFree := by
  rw [TauAux.timeFree_eq_twist, TauAux.timeFree_eq_twist]
  exact TauAux.twist_isTau b U _ _ h

theorem AMap.IsTau.congr_coset {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} {b : Module.Basis ι ℚ L} {U : MGSub F} {E E₂ E' : AMap F}
    (h : E.IsTau b U E') (hE₂ : (E⁻¹ * E₂).InExp U) : E₂.IsTau b U E' := by
  obtain ⟨hp, D, hD, e⟩ := h
  refine ⟨hp, D * (E⁻¹ * E₂), TauAux.inExp_mul U hD hE₂, ?_⟩
  rw [← mul_assoc, ← e, mul_inv_cancel_left]

end MultilinearJumps.Nilseq

end
