module

public import OAI.Combinatorics.Progressions.Estimates.UnconditionalStepDrop
public import OAI.Combinatorics.Progressions.Estimates.RefilteredPointwiseSplitting
public import OAI.Combinatorics.Progressions.Nilpotent.SimultaneousNiltestFactorization
public import OAI.Combinatorics.Progressions.Estimates.QuotientInducedMark

/-!
# Property N4 layer: the polynomial-map group `AMap`, multigraded subalgebras and splittings

The N4 definitions include `AMap F` (adapted polynomial maps), slowness, rationality,
`MGSub`, `Splitting`, dilation, time-free part, normal representatives `IsTau`, the visible size.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

/-- the three variables `v = (v₀, v₁, v₂)` -/
abbrev Var := Fin 3
abbrev MultiIndex := Var →₀ ℕ
/-- `|α|` -/
noncomputable def deg (α : MultiIndex) : ℕ := Finsupp.weight (fun _ : Var => 1) α

section Group
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} (F : NilpotentLieFiltration L s)

abbrev AMap : Type _ := (F.realification.adaptedPolynomialFiltration (fun _ : Var => 1)).Group

variable {F}
def AMap.log (g : AMap F) : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L) := g.coord

def AMap.Normalized (g : AMap F) : Prop := coefficients g.log 0 = 0

noncomputable def AMap.coef {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (g : AMap F)
    (α : MultiIndex) (i : ι) : ℝ :=
  ((b.baseChange ℝ).repr (coefficients g.log α)) i

def AMap.IsSlow {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (A : Var → ℝ) (B : ℝ)
    (g : AMap F) : Prop :=
  ∀ α i, |g.coef b α i| ≤ B / monomialScale A α

/-- `g` has controlled common denominator `m`: `m > 0` and all coordinates lie in `m⁻¹ ℤ`.
The positivity is part of the definition because `realDenominatorGrid 0 = univ`. -/
def AMap.IsRational {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (m : ℕ) (g : AMap F) : Prop :=
  0 < m ∧ (fun z : MultiIndex × ι => g.coef b z.1 z.2) ∈ realDenominatorGrid m

variable (F) in
structure MGSub where
  U : MultiIndex → Submodule ℚ L
  le_layer : ∀ α, U α ≤ F.layer (deg α)
  zero_eq : U 0 = ⊥
  lie_mem : ∀ {α β : MultiIndex} {x y : L}, x ∈ U α → y ∈ U β → ⁅x, y⁆ ∈ U (α + β)

namespace MGSub
variable (U : MGSub F)
/-- real span `ℝ ⊗ U_α ⊆ ℝ ⊗ L` -/
noncomputable def real (α : MultiIndex) : Submodule ℝ (ℝ ⊗[ℚ] L) := (U.U α).baseChange ℝ

/-- rational subspace of height ≤ p -/
def RatHeightLE {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (p : ℝ) (V : Submodule ℚ L) : Prop :=
  ∃ (k : ℕ) (v : Fin k → L), Submodule.span ℚ (Set.range v) = V ∧
    ∀ i j, rationalLogHeight (b.repr (v i) j) ≤ p

def HeightLE {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (p : ℝ) : Prop :=
  ∀ α, RatHeightLE b p (U.U α)

/-- intersection of a family -/
def iInf {κ : Type*} [Nonempty κ] (U : κ → MGSub F) : MGSub F where
  U α := ⨅ k, (U k).U α
  le_layer α := (_root_.iInf_le _ (Classical.arbitrary κ)).trans ((U _).le_layer α)
  zero_eq := le_bot_iff.mp ((_root_.iInf_le _ (Classical.arbitrary κ)).trans (U _).zero_eq.le)
  lie_mem := by
    intro α β x y hx hy
    rw [Submodule.mem_iInf] at hx hy ⊢
    exact fun k => (U k).lie_mem (hx k) (hy k)
end MGSub

def AMap.InExp (U : MGSub F) (g : AMap F) : Prop := ∀ α, coefficients g.log α ∈ U.real α

structure Splitting {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (A : Var → ℝ) (B : ℝ) (m : ℕ)
    (U : MGSub F) (q : AMap F) where
  E : AMap F
  Φ : AMap F
  R : AMap F
  mul_eq : E * Φ * R = q
  E_norm : E.Normalized
  R_norm : R.Normalized
  slow : E.IsSlow b A B
  mid : Φ.InExp U
  rat : R.IsRational b m


/-! ### dilations, restriction to `v₁ = v₂ = 0`, truncation -/

/-- `𝒟_A`: multiplies the coefficient of `v^α` by `A^α` (real `A`). -/
noncomputable def dilPoly (A : Var → ℝ) (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) :
    VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L) :=
  (coefficients p).sum fun α v => monomial α (monomialScale A α • v)

/-- membership in the adapted Lie algebra, coefficientwise (weights `1`). -/
theorem mem_adapted_iff (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) :
    p ∈ F.realification.adaptedLieSubalgebra (fun _ : Var => 1) ↔
      ∀ α, coefficients p α ∈ F.realification.layer (deg α) :=
  (F.realification.mem_adaptedSubmodule (fun _ : Var => 1) p).trans
    (F.realification.adapted_iff_coefficients (fun _ : Var => 1) p)

theorem coefficients_dilPoly (A : Var → ℝ) (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) (α : MultiIndex) :
    coefficients (dilPoly A p) α = monomialScale A α • coefficients p α := by
  classical
  unfold dilPoly
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  simp only [coefficients_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h]; simp

noncomputable def AMap.dil (A : Var → ℝ) (g : AMap F) : AMap F :=
  ⟨⟨dilPoly A g.log, by
    rw [mem_adapted_iff]
    intro α
    rw [coefficients_dilPoly]
    have hg := (mem_adapted_iff _).mp g.coord.property α
    change monomialScale A α • coefficients g.log α ∈
      (F.realLayer (deg α)).toSubmodule.restrictScalars ℚ
    exact Submodule.smul_mem (F.realLayer (deg α)).toSubmodule _ hg⟩⟩

/-- time-independent part: restriction to `v₁ = v₂ = 0` (keeps the coefficients of `v^α`, `α₁=α₂=0`). -/
noncomputable def timeFreePoly (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) :
    VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L) :=
  (coefficients p).sum fun α v => if α 1 = 0 ∧ α 2 = 0 then monomial α v else 0

theorem coefficients_timeFreePoly (p : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) (α : MultiIndex) :
    coefficients (timeFreePoly p) α = if α 1 = 0 ∧ α 2 = 0 then coefficients p α else 0 := by
  classical
  unfold timeFreePoly
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  simp only [apply_ite (fun q : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L) => coefficients q α), map_zero,
    coefficients_monomial, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
  have h : ∀ x : MultiIndex, (if x 1 = 0 ∧ x 2 = 0 then (if x = α then coefficients p x else 0) else 0) =
      if x = α then (if α 1 = 0 ∧ α 2 = 0 then coefficients p α else 0) else 0 := by
    intro x
    by_cases hx : x = α
    · subst hx; simp
    · simp [hx]
  simp only [h]
  rw [Finset.sum_ite_eq']
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h1).symm
  · rfl

noncomputable def AMap.timeFree (g : AMap F) : AMap F :=
  ⟨⟨timeFreePoly g.log, by
    rw [mem_adapted_iff]
    intro α
    rw [coefficients_timeFreePoly]
    have hg := (mem_adapted_iff _).mp g.coord.property α
    split_ifs
    · exact hg
    · exact Submodule.zero_mem _⟩⟩

/-- `g` and `g'` have equal logarithms through total degree `j`. -/
def AMap.AgreeUpTo (j : ℕ) (g g' : AMap F) : Prop :=
  ∀ α, deg α ≤ j → coefficients g.log α = coefficients g'.log α

/-! ### the normal representative `τ_U` -/

/-- `(log g)_α ⟂ U_α` for the inner product making `b` orthonormal. -/
def AMap.IsPerp {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (U : MGSub F) (g : AMap F) : Prop :=
  ∀ α, ∀ u ∈ U.U α, ∑ i, g.coef b α i * (b.repr u i : ℝ) = 0

/-- `E'` is the normal representative of the coset `E · exp U`. -/
def AMap.IsTau {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (U : MGSub F) (E E' : AMap F) : Prop :=
  E'.IsPerp b U ∧ ∃ D : AMap F, D.InExp U ∧ E = E' * D

/-! ### temporal indices and the visible size -/

/-- `α₁ + α₂ > 0`. -/
def Temporal (α : MultiIndex) : Prop := 0 < α 1 + α 2
instance : DecidablePred Temporal := fun α => inferInstanceAs (Decidable (0 < α 1 + α 2))

/-- Euclidean norm of `(log g)_α`. -/
noncomputable def AMap.coefNorm {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (g : AMap F)
    (α : MultiIndex) : ℝ := Real.sqrt (∑ i, g.coef b α i ^ 2)

/-- multi-indices of degree `≤ s` lie in this finite box -/
noncomputable def idxBox (s : ℕ) : Finset MultiIndex :=
  Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Var => s))

/-- `𝒱_A(E) = max_{α temporal} A^α ‖(log E)_α‖`, empty maximum `0`. -/
noncomputable def AMap.visible {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (A : Var → ℝ)
    (g : AMap F) : ℝ :=
  (((idxBox s).filter Temporal).sup
    fun α => Real.toNNReal (monomialScale A α * g.coefNorm b α) : NNReal)


end Group

/-! ### item 2: closure and `τ_U` -/

/-- structural data of logarithmic complexity `≤ p` for a basis of a Lie algebra:
dimension and rational structure constants (a part of `RationalFilteredNilmanifold.GeometryComplexityLE`). -/
def BasisControlled {L : Type*} [LieRing L] [LieAlgebra ℚ L] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ L) (p : ℝ) : Prop :=
  (Fintype.card ι : ℝ) ≤ p ∧ ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p

theorem AMap.coef_inv {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} (b : Module.Basis ι ℚ L) (g : AMap F) (α : MultiIndex) (i : ι) :
    (g⁻¹).coef b α i = - g.coef b α i := by
  simp [AMap.coef, AMap.log, NilpotentLieBCHGroup.coord_inv]

theorem AMap.isSlow_inv {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} (b : Module.Basis ι ℚ L) (A : Var → ℝ) (B : ℝ) (g : AMap F) :
    (g⁻¹).IsSlow b A B ↔ g.IsSlow b A B := by
  simp only [AMap.IsSlow, AMap.coef_inv, abs_neg]

/-- slowness is monotone in the sides: decreasing a side relaxes the bounds (used in
`n4_separation_argument`, source lines 332-333). -/
theorem AMap.IsSlow.mono_sides {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} {b : Module.Basis ι ℚ L} {A A' : Var → ℝ} {B : ℝ} {g : AMap F}
    (hA' : ∀ i, 0 < A' i) (hle : ∀ i, A' i ≤ A i) (h : g.IsSlow b A B) : g.IsSlow b A' B := by
  intro α i
  have hpos : 0 < monomialScale A' α :=
    Finset.prod_pos (fun j _ => pow_pos (hA' j) _)
  have hle' : monomialScale A' α ≤ monomialScale A α := by
    unfold monomialScale Finsupp.prod
    exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hA' j).le _)
      (fun j _ => pow_le_pow_left₀ (hA' j).le (hle j) _)
  have hB : 0 ≤ B := by
    by_contra hB
    rw [not_le] at hB
    have := div_neg_of_neg_of_pos hB (hpos.trans_le hle')
    linarith [(abs_nonneg (g.coef b α i)), h α i]
  exact (h α i).trans (div_le_div_of_nonneg_left hB hpos hle')

/-- inverse bound for the visible size: `𝒱_A(E⁻¹) = 𝒱_A(E)` (inversion is negation in log coordinates). -/
theorem AMap.visible_inv {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} (b : Module.Basis ι ℚ L) (A : Var → ℝ) (g : AMap F) :
    (g⁻¹).visible b A = g.visible b A := by
  simp [AMap.visible, AMap.coefNorm, AMap.coef_inv]

end MultilinearJumps.Nilseq
