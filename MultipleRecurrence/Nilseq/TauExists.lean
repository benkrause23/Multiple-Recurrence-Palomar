module

public import MultipleRecurrence.Nilseq.ClosureVisible
public import MultipleRecurrence.Nilseq.TauProj

/-!
# Normal representative `τ_U`: existence and uniqueness

For a normalized `E`, the representative `τ_U(E)` of `E · exp U` (logarithmic coefficients
perpendicular to every `U_α`) is built by the degree recursion of [NS] Theorem B: if `e · d` agrees
with `E` through degree `j`, with `e ⟂ U` and `d ∈ exp U` supported in degrees `≤ j`, add to `e`
and `d` the `U_α^⊥` and `U_α` components of the defect `E_α − (e d)_α` in degree `j+1`
(`step_aux`, via `step_agree`).  Uniqueness is the same triangularity: two representatives differ,
in each degree, by a vector that is both in `U_α` and perpendicular to it.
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
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (U : MGSub F)

theorem repr_one_tmul (u : L) (i : ι) :
    (b.baseChange ℝ).repr ((1 : ℝ) ⊗ₜ[ℚ] u) i = ((b.repr u i : ℚ) : ℝ) := by
  rw [Module.Basis.baseChange_repr_tmul]
  simp [Rat.smul_def]

theorem isPerp_iff (g : AMap F) : g.IsPerp b U ↔ ∀ α, ∀ k ∈ U.real α,
    ∑ i, (b.baseChange ℝ).repr k i * (b.baseChange ℝ).repr (coefficients g.log α) i = 0 := by
  constructor
  · intro h α k hk
    unfold MGSub.real at hk
    rw [Submodule.baseChange_eq_span] at hk
    refine Submodule.span_induction (p := fun k _ =>
      ∑ i, (b.baseChange ℝ).repr k i * (b.baseChange ℝ).repr (coefficients g.log α) i = 0)
      ?_ ?_ ?_ ?_ hk
    · rintro x ⟨u, hu, rfl⟩
      have := h α u hu
      simp only [AMap.coef] at this
      simp only [TensorProduct.mk_apply, repr_one_tmul]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp
    · intro x y _ _ hx hy
      simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro a x _ hx
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  · intro h α u hu
    have := h α ((1 : ℝ) ⊗ₜ[ℚ] u) (Submodule.tmul_mem_baseChange_of_mem 1 hu)
    simp only [repr_one_tmul] at this
    simp only [AMap.coef]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem normalized_iff_vanish (g : AMap F) : g.Normalized ↔ Vanish 0 g := by
  constructor
  · intro h β hβ
    have : β = 0 := (deg_eq_zero_iff β).mp (Nat.le_zero.mp hβ)
    subst this
    exact h
  · intro h
    exact h 0 (by simp [deg_zero])

theorem real_le_layer (α : MultiIndex) : U.real α ≤ (F.realLayer (deg α)).toSubmodule := by
  unfold MGSub.real
  exact Submodule.baseChange_mono ℝ (U.le_layer α)


/-- invariants of the degree recursion: `e` is perpendicular, `d ∈ exp U`, both supported in total
degree `≤ j`, and `e d` agrees with `E` through degree `j`. -/
structure TauInv (j : ℕ) (E e d : AMap F) : Prop where
  e0 : Vanish 0 e
  d0 : Vanish 0 d
  esupp : ∀ β, j < deg β → coefficients e.log β = 0
  dsupp : ∀ β, j < deg β → coefficients d.log β = 0
  perp : e.IsPerp b U
  mid : d.InExp U
  agree : AMap.AgreeUpTo j (e * d) E

theorem log_one : (1 : AMap F).log = 0 := rfl

theorem tauInv_zero {E : AMap F} (hE : E.Normalized) : TauInv b U 0 E 1 1 where
  e0 := vanish_one 0
  d0 := vanish_one 0
  esupp := fun β _ => by
    change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) β = 0
    simp
  dsupp := fun β _ => by
    change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) β = 0
    simp
  perp := by
    intro α u _
    simp [AMap.coef, log_one]
  mid := by
    intro α
    change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) α ∈ _
    simp
  agree := by
    intro β hβ
    have : β = 0 := (deg_eq_zero_iff β).mp (Nat.le_zero.mp hβ)
    subst this
    rw [mul_one, log_one]
    have h0 : coefficients E.log 0 = 0 := hE
    rw [h0]
    simp


/-- the perpendicular correction in degree `j+1` -/
noncomputable def corrU (x : MultiIndex → ℝ ⊗[ℚ] L) (β : MultiIndex) : ℝ ⊗[ℚ] L :=
  x β - proj b (U.real β) (x β)

/-- the correction in `U` in degree `j+1` -/
noncomputable def corrD (x : MultiIndex → ℝ ⊗[ℚ] L) (β : MultiIndex) : ℝ ⊗[ℚ] L :=
  proj b (U.real β) (x β)

theorem corrD_mem_layer (x : MultiIndex → ℝ ⊗[ℚ] L) (β : MultiIndex) :
    corrD b U x β ∈ F.realification.layer (deg β) :=
  real_le_layer U β (proj_mem b (U.real β) (x β))

theorem corrU_mem_layer (x : MultiIndex → ℝ ⊗[ℚ] L)
    (hx : ∀ β, x β ∈ F.realification.layer (deg β)) (β : MultiIndex) :
    corrU b U x β ∈ F.realification.layer (deg β) :=
  Submodule.sub_mem _ (hx β) (corrD_mem_layer b U x β)

theorem tauInv_succ_aux {j : ℕ} {E e d : AMap F} (x : MultiIndex → ℝ ⊗[ℚ] L)
    (hxdef : ∀ β, x β = coefficients E.log β - coefficients (e * d).log β)
    (h : TauInv b U j E e d)
    (hu : ∀ β, corrU b U x β ∈ F.realification.layer (deg β))
    (hv : ∀ β, corrD b U x β ∈ F.realification.layer (deg β)) :
    TauInv b U (j + 1) E (addSlice e (j + 1) (corrU b U x) hu)
      (addSlice d (j + 1) (corrD b U x) hv) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    have hne : deg β ≠ j + 1 := by omega
    rw [coefficients_addSlice]
    simp only [hne, ↓reduceIte, add_zero]
    exact h.e0 β hβ
  · intro β hβ
    have hne : deg β ≠ j + 1 := by omega
    rw [coefficients_addSlice]
    simp only [hne, ↓reduceIte, add_zero]
    exact h.d0 β hβ
  · intro β hβ
    have hne : deg β ≠ j + 1 := by omega
    rw [coefficients_addSlice]
    simp only [hne, ↓reduceIte, add_zero]
    exact h.esupp β (by omega)
  · intro β hβ
    have hne : deg β ≠ j + 1 := by omega
    rw [coefficients_addSlice]
    simp only [hne, ↓reduceIte, add_zero]
    exact h.dsupp β (by omega)
  · rw [isPerp_iff]
    intro α k hk
    rw [coefficients_addSlice]
    by_cases hα : deg α = j + 1
    · simp only [hα, ↓reduceIte, h.esupp α (by omega), zero_add]
      exact proj_perp b (U.real α) (x α) hk
    · simp only [hα, ↓reduceIte, add_zero]
      exact (isPerp_iff b U e).mp h.perp α k hk
  · intro α
    rw [coefficients_addSlice]
    by_cases hα : deg α = j + 1
    · simp only [hα, ↓reduceIte, h.dsupp α (by omega), zero_add]
      exact proj_mem b (U.real α) (x α)
    · simp only [hα, ↓reduceIte, add_zero]
      exact h.mid α
  · refine step_agree (su := sliceA (F := F) (j + 1) (corrU b U x) hu)
      (sd := sliceA (F := F) (j + 1) (corrD b U x) hv) h.e0 h.d0 ?_ ?_ h.agree ?_ ?_ ?_
    · intro β hβ
      rw [coefficients_sliceA]
      have hne : deg β ≠ j + 1 := by omega
      simp only [hne, ↓reduceIte]
    · intro β hβ
      rw [coefficients_sliceA]
      have hne : deg β ≠ j + 1 := by omega
      simp only [hne, ↓reduceIte]
    · intro β hβ
      rw [coefficients_sliceA, coefficients_sliceA]
      simp only [hβ, ↓reduceIte, corrU, corrD, sub_add_cancel, hxdef]
    · intro β _
      rw [coefficients_addSlice, coefficients_sliceA]
    · intro β _
      rw [coefficients_addSlice, coefficients_sliceA, add_comm]

theorem step_aux {j : ℕ} {E e d : AMap F} (h : TauInv b U j E e d) :
    ∃ e' d' : AMap F, TauInv b U (j + 1) E e' d' ∧
      (∀ β, deg β ≠ j + 1 → coefficients e'.log β = coefficients e.log β ∧
        coefficients d'.log β = coefficients d.log β) ∧
      (∀ β, deg β = j + 1 → ∃ y : ℝ ⊗[ℚ] L, y = coefficients E.log β - coefficients (e * d).log β ∧
        coefficients e'.log β = y - proj b (U.real β) y ∧
        coefficients d'.log β = proj b (U.real β) y) := by
  obtain ⟨x, hxdef⟩ : ∃ x : MultiIndex → ℝ ⊗[ℚ] L,
      ∀ β, x β = coefficients E.log β - coefficients (e * d).log β := ⟨_, fun _ => rfl⟩
  have hxl : ∀ β, x β ∈ F.realification.layer (deg β) := fun β => by
    rw [hxdef]
    exact Submodule.sub_mem _ (coefficients_log_mem E β) (coefficients_log_mem (e * d) β)
  have hu := corrU_mem_layer b U x hxl
  have hv := corrD_mem_layer b U x
  refine ⟨addSlice e (j + 1) (corrU b U x) hu, addSlice d (j + 1) (corrD b U x) hv,
    tauInv_succ_aux b U x hxdef h hu hv, ?_, ?_⟩
  · intro β hβ
    rw [coefficients_addSlice, coefficients_addSlice]
    simp [hβ]
  · intro β hβ
    refine ⟨x β, hxdef β, ?_, ?_⟩
    · rw [coefficients_addSlice]
      simp only [hβ, ↓reduceIte, h.esupp β (by omega), zero_add]
      rfl
    · rw [coefficients_addSlice]
      simp only [hβ, ↓reduceIte, h.dsupp β (by omega), zero_add]
      rfl

theorem tauInv_exists {E : AMap F} (hE : E.Normalized) (j : ℕ) : ∃ e d : AMap F, TauInv b U j E e d := by
  induction j with
  | zero => exact ⟨1, 1, tauInv_zero b U hE⟩
  | succ j ih =>
    obtain ⟨e, d, h⟩ := ih
    obtain ⟨e', d', h', _⟩ := step_aux b U h
    exact ⟨e', d', h'⟩

theorem exists_tau {E : AMap F} (hE : E.Normalized) : ∃ E' : AMap F, E.IsTau b U E' := by
  obtain ⟨e, d, h⟩ := tauInv_exists b U hE s
  exact ⟨e, h.perp, d, h.mid, (eq_of_agree h.agree).symm⟩

theorem vanish_of_inExp {D : AMap F} (hD : D.InExp U) : Vanish 0 D := by
  intro β hβ
  have : β = 0 := (deg_eq_zero_iff β).mp (Nat.le_zero.mp hβ)
  subst this
  have h := hD 0
  rw [MGSub.real, U.zero_eq, Submodule.baseChange_bot] at h
  exact (Submodule.mem_bot ℝ).mp h

theorem agree_mul_of_vanish {k : ℕ} (g : AMap F) {D : AMap F} (hD : Vanish k D) :
    AMap.AgreeUpTo k (g * D) g := by
  apply piHom_eq_iff.mp
  rw [map_mul, piHom_eq_one_iff.mpr hD, mul_one]

theorem vanish_of_isTau_left {E E' : AMap F} (hE : E.Normalized) (h : E.IsTau b U E') :
    Vanish 0 E' := by
  obtain ⟨_, D, hD, hED⟩ := h
  have h1 := agree_mul_of_vanish E' (vanish_of_inExp U hD)
  rw [← hED] at h1
  intro β hβ
  rw [← h1 β hβ]
  exact (normalized_iff_vanish E).mp hE β hβ

theorem tau_unique_aux {E E₁ E₂ D₁ D₂ : AMap F} (hE : E.Normalized)
    (h1 : E₁.IsPerp b U) (hD1 : D₁.InExp U) (e1 : E = E₁ * D₁)
    (h2 : E₂.IsPerp b U) (hD2 : D₂.InExp U) (e2 : E = E₂ * D₂) (j : ℕ) :
    AMap.AgreeUpTo j E₁ E₂ ∧ AMap.AgreeUpTo j D₁ D₂ := by
  have hE1 : Vanish 0 E₁ := vanish_of_isTau_left b U hE ⟨h1, D₁, hD1, e1⟩
  have hE2 : Vanish 0 E₂ := vanish_of_isTau_left b U hE ⟨h2, D₂, hD2, e2⟩
  have hv1 := vanish_of_inExp U hD1
  have hv2 := vanish_of_inExp U hD2
  induction j with
  | zero =>
    refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
    · rw [hE1 β hβ, hE2 β hβ]
    · rw [hv1 β hβ, hv2 β hβ]
  | succ j ih =>
    obtain ⟨ihE, ihD⟩ := ih
    set z := E₂⁻¹ * E₁ with hz
    have hzv : Vanish j z := agree_vanish_inv_mul (fun β hβ => (ihE β hβ).symm)
    have hE1z : E₁ = E₂ * z := by rw [hz, mul_inv_cancel_left]
    have hD2z : D₂ = z * D₁ := by
      rw [hz, mul_assoc]
      have : E₁ * D₁ = E₂ * D₂ := e1.symm.trans e2
      rw [this, inv_mul_cancel_left]
    have hz1 : ∀ β, deg β ≤ j + 1 → coefficients E₁.log β = coefficients E₂.log β + coefficients z.log β := by
      intro β hβ
      conv_lhs => rw [hE1z]
      exact coefficients_mul_add' (k := j + 1) hE2 hzv (by omega) β hβ
    have hz2 : ∀ β, deg β ≤ j + 1 → coefficients D₂.log β = coefficients z.log β + coefficients D₁.log β := by
      intro β hβ
      conv_lhs => rw [hD2z]
      exact coefficients_mul_add' (k := j + 1) hzv hv1 (by omega) β hβ
    have key : ∀ β, deg β = j + 1 → coefficients E₁.log β = coefficients E₂.log β ∧
        coefficients D₁.log β = coefficients D₂.log β := by
      intro β hβ
      have a1 := hz1 β hβ.le
      have a2 := hz2 β hβ.le
      have hmem : coefficients D₂.log β - coefficients D₁.log β ∈ U.real β :=
        Submodule.sub_mem _ (hD2 β) (hD1 β)
      have hperp : ∀ k ∈ U.real β, ∑ i, (b.baseChange ℝ).repr k i *
          (b.baseChange ℝ).repr (coefficients E₂.log β - coefficients E₁.log β) i = 0 := by
        intro k hk
        have p1 := (isPerp_iff b U E₁).mp h1 β k hk
        have p2 := (isPerp_iff b U E₂).mp h2 β k hk
        simp only [map_sub, Finsupp.sub_apply, mul_sub, Finset.sum_sub_distrib, p1, p2, sub_zero]
      have hsum : (coefficients D₂.log β - coefficients D₁.log β) +
          (coefficients E₂.log β - coefficients E₁.log β) = 0 := by
        rw [a2, a1]
        abel
      obtain ⟨y0, z0⟩ := eq_zero_of_mem_of_perp b (U.real β) hmem hperp hsum
      exact ⟨(sub_eq_zero.mp z0).symm, (sub_eq_zero.mp y0).symm⟩
    refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
    · rcases Nat.lt_or_ge j (deg β) with h' | h'
      · exact (key β (by omega)).1
      · exact ihE β h'
    · rcases Nat.lt_or_ge j (deg β) with h' | h'
      · exact (key β (by omega)).2
      · exact ihD β h'

end

end TauAux

/-- NS/tau-representative, existence and uniqueness. -/
theorem exists_unique_tau {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} (b : Module.Basis ι ℚ L) (U : MGSub F) (E : AMap F)
    (hE : E.Normalized) : ∃! E' : AMap F, E.IsTau b U E' := by
  obtain ⟨e, he⟩ := TauAux.exists_tau b U hE
  refine ⟨e, he, fun e' he' => ?_⟩
  obtain ⟨p1, D1, hD1, e1⟩ := he'
  obtain ⟨p2, D2, hD2, e2⟩ := he
  exact TauAux.eq_of_agree (TauAux.tau_unique_aux b U hE p1 hD1 e1 p2 hD2 e2 s).1

end MultilinearJumps.Nilseq

end
