module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Nilseq.PiChar
public import MultipleRecurrence.Nilseq.ClosureVisible
public import MultipleRecurrence.Nilseq.ClosureRational

/-! # Property N4 layer: the motion lift, basic API

Budget algebra (`Good`: functions of `t` bounded by `(t + C)^C`), closure of `Normalized` and of
`exp U` under products and inverses, `Π 1 = 1`, `Π g⁻¹ = (Π g)⁻¹`, monomial maps, and the
consequences of `PiControlled` for slowness and the visible size.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W66D

/-! ### budget algebra -/

/-- `f` is bounded by `(t + C)^C` for `t ≥ 2`, and nonnegative. -/
def Good (f : ℝ → ℝ) : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ t : ℝ, 2 ≤ t → 0 ≤ f t ∧ f t ≤ TauAux.bd C t

theorem Good.bound {f : ℝ → ℝ} (h : Good f) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ C' : ℕ, C ≤ C' → ∀ t : ℝ, 2 ≤ t → f t ≤ TauAux.bd C' t := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun C' hC' t ht => ?_⟩
  exact (h t ht).2.trans (TauAux.bd_mono_C (by linarith) (by omega) hC')

theorem good_id : Good (fun t => t) :=
  ⟨2, le_rfl, fun t ht => ⟨by linarith, TauAux.le_bd' (by linarith) (by norm_num)⟩⟩

theorem good_const (c : ℕ) : Good (fun _ => (c : ℝ)) := by
  refine ⟨max c 2, le_max_right _ _, fun t ht => ⟨Nat.cast_nonneg _, ?_⟩⟩
  have h1 := TauAux.le_bd (show 0 ≤ t by linarith) (show 1 ≤ max c 2 by omega)
  have h2 : (c : ℝ) ≤ ((max c 2 : ℕ) : ℝ) := by exact_mod_cast le_max_left c 2
  linarith

theorem Good.mono {f g : ℝ → ℝ} (hg : Good g) (h0 : ∀ t, 2 ≤ t → 0 ≤ f t)
    (h : ∀ t, 2 ≤ t → f t ≤ g t) : Good f := by
  obtain ⟨C, hC, hg⟩ := hg
  exact ⟨C, hC, fun t ht => ⟨h0 t ht, (h t ht).trans (hg t ht).2⟩⟩

theorem Good.add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun t => f t + g t) := by
  obtain ⟨C₁, hC₁, hf⟩ := hf
  obtain ⟨C₂, hC₂, hg⟩ := hg
  refine ⟨max C₁ C₂ + 2, by omega, fun t ht => ⟨add_nonneg (hf t ht).1 (hg t ht).1, ?_⟩⟩
  have ht0 : 0 ≤ t := by linarith
  have h1 := (hf t ht).2.trans (TauAux.bd_mono_C ht0 (by omega) (le_max_left C₁ C₂))
  have h2 := (hg t ht).2.trans (TauAux.bd_mono_C ht0 (by omega) (le_max_right C₁ C₂))
  have h3 := TauAux.two_bd_add_two_le ht0 (show 2 ≤ max C₁ C₂ by omega)
  linarith

theorem Good.mul {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun t => f t * g t) := by
  obtain ⟨C₁, hC₁, hf⟩ := hf
  obtain ⟨C₂, hC₂, hg⟩ := hg
  refine ⟨2 * max C₁ C₂, by omega, fun t ht => ⟨mul_nonneg (hf t ht).1 (hg t ht).1, ?_⟩⟩
  have ht0 : 0 ≤ t := by linarith
  have h1 := (hf t ht).2.trans (TauAux.bd_mono_C ht0 (by omega) (le_max_left C₁ C₂))
  have h2 := (hg t ht).2.trans (TauAux.bd_mono_C ht0 (by omega) (le_max_right C₁ C₂))
  calc f t * g t ≤ TauAux.bd (max C₁ C₂) t * TauAux.bd (max C₁ C₂) t :=
        mul_le_mul h1 h2 (hg t ht).1 (by
          have := TauAux.one_le_bd ht0 (show 1 ≤ max C₁ C₂ by omega); linarith)
    _ = (t + (max C₁ C₂ : ℕ)) ^ (2 * max C₁ C₂) := by
        unfold TauAux.bd; rw [← pow_add]; ring_nf
    _ ≤ (t + ((2 * max C₁ C₂ : ℕ) : ℝ)) ^ (2 * max C₁ C₂) := by
        apply pow_le_pow_left₀ (by positivity)
        have : (max C₁ C₂ : ℝ) ≤ ((2 * max C₁ C₂ : ℕ) : ℝ) := by
          exact_mod_cast (by omega : max C₁ C₂ ≤ 2 * max C₁ C₂)
        push_cast at this ⊢
        linarith

theorem Good.bd {f : ℝ → ℝ} (hf : Good f) (c : ℕ) (hc : 1 ≤ c) :
    Good (fun t => TauAux.bd c (f t)) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C * c + C + c, by nlinarith, fun t ht => ⟨?_, ?_⟩⟩
  · unfold TauAux.bd; exact pow_nonneg (by have := (hf t ht).1; positivity) _
  · exact (TauAux.bd_mono_q (by linarith [(hf t ht).1]) (hf t ht).2).trans
      (TauAux.bd_comp (by linarith) (by omega) hc)

theorem Good.natMul (c : ℕ) {f : ℝ → ℝ} (hf : Good f) : Good (fun t => (c : ℝ) * f t) :=
  (good_const c).mul hf


/-! ### closure properties of `AMap` -/

section AMapBasic
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}

theorem coefficients_log_inv (g : AMap F) (α : MultiIndex) :
    coefficients (g⁻¹).log α = - coefficients g.log α := by
  simp [AMap.log, NilpotentLieBCHGroup.coord_inv]

theorem normalized_mul {g h : AMap F} (hg : g.Normalized) (hh : h.Normalized) :
    (g * h).Normalized :=
  (TauAux.normalized_iff_vanish _).mpr
    (TauAux.vanish_mul ((TauAux.normalized_iff_vanish _).mp hg)
      ((TauAux.normalized_iff_vanish _).mp hh))

theorem normalized_inv {g : AMap F} (hg : g.Normalized) : (g⁻¹).Normalized := by
  unfold AMap.Normalized at *
  rw [coefficients_log_inv, hg, neg_zero]

theorem normalized_one : (1 : AMap F).Normalized := by
  unfold AMap.Normalized
  rw [TauAux.log_one]
  simp

theorem inExp_inv {U : MGSub F} {g : AMap F} (hg : g.InExp U) : (g⁻¹).InExp U := by
  intro α
  rw [coefficients_log_inv]
  exact Submodule.neg_mem _ (hg α)

theorem inExp_one (U : MGSub F) : (1 : AMap F).InExp U := by
  intro α
  rw [TauAux.log_one]
  simp

end AMapBasic

section PiBasic
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem PiMap_one : PiMap F W 1 = 1 := by
  refine PiRel_unique F W (PiMap_rel F W 1 (inExp_one _)) ?_
  intro α
  refine ⟨0, ?_, ?_⟩
  · rw [TauAux.log_one]; simp
  · rw [TauAux.log_one]; simp

theorem PiMap_inv (g : AMap F) (hg : g.InExp (Vsub F W)) :
    PiMap F W g⁻¹ = (PiMap F W g)⁻¹ := by
  have h := PiMap_mul F W g g⁻¹ hg (inExp_inv hg)
  rw [mul_inv_cancel, PiMap_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end PiBasic

/-! ### monomial maps -/

section Mono
variable {G : Type*} [LieRing G] [LieAlgebra ℚ G] {n : ℕ} (E : NilpotentLieFiltration G n)

/-- the map with logarithm `v^α c` -/
noncomputable def monoA (α : MultiIndex) (c : ℝ ⊗[ℚ] G)
    (hc : c ∈ (E.realLayer (deg α)).toSubmodule) : AMap E :=
  ⟨⟨monomial α c, by
    rw [mem_adapted_iff]
    intro β
    rw [coefficients_monomial, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hc
    · exact Submodule.zero_mem _⟩⟩

theorem coefficients_monoA (α : MultiIndex) (c : ℝ ⊗[ℚ] G)
    (hc : c ∈ (E.realLayer (deg α)).toSubmodule) (β : MultiIndex) :
    coefficients (monoA E α c hc).log β = if α = β then c else 0 := by
  change coefficients (monomial α c) β = _
  rw [coefficients_monomial, Finsupp.single_apply]

theorem monoA_normalized {α : MultiIndex} (hα : α ≠ 0) (c : ℝ ⊗[ℚ] G)
    (hc : c ∈ (E.realLayer (deg α)).toSubmodule) : (monoA E α c hc).Normalized := by
  unfold AMap.Normalized
  rw [coefficients_monoA]
  simp [hα]

end Mono

/-! ### consequences of `PiControlled` -/

theorem idxBox_mono (s : ℕ) : idxBox s ⊆ idxBox (s + 1) := by
  intro α hα
  unfold idxBox at *
  rw [Finset.mem_Iic] at *
  intro i
  have := hα i
  have e1 : (Finsupp.equivFunOnFinite.symm (fun _ : Var => s)) i = s := rfl
  have e2 : (Finsupp.equivFunOnFinite.symm (fun _ : Var => s + 1)) i = s + 1 := rfl
  omega

section PiCtl
variable {L ι ιb : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype ιb] {s : ℕ}
  {F : NilpotentLieFiltration L (s + 1)} {W : LieSubalgebra ℚ F.AssociatedGraded}
  {b : Module.Basis ι ℚ L} {bbar : Module.Basis ιb ℚ (Hq F W)} {t : ℝ}

/-- `Π` preserves slowness at the cost `e^t · dim`. -/
theorem slow_pi (h : PiControlled F W b bbar t) {g : AMap F} (hg : g.InExp (Vsub F W))
    {A : Var → ℝ} (hA : ∀ i, 0 < A i) {B : ℝ} (hs : g.IsSlow b A B) :
    (PiMap F W g).IsSlow bbar A (Real.exp t * (Fintype.card ι * B)) := by
  intro α j
  have hpos := monomialScale_pos A hA α
  calc |(PiMap F W g).coef bbar α j| ≤ Real.exp t * ∑ i, |g.coef b α i| := h.1 g hg α j
    _ ≤ Real.exp t * ∑ _i : ι, B / monomialScale A α := by
        gcongr with i _
        exact hs α i
    _ = Real.exp t * (Fintype.card ι * B) / monomialScale A α := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

/-- `Π` is Lipschitz for the visible size. -/
theorem visible_pi (h : PiControlled F W b bbar t) {g : AMap F} (hg : g.InExp (Vsub F W))
    {A : Var → ℝ} (hA : ∀ i, 0 < A i) :
    (PiMap F W g).visible bbar A ≤
      ((Fintype.card ιb : ℝ) * (Real.exp t * Fintype.card ι)) * g.visible b A := by
  have hv0 := ClosureAux.visible_nonneg b A g
  refine ClosureAux.visible_le bbar _ (by positivity) ?_
  intro α hα hT
  have hpos := monomialScale_pos A hA α
  have h1 : (PiMap F W g).coefNorm bbar α ≤
      (Fintype.card ιb : ℝ) * (Real.exp t * ((Fintype.card ι : ℝ) * g.coefNorm b α)) := by
    refine (ClosureAux.coefNorm_le_sum bbar _ α).trans ?_
    calc ∑ j, |(PiMap F W g).coef bbar α j| ≤ ∑ _j : ιb, Real.exp t * ∑ i, |g.coef b α i| :=
          Finset.sum_le_sum fun j _ => h.1 g hg α j
      _ = (Fintype.card ιb : ℝ) * (Real.exp t * ∑ i, |g.coef b α i|) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ (Fintype.card ιb : ℝ) * (Real.exp t * ((Fintype.card ι : ℝ) * g.coefNorm b α)) := by
          gcongr
          calc ∑ i, |g.coef b α i| ≤ ∑ _i : ι, g.coefNorm b α :=
                Finset.sum_le_sum fun i _ => ClosureAux.abs_coef_le_coefNorm b g α i
            _ = (Fintype.card ι : ℝ) * g.coefNorm b α := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  calc monomialScale A α * (PiMap F W g).coefNorm bbar α
      ≤ monomialScale A α * ((Fintype.card ιb : ℝ) * (Real.exp t * ((Fintype.card ι : ℝ) *
          g.coefNorm b α))) := mul_le_mul_of_nonneg_left h1 hpos.le
    _ = ((Fintype.card ιb : ℝ) * (Real.exp t * Fintype.card ι)) * (monomialScale A α * g.coefNorm b α) := by
        ring
    _ ≤ ((Fintype.card ιb : ℝ) * (Real.exp t * Fintype.card ι)) * g.visible b A :=
        mul_le_mul_of_nonneg_left (ClosureAux.le_visible hA b g (idxBox_mono s hα) hT) (by positivity)

end PiCtl

end W66D
end MultilinearJumps.Nilseq

end
