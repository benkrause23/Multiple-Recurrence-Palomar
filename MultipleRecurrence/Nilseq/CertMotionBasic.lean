module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Nilseq.QuotObsMain
public import MultipleRecurrence.Nilseq.PeriodicMain
public import MultipleRecurrence.Nilseq.LiftMain
public import MultipleRecurrence.Nilseq.LiftExists

/-! # Property N4 layer: `cert_motion`, bookkeeping lemmas

Budget chains `chain K n t`, monotonicity of `Splitting`, `HeightLE`, `PiControlled` in the budget
parameters, the height of `V_W`, and `Nonempty` of the quotient basis from a positive visible size.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace W70A

/-! ### budget chains -/

/-- `n`-fold iterate of the budget map `x ↦ (x + K)^K`. -/
noncomputable def chain (K : ℕ) : ℕ → ℝ → ℝ
  | 0, t => t
  | n + 1, t => TauAux.bd K (chain K n t)

theorem chain_succ (K n : ℕ) (t : ℝ) : chain K (n + 1) t = TauAux.bd K (chain K n t) := rfl

theorem chain_nonneg {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht : 0 ≤ t) : ∀ n, 0 ≤ chain K n t
  | 0 => ht
  | n + 1 => by
      rw [chain_succ]; unfold TauAux.bd
      exact pow_nonneg (by have := chain_nonneg hK ht n; positivity) _

theorem le_chain_succ {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    chain K n t ≤ chain K (n + 1) t := by
  rw [chain_succ]; exact TauAux.le_bd' (chain_nonneg hK ht n) hK

theorem chain_mono {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht : 0 ≤ t) {n m : ℕ} (h : n ≤ m) :
    chain K n t ≤ chain K m t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_chain_succ hK ht _)

theorem chain_good {K : ℕ} (hK : 1 ≤ K) : ∀ n, W66D.Good (chain K n)
  | 0 => W66D.good_id
  | n + 1 => (chain_good hK n).bd K hK

theorem chain_two_le {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht : 2 ≤ t) (n : ℕ) : 2 ≤ chain K n t :=
  ht.trans (chain_mono hK (by linarith) (Nat.zero_le n))

/-- a budget step dominates a fixed linear function. -/
theorem lin_le_bd {K : ℕ} (hK : 8 ≤ K) {x : ℝ} (hx : 0 ≤ x) : 7 * x + 10 ≤ TauAux.bd K x := by
  have h1 : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (x + K) ^ 2 ≤ (x + K) ^ K :=
    pow_le_pow_right₀ (by linarith) (by omega)
  unfold TauAux.bd
  nlinarith

theorem lin_le_chain {K : ℕ} (hK : 8 ≤ K) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    7 * chain K n t + 10 ≤ chain K (n + 1) t := by
  rw [chain_succ]; exact lin_le_bd hK (chain_nonneg (by omega) ht n)

/-! ### monotonicity -/

section Mono
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}

theorem splitting_mono {ι : Type*} [Fintype ι] {b : Module.Basis ι ℚ L} {A : Var → ℝ}
    (hA : ∀ i, 0 < A i) {B B' : ℝ} {m : ℕ} {U : MGSub F} {q : AMap F} (Sp : Splitting b A B m U q)
    (hB : B ≤ B') : ∃ Sp' : Splitting b A B' m U q,
      Sp'.E = Sp.E ∧ Sp'.Φ = Sp.Φ ∧ Sp'.R = Sp.R :=
  ⟨{ E := Sp.E, Φ := Sp.Φ, R := Sp.R, mul_eq := Sp.mul_eq, E_norm := Sp.E_norm,
     R_norm := Sp.R_norm, slow := TauAux.isSlow_mono_bound hA Sp.slow hB, mid := Sp.mid,
     rat := Sp.rat }, rfl, rfl, rfl⟩

theorem heightLE_mono {ι : Type*} [Fintype ι] {b : Module.Basis ι ℚ L} {p p' : ℝ} {U : MGSub F}
    (h : U.HeightLE b p) (hp : p ≤ p') : U.HeightLE b p' := by
  intro α
  obtain ⟨k, v, h1, h2⟩ := h α
  exact ⟨k, v, h1, fun i j => (h2 i j).trans hp⟩

end Mono

section PiMono
variable {L ι ιb : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype ιb] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
  (b : Module.Basis ι ℚ L) (bbar : Module.Basis ιb ℚ (Hq F W))

theorem piControlled_mono {t t' : ℝ} (h : PiControlled F W b bbar t) (htt : t ≤ t') :
    PiControlled F W b bbar t' := by
  obtain ⟨h1, lift, h2, h3, K, hK0, hK, h4⟩ := h
  have he : Real.exp t ≤ Real.exp t' := Real.exp_le_exp.mpr htt
  refine ⟨fun g hg α j => (h1 g hg α j).trans
      (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
    lift, h2, fun A B gb hn hs => ?_, K, hK0, hK.trans he, h4⟩
  have := h3 A B gb hn hs
  intro α i
  have h0 : 0 ≤ Real.exp t * (B / monomialScale A α) := by
    rw [← mul_div_assoc]; exact (abs_nonneg _).trans (this α i)
  have hc : 0 ≤ B / monomialScale A α := (mul_nonneg_iff_of_pos_left (Real.exp_pos t)).mp h0
  refine (this α i).trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right he hc

end PiMono

/-! ### the empty basis has visible size zero -/

theorem visible_empty {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [IsEmpty ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} (b : Module.Basis ι ℚ L) (A : Var → ℝ) (g : AMap F) :
    g.visible b A = 0 := by
  unfold AMap.visible AMap.coefNorm
  simp

theorem nonempty_of_visible_pos {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    {F : NilpotentLieFiltration L s} (b : Module.Basis ι ℚ L) (A : Var → ℝ) (g : AMap F)
    (h : 0 < g.visible b A) : Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  rw [visible_empty b A g] at h
  exact lt_irrefl _ h


/-! ### the height of `V_W` -/

section VHeight
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)

open NilpotentLieFiltration in
theorem vsub_heightLE (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (w : Fin d → ℕ)
    (hw : AdaptedBasis D w) (p : ℝ) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∃ v : Fin d → D.filtration.AssociatedGraded, Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        ∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hw).repr (v i) j) ≤ p) :
    (Vsub D.filtration W).HeightLE D.basis ((p + 1 + (p + 1 + 2) ^ 7 + 2) ^ 9) := by
  obtain ⟨v, hspan, hh⟩ := hv
  have hp1 : 0 ≤ p + 1 := by linarith
  obtain ⟨B, hB1, hBb, he⟩ := D.filtration.exists_uniform_refiltration_layer_bases D.basis w hw W v hspan
    (H := ⌈Real.exp p⌉₊) (one_le_ceil_exp p)
    (fun i k => rationalHeightLE_ceil_exp (hh i k)) (p := p + 1) hp1
    (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith))
    (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith))
    (ceil_exp_le_exp_add_one hp)
  intro α
  by_cases hα : α = 0
  · have : (Vsub D.filtration W).U α = ⊥ := by
      rw [hα]; exact (Vsub D.filtration W).zero_eq
    rw [this]
    exact ⟨0, Fin.elim0, by simp, fun i => i.elim0⟩
  · have hU : (Vsub D.filtration W).U α = D.filtration.gradedRefiltrationLayer W (deg α) := by
      simp [Vsub, MGSub.ofGraded, MGSub.pointwise, hα]
    rw [hU]
    obtain ⟨e, he'⟩ := he (deg α)
    refine ⟨_, fun i => (e i : L), ?_, fun i j => rationalLogHeight_le_of_height (he' i j) hBb⟩
    have h2 := congrArg (Submodule.map (D.filtration.gradedRefiltrationLayer W (deg α)).subtype) e.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h2
    refine Eq.trans ?_ h2
    congr 1
    ext y; simp

end VHeight

end W70A

end MultilinearJumps.Nilseq

end
