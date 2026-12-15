module

public import MultipleRecurrence.Nilseq.SeparationHeight
public import MultipleRecurrence.Nilseq.SeparationDual
public import MultipleRecurrence.Nilseq.CompatCommon
public import MultipleRecurrence.Nilseq.LabelExt

/-! # Property N4 layer: Step 3, the common splitting on the union of the labels

The extended algebras `U_j^{ext}` (and the full algebra, which makes the family non-empty), the
inclusion `⋂_j U_j^{ext} ⊆ U_e^{ext}` from `L_e ⊆ Σ_j L_j` (`iInf_ext_le`), and the common splitting
of `q_Λ*` into `⋂_j U_j^{ext}` (`sep_common`, from `compat_common_splitting`). -/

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

/-- the family of extended subalgebras on `Λs`, with the full subalgebra in the extra slot -/
noncomputable def extFam {κ : Type} {Λs : Finset Λ} (Λk : κ → Finset Λ) (hk : ∀ k, Λk k ⊆ Λs)
    (Uk : ∀ k, MGSub (piModel M (Λk k)).filtration) : Option κ → MGSub (piModel M Λs).filtration
  | none => fullSub M (Finset.empty_subset Λs)
  | some k => extendLabels M (hk k) (Uk k)

theorem heightLE_mono {L : Type*} [LieRing L] [LieAlgebra ℚ L] {n : ℕ} {F : NilpotentLieFiltration L n}
    {ι : Type*} [Fintype ι] {b : Module.Basis ι ℚ L} {U : MGSub F} {p q : ℝ}
    (h : U.HeightLE b p) (hpq : p ≤ q) : U.HeightLE b q := by
  intro α
  obtain ⟨k, v, hv, hh⟩ := h α
  exact ⟨k, v, hv, fun i j => (hh i j).trans hpq⟩

theorem iInf_ext_le {d : ℕ} (P : Padding M d) {κ : Type} {Λe Λs : Finset Λ} {Λk : κ → Finset Λ}
    (he : Λe ⊆ Λs) (hk : ∀ k, Λk k ⊆ Λs) (Ue : MGSub (piModel M Λe).filtration)
    (Uk : ∀ k, MGSub (piModel M (Λk k)).filtration)
    (hann : annihilator M P Ue ≤ ⨆ k, annihilator M P (Uk k)) (α : MultiIndex) :
    (MGSub.iInf (extFam M Λk hk Uk)).U α ≤ (extendLabels M he Ue).U α := by
  have hle : ∀ o, (MGSub.iInf (extFam M Λk hk Uk)).U α ≤ (extFam M Λk hk Uk o).U α :=
    fun o => iInf_le (fun o => (extFam M Λk hk Uk o).U α) o
  by_cases hα : α = 0
  · subst hα
    have h0 := hle none
    have : (extFam M Λk hk Uk none).U 0 = ⊥ := (extFam M Λk hk Uk none).zero_eq
    rw [this] at h0
    exact h0.trans bot_le
  · rw [← Submodule.baseChange_le_iff (A := ℝ)]
    intro x hx
    have hxl : x ∈ ((piModel M Λs).filtration.layer (deg α)).baseChange ℝ :=
      Submodule.baseChange_mono ℝ ((hle none).trans ((extFam M Λk hk Uk none).le_layer α)) hx
    exact duality M P he hk Ue Uk hann α hα x hxl
      (fun k => Submodule.baseChange_mono ℝ (hle (some k)) hx)

theorem sep_common (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (M : Λ → LabelModel s) (p : ℝ), 0 ≤ p →
      (∀ ℓ, (M ℓ).D.GeometryComplexityLE p) → ∀ (Λs : Finset Λ), (Λs.card : ℝ) ≤ p →
      ∀ {κ : Type} [Finite κ] (Λk : κ → Finset Λ) (hk : ∀ k, Λk k ⊆ Λs)
        (Uk : ∀ k, MGSub (piModel M (Λk k)).filtration),
      (∀ k, (Uk k).HeightLE (piModel M (Λk k)).basis p) →
      ∀ (A : Var → ℝ), (∀ i, Real.exp (((p + 2) ^ 2 + C) ^ C) ≤ A i) →
      ∀ (mk : κ → ℕ), (∀ k, 0 < mk k ∧ (mk k : ℝ) ≤ Real.exp p) →
      (∀ k, Nonempty (Splitting (piModel M (Λk k)).basis A (Real.exp p) (mk k) (Uk k)
        (qpi M (Λk k)))) →
      ∃ m' : ℕ, 0 < m' ∧ (m' : ℝ) ≤ Real.exp (((p + 2) ^ 2 + C) ^ C) ∧
        Nonempty (Splitting (piModel M Λs).basis A (Real.exp (((p + 2) ^ 2 + C) ^ C)) m'
          (MGSub.iInf (extFam M Λk hk Uk)) (qpi M Λs)) := by
  obtain ⟨Cs, hCs, hcs⟩ := compat_common_splitting s
  refine ⟨Cs, hCs, ?_⟩
  intro Λ _ _ M p hp hgeo Λs hcard κ _ Λk hk Uk hUh A hA mk hmk hSp
  classical
  have hp1 : p ≤ (p + 2) ^ 2 := by nlinarith
  have hb := basisControlled_pi M Λs hp hcard hgeo
  have hApos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le (Real.exp_pos _) (hA i)
  let mk' : Option κ → ℕ := fun o => o.elim 1 mk
  have hmk' : ∀ o, 0 < mk' o ∧ (mk' o : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    intro o
    cases o with
    | none =>
      refine ⟨Nat.one_pos, ?_⟩
      have := Real.one_le_exp (x := (p + 2) ^ 2) (by positivity)
      simpa [mk'] using this
    | some k => exact ⟨(hmk k).1, (hmk k).2.trans (Real.exp_le_exp.mpr hp1)⟩
  obtain ⟨m', hm'0, hm'le, hh, hsp⟩ := hcs (L := ∀ ℓ : Λs, (M ℓ).L) (F := (piModel M Λs).filtration)
    (b := (piModel M Λs).basis) ((p + 2) ^ 2) (by positivity) hb (extFam M Λk hk Uk)
    (by
      intro o
      cases o with
      | none => exact heightLE_mono (fullSub_height M (Finset.empty_subset Λs) hp hgeo) hp1
      | some k => exact heightLE_mono (extendLabels_height M (hk k) hp hgeo (Uk k) (hUh k)) hp1)
    A hA (qpi M Λs) (qpi_normalized M Λs) mk' hmk'
    (by
      intro o
      cases o with
      | none =>
        exact ⟨splitFull M (Finset.empty_subset Λs) (Real.exp_pos _).le hApos⟩
      | some k =>
        exact ⟨splitRelax hApos (Real.exp_le_exp.mpr hp1)
          (splitExtend M (hk k) hApos (Real.exp_pos _).le (Uk k) (hSp k).some)⟩)
  exact ⟨m', hm'0, hm'le, hsp⟩

end
end W72A

end MultilinearJumps.Nilseq

end
