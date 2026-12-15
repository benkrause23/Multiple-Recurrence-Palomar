module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import MultipleRecurrence.Analysis.Bohr

/-! # Decomposition of large characters by a dissociated list
If a list of frequencies is dissociated for the Bohr-type average `m̂_B` but appending one more
frequency breaks this, then the new frequency is a `{0, ±1}`-combination of the listed ones plus a
frequency with `|m̂_B| ≥ ρ` (Appendix A, `localap`, character selection). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace LargeCharDecomp

private lemma norm_neg_eq (N : ℕ) [NeZero N] (B : Finset (ZMod N)) (hB : ∀ x ∈ B, -x ∈ B)
    (f : ZMod N) :
    ‖(B.card : ℂ)⁻¹ * ∑ x ∈ B, (starRingEnd ℂ) (zchar N (-f) x)‖ =
      ‖(B.card : ℂ)⁻¹ * ∑ x ∈ B, (starRingEnd ℂ) (zchar N f x)‖ := by
  congr 2
  refine Finset.sum_bij (fun x _ => -x) (fun x hx => hB x hx) (fun a _ b _ h => neg_injective h)
    (fun b hb => ⟨-b, hB b hb, neg_neg b⟩) (fun x _ => ?_)
  rw [Bohr.zchar_eq, Bohr.zchar_eq]
  congr 2
  ring

end LargeCharDecomp

theorem large_char_decomp (N : ℕ) [NeZero N] (B : Finset (ZMod N)) (hB : ∀ x ∈ B, -x ∈ B)
    (L : ℕ) (k : Fin L → ZMod N) {ρ : ℝ}
    (hdiss : ∀ ε : Fin L → ℤ, (∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) → ε ≠ 0 →
      ‖(B.card : ℂ)⁻¹ * ∑ x ∈ B, (starRingEnd ℂ) (zchar N (∑ j, ε j • k j) x)‖ < ρ)
    (kk : ZMod N)
    (hnot : ¬ ∀ ε : Fin (L + 1) → ℤ, (∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) → ε ≠ 0 →
      ‖(B.card : ℂ)⁻¹ * ∑ x ∈ B,
        (starRingEnd ℂ) (zchar N (∑ j, ε j • (Fin.snoc k kk : Fin (L + 1) → ZMod N) j) x)‖ < ρ) :
    ∃ ε : Fin L → ℤ, (∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) ∧
      ρ ≤ ‖(B.card : ℂ)⁻¹ * ∑ x ∈ B, (starRingEnd ℂ) (zchar N (kk + ∑ j, ε j • k j) x)‖ := by
  push Not at hnot
  obtain ⟨ε', hε', hne, hge⟩ := hnot
  rw [Fin.sum_univ_castSucc] at hge
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hge
  have hcs : ∀ j : Fin L, ε' (Fin.castSucc j) = -1 ∨ ε' (Fin.castSucc j) = 0 ∨
      ε' (Fin.castSucc j) = 1 := fun j => hε' _
  rcases hε' (Fin.last L) with h | h | h
  · -- last = -1
    refine ⟨fun j => - ε' (Fin.castSucc j), fun j => ?_, ?_⟩
    · rcases hcs j with h | h | h <;> simp [h]
    · rw [h] at hge
      rw [← LargeCharDecomp.norm_neg_eq N B hB]
      convert hge using 4
      simp only [neg_smul, Finset.sum_neg_distrib]
      simp
  · exfalso
    rw [h] at hge
    have hε0 : (fun j : Fin L => ε' (Fin.castSucc j)) ≠ 0 := by
      intro h0
      apply hne
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using h
      · simpa using congrFun h0 i
    have := hdiss _ hcs hε0
    simp only [zero_smul, add_zero] at hge
    linarith
  · refine ⟨fun j => ε' (Fin.castSucc j), hcs, ?_⟩
    rw [h] at hge
    rw [add_comm]
    simpa using hge

end MultilinearJumps

end
