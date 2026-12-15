module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Analysis.Maximal

/-! # Lemma `avoid`: weak type `(1,1)` for finite sets, and the enlarged dyadic blocks

A real-valued, counting form of the weak `(1,1)` bound for the discrete maximal function, and the
description of the enlargement `B*` of a dyadic block `B` of the root as an interval. -/

@[expose] public section

open scoped BigOperators ENNReal

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidLoss

/-- Counting form of weak `(1,1)`: if every `x ∈ T` lies in an interval `J` with
`lam |J| < ∑_J g`, then `|T| ≤ (3/lam) ∑ g`. -/
theorem weak_card (g : ℤ → ℝ) (S : Finset ℤ) (hg0 : ∀ y, 0 ≤ g y)
    (hsupp : ∀ y, y ∉ S → g y = 0) (lam : ℝ) (hlam : 0 < lam) (T : Finset ℤ)
    (hT : ∀ x ∈ T, ∃ a b : ℤ, a ≤ x ∧ x ≤ b ∧
      lam * ((Finset.Icc a b).card : ℝ) < ∑ y ∈ Finset.Icc a b, g y) :
    (T.card : ℝ) ≤ 3 / lam * ∑ y ∈ S, g y := by
  have hfin : (Function.support g).Finite := S.finite_toSet.subset fun y hy => by
    by_contra hn
    exact hy (hsupp y (by simpa using hn))
  have hsub : (T : Set ℤ) ⊆ {x : ℤ | ENNReal.ofReal lam < maximalFn g x} := by
    intro x hx
    obtain ⟨a, b', hax, hxb, hlt⟩ := hT x hx
    have hcpos : 0 < (Finset.Icc a b').card := by
      rw [Finset.card_pos]; exact ⟨x, Finset.mem_Icc.2 ⟨hax, hxb⟩⟩
    have hcne : ((Finset.Icc a b').card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcpos.ne'
    have hle : (∑ y ∈ Finset.Icc a b', ‖g y‖ₑ) / ((Finset.Icc a b').card : ℝ≥0∞) ≤
        maximalFn g x := by
      unfold maximalFn
      exact le_iSup₂_of_le a b' (le_iSup_of_le ⟨hax, hxb⟩ le_rfl)
    refine lt_of_lt_of_le ?_ hle
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hcne) (Or.inl (ENNReal.natCast_ne_top _))]
    have e1 : ∑ y ∈ Finset.Icc a b', ‖g y‖ₑ = ENNReal.ofReal (∑ y ∈ Finset.Icc a b', g y) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => hg0 y)]
      exact Finset.sum_congr rfl fun y _ => Real.enorm_of_nonneg (hg0 y)
    have e2 : ((Finset.Icc a b').card : ℝ≥0∞) = ENNReal.ofReal ((Finset.Icc a b').card : ℝ) :=
      (ENNReal.ofReal_natCast _).symm
    rw [e1, e2, ← ENNReal.ofReal_mul hlam.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hlt)).2 hlt
  have hweak := encard_maximalFn_gt_le g hfin hlam
  have h1 : ((T.card : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (3 / lam) * ∑' x, ‖g x‖ₑ := by
    refine le_trans ?_ hweak
    have := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h2 : ∑' x, ‖g x‖ₑ = ENNReal.ofReal (∑ y ∈ S, g y) := by
    rw [tsum_eq_sum (s := S) (fun y hy => by simp [hsupp y hy]),
      ENNReal.ofReal_sum_of_nonneg (fun y _ => hg0 y)]
    exact Finset.sum_congr rfl fun y _ => Real.enorm_of_nonneg (hg0 y)
  rw [h2, ← ENNReal.ofReal_mul (by positivity)] at h1
  have h3 : ((T.card : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (T.card : ℝ) := by
    simp
  rw [h3] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => hg0 y))).1 h1

end AvoidLoss

end MultilinearJumps

end
