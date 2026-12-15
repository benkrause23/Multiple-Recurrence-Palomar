module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import MultipleRecurrence.Basecase.Local

/-! # Potential accounting -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup

/-- Potential bookkeeping of paper L1300 for a finite family of centers (classes A: terminal,
B: small local mean, C: second alternative).  `x t = (u₀ v₀)^θ` at the center `t`. -/
theorem potential_accounting {T : Type} [Fintype T] (w x pot : T → ℝ) {Φ' S₁ ΦB c : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) (hx : ∀ t, 0 ≤ x t) (hxs : ∑ t, w t * x t ≤ Φ')
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hcls : ∀ t, pot t = 0 ∨ (pot t ≤ x t ∧ x t ≤ Φ' / 2) ∨ pot t ≤ (1 - c) * x t)
    (hΦ' : 0 ≤ Φ') (hS₁ : 0 ≤ S₁) (hS : 2 * S₁ + Φ' ≤ ΦB) :
    S₁ + ∑ t, w t * pot t ≤ (1 - c / 2) * ΦB := by
  have hpt : ∀ t, pot t ≤ (1 - c) * x t + c * (Φ' / 2) := by
    intro t
    have h0 := hx t
    have hcx : 0 ≤ (1 - c) * x t := mul_nonneg (by linarith) h0
    rcases hcls t with h | ⟨h1, h2⟩ | h
    · rw [h]; have : 0 ≤ c * (Φ' / 2) := by positivity
      linarith
    · nlinarith
    · have : 0 ≤ c * (Φ' / 2) := by positivity
      linarith
  have hsum : ∑ t, w t * pot t ≤ (1 - c) * Φ' + c * (Φ' / 2) := by
    calc ∑ t, w t * pot t ≤ ∑ t, w t * ((1 - c) * x t + c * (Φ' / 2)) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) (hw t)
      _ = (1 - c) * ∑ t, w t * x t + c * (Φ' / 2) * ∑ t, w t := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ (1 - c) * Φ' + c * (Φ' / 2) := by
          rw [hw1]
          nlinarith
  nlinarith

end BasecaseSetup
end MultilinearJumps

end
