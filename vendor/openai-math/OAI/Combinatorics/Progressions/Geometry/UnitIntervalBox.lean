-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import OAI.Combinatorics.Progressions.Lattices.PhysicalSubboxResidueSlice

@[expose] public section

namespace OAI

section

namespace Erdos3

open scoped BigOperators

def scalarUnitEquiv (A : Type*) : A ≃ (Unit → A) where
  toFun a _ := a
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := by
    funext u
    cases u
    rfl

theorem unitIntervalBox_eq_image (a : ℤ) (len : ℕ) :
    translatedIntegerBox (fun _ : Unit => a) (fun _ => len) =
      (Finset.Ico a (a + len)).image (scalarUnitEquiv ℤ) := by
  ext x
  rw [mem_translatedIntegerBox, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨x (), Finset.mem_Ico.mpr (hx ()), (scalarUnitEquiv ℤ).apply_symm_apply x⟩
  · rintro ⟨n, hn, rfl⟩ u
    exact Finset.mem_Ico.mp hn

theorem unitIntervalBox_expect (a : ℤ) (len : ℕ) (f : (Unit → ℤ) → ℂ) :
    (𝔼 x ∈ translatedIntegerBox (fun _ : Unit => a) (fun _ => len), f x) =
      𝔼 n ∈ Finset.Ico a (a + len), f (fun _ => n) := by
  rw [unitIntervalBox_eq_image]
  exact Finset.expect_image (scalarUnitEquiv ℤ).injective.injOn

end Erdos3

end

end OAI
