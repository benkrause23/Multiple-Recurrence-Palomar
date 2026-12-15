module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs

/-! # Counting sparse coefficient vectors
Vectors in `Fin A → ℚ` with at most `s` nonzero entries, all in a finite set `V`, lie in a
finite set of size at most `(1 + A * |V|) ^ s`. -/

@[expose] public section

namespace MultilinearJumps

namespace Descent

namespace Sparse

/-- One step: optionally overwrite one coordinate by a value of `V`. -/
def step (A : ℕ) (V : Finset ℚ) (p : (Fin A → ℚ) × Option (Fin A × V)) : Fin A → ℚ :=
  match p.2 with
  | none => p.1
  | some (l, v) => Function.update p.1 l v.1

theorem exists_aux (A : ℕ) (V : Finset ℚ) (s : ℕ) :
    ∃ F : Finset (Fin A → ℚ), F.card ≤ (1 + A * V.card) ^ s ∧
      ∀ f : Fin A → ℚ, (Finset.univ.filter fun l ↦ f l ≠ 0).card ≤ s →
        (∀ l, f l ∈ V ∨ f l = 0) → f ∈ F := by
  induction s with
  | zero =>
    refine ⟨{0}, by simp, fun f hf _ => ?_⟩
    have : (Finset.univ.filter fun l ↦ f l ≠ 0) = ∅ := Finset.card_eq_zero.mp (by omega)
    simp only [Finset.mem_singleton]
    funext l
    have := Finset.eq_empty_iff_forall_notMem.mp this l
    simpa using this
  | succ s ih =>
    obtain ⟨F, hF, hmem⟩ := ih
    refine ⟨(F ×ˢ (Finset.univ : Finset (Option (Fin A × V)))).image (step A V), ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_coe, pow_succ]
      rw [Nat.add_comm (A * V.card) 1]
      exact Nat.mul_le_mul_right _ hF
    · intro f hf hV
      rw [Finset.mem_image]
      by_cases hle : (Finset.univ.filter fun l ↦ f l ≠ 0).card ≤ s
      · exact ⟨(f, none), Finset.mem_product.2 ⟨hmem f hle hV, Finset.mem_univ _⟩, rfl⟩
      · have hne : (Finset.univ.filter fun l ↦ f l ≠ 0).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          rw [h] at hle
          simp at hle
        obtain ⟨l, hl⟩ := hne
        have hl' : f l ≠ 0 := by simpa using hl
        have hfl : f l ∈ V := (hV l).resolve_right hl'
        have hsupp : (Finset.univ.filter fun x ↦ Function.update f l 0 x ≠ 0) =
            (Finset.univ.filter fun x ↦ f x ≠ 0).erase l := by
          ext x
          by_cases hx : x = l <;> simp [Function.update_apply, hx]
        have hcard : (Finset.univ.filter fun x ↦ Function.update f l 0 x ≠ 0).card ≤ s := by
          rw [hsupp, Finset.card_erase_of_mem hl]
          omega
        have hV' : ∀ x, Function.update f l 0 x ∈ V ∨ Function.update f l 0 x = 0 := by
          intro x
          by_cases hx : x = l
          · right; simp [hx]
          · simpa [Function.update_apply, hx] using hV x
        refine ⟨(Function.update f l 0, some (l, ⟨f l, hfl⟩)),
          Finset.mem_product.2 ⟨hmem _ hcard hV', Finset.mem_univ _⟩, ?_⟩
        simp [step]

end Sparse

theorem card_sparse_vectors_le (A s : ℕ) (V : Finset ℚ) :
    ∃ F : Finset (Fin A → ℚ), F.card ≤ (1 + A * V.card) ^ s ∧
      ∀ f : Fin A → ℚ, (Finset.univ.filter fun l ↦ f l ≠ 0).card ≤ s → (∀ l, f l ∈ V) →
        f ∈ F := by
  obtain ⟨F, hF, h⟩ := Sparse.exists_aux A V s
  exact ⟨F, hF, fun f hf hV => h f hf fun l => Or.inl (hV l)⟩

end Descent

end MultilinearJumps

end
