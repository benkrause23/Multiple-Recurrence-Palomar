module

public import MultipleRecurrence.Analysis.FormalDescent
public import Mathlib.Data.Finset.Sort

/-! # Coefficient factors and path determination in the formal descent

Every child coefficient other than the fresh pair's is the parent's coefficient times a member of
`factorSet b i a`, and the primary vector of a child depends only on the parent's primary vector,
`i` and `a` (source lines 811–826). -/

@[expose] public section

namespace MultilinearJumps.Descent

variable {t A m : ℕ}

namespace Factors

theorem factor_mem (b : Fin m → ℤ) (i a : Fin m) (o : Option (Fin m))
    (ho : ∀ a', o = some a' → a' ∈ others i) : factor b i a o ∈ factorSet b i a := by
  cases o with
  | none => simp [factor, factorSet]
  | some a' =>
    have h := ho a' rfl
    have h' : a' ∈ Finset.univ.erase i := by
      simpa [others] using h
    simp only [factor, factorSet, Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨a', h', rfl⟩

theorem primOwner_mem (c : FormalVec t A) (i : Fin m) (l : Fin t) :
    ∀ a', primOwner c i l = some a' → a' ∈ others i := by
  intro a' h
  exact List.mem_of_find?_eq_some h

theorem auxOwner_mem (c : FormalVec t A) (i : Fin m) (l : Fin A) :
    ∀ a', auxOwner c i l = some a' → a' ∈ others i := by
  intro a' h
  exact List.mem_of_find?_eq_some h

end Factors

theorem child_prim_mem (b : Fin m → ℤ) (c : FormalVec t A) (i a : Fin m) (z₁ z₂ : Fin A) (v : ℕ)
    (l : Fin t) : ∃ f ∈ factorSet b i a, (child b c i a z₁ z₂ v).prim l = c.prim l * f :=
  ⟨_, Factors.factor_mem b i a _ (Factors.primOwner_mem c i l), rfl⟩

theorem child_aux_mem (b : Fin m → ℤ) (c : FormalVec t A) (i a : Fin m) (z₁ z₂ : Fin A) (v : ℕ)
    (l : Fin A) (hz₁ : l ≠ z₁) (hz₂ : l ≠ z₂) :
    ∃ f ∈ factorSet b i a, (child b c i a z₁ z₂ v).aux l = c.aux l * f :=
  ⟨_, Factors.factor_mem b i a _ (Factors.auxOwner_mem c i l), by
    simp [child, hz₁, hz₂]⟩

theorem child_prim_eq_of_prim_eq (b : Fin m → ℤ) (c c' : FormalVec t A) (h : c.prim = c'.prim)
    (i a : Fin m) (z₁ z₂ z₁' z₂' : Fin A) (v v' : ℕ) :
    (child b c i a z₁ z₂ v).prim = (child b c' i a z₁' z₂' v').prim := by
  have hk : kCount c = kCount c' := by
    simp only [kCount, primSupp, h]
  have hg : ∀ a', groupPrim c i a' = groupPrim c' i a' := by
    intro a'
    simp only [groupPrim, hk, primSupp, h]
  have ho : ∀ l, primOwner c i l = primOwner c' i l := by
    intro l
    simp only [primOwner, hg]
  funext l
  simp only [child, ho, h]

end MultilinearJumps.Descent

end
