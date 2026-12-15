module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

/-! # Push-forward of a product law
The weighted sum of a function of the read values equals the weighted sum over the read values
with the push-forward weights. -/

@[expose] public section

namespace MultilinearJumps

universe u₁ u₂ u₃

open Classical in
theorem sum_prod_pushforward {Comp : Type u₁} [Fintype Comp] {Ξ : Type u₂} [Fintype Ξ]
    {Y : Comp → Type u₃} [∀ c, Fintype (Y c)] (κ : Comp → Ξ → ℝ) (g : (c : Comp) → Ξ → Y c)
    (φ : ((c : Comp) → Y c) → ℝ) :
    ∑ ζ : Comp → Ξ, (∏ c, κ c (ζ c)) * φ (fun c ↦ g c (ζ c)) =
      ∑ y : (c : Comp) → Y c,
        (∏ c, ∑ s ∈ Finset.univ.filter (fun s ↦ g c s = y c), κ c s) * φ y := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Comp → Ξ))
    (fun ζ : Comp → Ξ ↦ fun c ↦ g c (ζ c))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h : (Finset.univ.filter fun ζ : Comp → Ξ ↦ (fun c ↦ g c (ζ c)) = y) =
      Fintype.piFinset (fun c ↦ Finset.univ.filter (fun s ↦ g c s = y c)) := by
    ext ζ
    simp [Fintype.mem_piFinset, funext_iff]
  rw [h, Finset.prod_univ_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
  have : (fun c ↦ g c (ζ c)) = y := by
    funext c
    have := (Fintype.mem_piFinset.1 hζ) c
    simpa using this
  rw [this]

end MultilinearJumps

end
