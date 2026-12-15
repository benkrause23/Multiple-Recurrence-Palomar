module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Real.Basic

/-! # Span inclusion along the descent
If every non-terminal site's span lies in the join of the accepted records and the spans of the
child sites, terminal spans lie in `S`, and all descent paths stop by level `Lmax`, then the span at
any site lies in `S` plus the spans of the records accepted at reachable non-terminal sites. -/

@[expose] public section

namespace MultilinearJumps

universe u v w

theorem span_le_of_descent {Site : Type u} {Rec : Type v} {H : Type w} [AddCommGroup H]
    [Module ℝ H] (V : Site → Submodule ℝ H) (L : Rec → Submodule ℝ H) (S : Submodule ℝ H)
    (terminal : Site → Prop) (trials : Site → Finset (Rec × Finset Site))
    (hterm : ∀ y, terminal y → V y ≤ S)
    (hstep : ∀ y, ¬ terminal y → V y ≤ ⨆ a ∈ trials y, (L a.1 ⊔ ⨆ c ∈ a.2, V c))
    (lvl : Site → ℕ) (Lmax : ℕ) (hstop : ∀ y, Lmax ≤ lvl y → terminal y)
    (hlvl : ∀ y, ¬ terminal y → ∀ a ∈ trials y, ∀ c ∈ a.2, lvl y < lvl c) (y₀ : Site) :
    V y₀ ≤ S ⊔ ⨆ (x : Rec) (_ : ∃ y, Relation.ReflTransGen
        (fun y c ↦ ¬ terminal y ∧ ∃ a ∈ trials y, c ∈ a.2) y₀ y ∧
          ¬ terminal y ∧ ∃ a ∈ trials y, a.1 = x), L x := by
  set A₀ : Submodule ℝ H := ⨆ (x : Rec) (_ : ∃ y, Relation.ReflTransGen
        (fun y c ↦ ¬ terminal y ∧ ∃ a ∈ trials y, c ∈ a.2) y₀ y ∧
          ¬ terminal y ∧ ∃ a ∈ trials y, a.1 = x), L x with hA₀
  have key : ∀ n, ∀ y, Lmax - lvl y = n → Relation.ReflTransGen
      (fun y c ↦ ¬ terminal y ∧ ∃ a ∈ trials y, c ∈ a.2) y₀ y → V y ≤ S ⊔ A₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hn hy
      by_cases ht : terminal y
      · exact (hterm y ht).trans le_sup_left
      · have hlt : lvl y < Lmax := by
          by_contra h
          exact ht (hstop y (not_lt.mp h))
        refine (hstep y ht).trans (iSup₂_le fun a ha => sup_le ?_ ?_)
        · refine le_sup_of_le_right ?_
          exact le_iSup₂_of_le a.1 ⟨y, hy, ht, a, ha, rfl⟩ le_rfl
        · refine iSup₂_le fun c hc => ?_
          have hlc := hlvl y ht a ha c hc
          exact ih (Lmax - lvl c) (by omega) c rfl (hy.tail ⟨ht, a, ha, hc⟩)
  exact key _ y₀ rfl Relation.ReflTransGen.refl

end MultilinearJumps

end
