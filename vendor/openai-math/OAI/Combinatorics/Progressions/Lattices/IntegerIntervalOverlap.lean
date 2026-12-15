-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Data.String.Defs
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
@[expose] public section

namespace OAI

section

namespace Erdos3

theorem integerIco_card (c len : ℕ) :
    (Finset.Ico (c : ℤ) (c + len)).card = len := by
  simp

theorem integerIco_subset_range (c len N : ℕ) (hN : c + len ≤ N) :
    Finset.Ico (c : ℤ) (c + len) ⊆ Finset.Ico (0 : ℤ) N := by
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := Finset.mem_Ico.mp hx
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

theorem integerIco_intersection (c₁ l₁ c₂ l₂ N : ℕ)
    (hN₁ : c₁ + l₁ ≤ N) (hN₂ : c₂ + l₂ ≤ N)
    (hne : (Finset.Ico (c₁ : ℤ) (c₁ + l₁) ∩ Finset.Ico (c₂ : ℤ) (c₂ + l₂)).Nonempty) :
    ∃ c len : ℕ, 0 < len ∧ c + len ≤ N ∧ len ≤ l₁ ∧ len ≤ l₂ ∧
      Finset.Ico (c₁ : ℤ) (c₁ + l₁) ∩ Finset.Ico (c₂ : ℤ) (c₂ + l₂) =
        Finset.Ico (c : ℤ) (c + len) := by
  let c := max c₁ c₂
  let e := min (c₁ + l₁) (c₂ + l₂)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  obtain ⟨hx₁₀, hx₁₁⟩ := Finset.mem_Ico.mp hx₁
  obtain ⟨hx₂₀, hx₂₁⟩ := Finset.mem_Ico.mp hx₂
  have hce : c < e := by dsimp [c, e]; omega
  have heq : c + (e - c) = e := by omega
  refine ⟨c, e - c, by omega, ?_, ?_, ?_, ?_⟩
  · dsimp [e] at heq
    omega
  · dsimp [c, e]
    omega
  · dsimp [c, e]
    omega
  · ext y
    simp only [Finset.mem_inter, Finset.mem_Ico]
    dsimp [c, e] at *
    omega

end Erdos3

end

end OAI
