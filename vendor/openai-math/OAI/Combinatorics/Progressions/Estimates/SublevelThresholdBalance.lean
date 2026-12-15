-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

theorem sublevel_threshold_balance (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    ∃ τ : ℝ, 0 < τ ∧
      (τ / c) ^ (((n * d : ℕ) : ℝ)⁻¹) =
        (u / c) ^ ((((n + 1) * d : ℕ) : ℝ)⁻¹) ∧
      (u / τ) ^ ((d : ℝ)⁻¹) =
        (u / c) ^ ((((n + 1) * d : ℕ) : ℝ)⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let x : ℝ := u / c
  let a : ℝ := (n : ℝ) / (n + 1)
  have hx : 0 < x := div_pos hu hc
  let τ : ℝ := c * x ^ a
  have hτ : 0 < τ := mul_pos hc (Real.rpow_pos_of_pos hx _)
  have hratio : τ / c = x ^ a := by dsimp [τ]; field_simp
  have hexp : a * (((n * d : ℕ) : ℝ)⁻¹) = ((((n + 1) * d : ℕ) : ℝ)⁻¹) := by
    dsimp [a]
    push_cast
    field_simp
  have hexp' : (1 - a) * (d : ℝ)⁻¹ = ((((n + 1) * d : ℕ) : ℝ)⁻¹) := by
    dsimp [a]
    push_cast
    field_simp
    ring
  have hquot : u / τ = x ^ (1 - a) := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    dsimp [τ, x]
    field_simp
  refine ⟨τ, hτ, ?_, ?_⟩
  · rw [hratio, ← Real.rpow_mul hx.le, hexp]
  · rw [hquot, ← Real.rpow_mul hx.le, hexp']

end Erdos3

end

end OAI
