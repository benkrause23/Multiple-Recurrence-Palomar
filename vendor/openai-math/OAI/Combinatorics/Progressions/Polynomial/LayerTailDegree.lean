-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Data.Fintype.Powerset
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

def layerTailDegree (m : ℕ) : ℕ := m * (2^(m+1)+1)

theorem le_layerTailDegree (m : ℕ) : m ≤ layerTailDegree m := by
  unfold layerTailDegree
  nlinarith [Nat.zero_le (2^(m+1))]

theorem layerDegree_le_tailDegree {m : ℕ} (j : Fin m) : j.val+1 ≤ layerTailDegree m :=
  (Nat.succ_le_of_lt j.isLt).trans (le_layerTailDegree m)

theorem layerTailDegree_dominates {m h q r : ℕ}
    (hh : h ≤ m) (hq : q ≤ m+1) (hr : r ≤ 2^q) :
    h*(r+1) < layerTailDegree m+1 := by
  apply Nat.lt_succ_of_le
  exact Nat.mul_le_mul hh (Nat.add_le_add_right
    (hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hq)) 1)

theorem layerTailDegree_row_bound {m h : ℕ} {α O : Type*}
    [Fintype α] [Fintype O] (rows : O → Finset α) (hinj : Function.Injective rows)
    (hh : h ≤ m) (hq : Fintype.card α ≤ m+1) :
    h*(Fintype.card O+1) < layerTailDegree m+1 := by
  apply layerTailDegree_dominates hh hq
  simpa only [Fintype.card_finset] using Fintype.card_le_of_injective rows hinj

end Erdos3

end

end OAI
