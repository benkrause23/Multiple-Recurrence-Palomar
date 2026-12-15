-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

theorem refiltered_expansion_error_budget {cost metric ε R : ℝ}
    (hc : 0 ≤ cost) (hm : 0 ≤ metric) (hε : 0 ≤ ε)
    (hbudget : cost + metric + 10 ≤ R) :
    Real.exp cost * (Real.exp metric + 2) * ε + 6 * ε ≤ Real.exp R * ε := by
  have hE : 1 ≤ Real.exp cost := Real.one_le_exp hc
  have hK : 1 ≤ Real.exp metric := Real.one_le_exp hm
  have hEK : 1 ≤ Real.exp cost * Real.exp metric := by nlinarith
  have hEE : Real.exp cost ≤ Real.exp cost * Real.exp metric := by nlinarith [Real.exp_pos cost]
  have hsmall : Real.exp cost * (Real.exp metric + 2) + 6 ≤
      9 * (Real.exp cost * Real.exp metric) := by nlinarith
  have h9 : (9 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
  have hlarge : Real.exp cost * (Real.exp metric + 2) + 6 ≤ Real.exp R := by
    calc
      _ ≤ 9 * (Real.exp cost * Real.exp metric) := hsmall
      _ ≤ Real.exp 10 * (Real.exp cost * Real.exp metric) :=
        mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = Real.exp (cost + metric + 10) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp R := Real.exp_le_exp.mpr hbudget
  nlinarith [mul_le_mul_of_nonneg_right hlarge hε]

end Erdos3

end

end OAI
