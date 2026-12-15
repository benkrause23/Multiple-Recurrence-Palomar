-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Analysis.SpecialFunctions.Exp

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
@[expose] public section

namespace OAI

section

namespace Erdos3

theorem recovery_precision_bounds {r K ε : ℝ} (hr : 0 ≤ r)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hinv : 1 / ε ≤ Real.exp K) :
    let δ := ε * Real.exp (-r)
    0 < δ ∧ δ ≤ ε ∧ δ ≤ Real.exp (-r) ∧
      Real.exp r * δ = ε ∧ 1 / δ ≤ Real.exp (K + r) := by
  dsimp only
  have hexp : Real.exp (-r) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hr)
  refine ⟨mul_pos hε (Real.exp_pos _), ?_, ?_, ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hε.le
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hε1 (Real.exp_pos _).le
  · calc
      _ = ε * (Real.exp r * Real.exp (-r)) := by ring
      _ = ε := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · calc
      1 / (ε * Real.exp (-r)) = (1 / ε) * Real.exp r := by
        simp only [one_div, Real.exp_neg, mul_inv_rev, inv_inv]
        exact mul_comm _ _
      _ ≤ Real.exp K * Real.exp r := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      _ = _ := (Real.exp_add K r).symm

end Erdos3

end

end OAI
