-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Data.Nat.Factorial.Basic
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

theorem rat_nat_div_integer_of_dvd {m n : ℕ} (h : n ∣ m) :
    ∃ z : ℤ, (m : ℚ) / n = (z : ℚ) := by
  obtain ⟨d, rfl⟩ := h
  by_cases hn : n = 0
  · exact ⟨0, by simp [hn]⟩
  · exact ⟨d, by push_cast; field_simp⟩

theorem factorial_log_scalar_integer (s k : ℕ) (hk : k ≤ s) :
    ∃ z : ℤ, (s.factorial : ℚ) * ((-1 : ℚ) ^ (k + 1) / k) = (z : ℚ) := by
  by_cases hzero : k = 0
  · exact ⟨0, by simp [hzero]⟩
  obtain ⟨z, hz⟩ := rat_nat_div_integer_of_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero hzero) hk)
  refine ⟨(-1 : ℤ) ^ (k + 1) * z, ?_⟩
  push_cast
  rw [show (s.factorial : ℚ) * ((-1 : ℚ) ^ (k + 1) / k) =
    (-1 : ℚ) ^ (k + 1) * ((s.factorial : ℚ) / k) by ring, hz]

theorem factorial_exp_scalar_integer (s k : ℕ) (hk : k ≤ s) :
    ∃ z : ℤ, (k.factorial : ℚ)⁻¹ * (s.factorial : ℚ) ^ k = (z : ℚ) := by
  cases k with
  | zero => exact ⟨1, by simp⟩
  | succ k =>
    have hd : (k + 1).factorial ∣ s.factorial ^ (k + 1) := by
      rw [pow_succ']
      exact (Nat.factorial_dvd_factorial hk).trans (Nat.dvd_mul_right _ _)
    obtain ⟨z, hz⟩ := rat_nat_div_integer_of_dvd hd
    exact ⟨z, by simpa only [Nat.cast_pow, div_eq_mul_inv, mul_comm] using hz⟩

end Erdos3

end

end OAI
