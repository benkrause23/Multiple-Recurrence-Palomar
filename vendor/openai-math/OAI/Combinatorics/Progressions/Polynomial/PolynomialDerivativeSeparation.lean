-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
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

open MvPolynomial

variable {σ : Type*}

theorem polynomial_eq_zero_of_pderiv_closed
    (S : Set (MvPolynomial σ ℚ))
    (hderiv : ∀ p ∈ S, ∀ i, pderiv i p ∈ S)
    (hconstant : ∀ p ∈ S, p.coeff 0 = 0) : ∀ p ∈ S, p = 0 := by
  classical
  have hcoeff : ∀ α : σ →₀ ℕ, ∀ p ∈ S, p.coeff α = 0 := by
    intro α
    induction α using Finsupp.induction with
    | zero => exact hconstant
    | @single_add i n α hi hn ih =>
      have hsteps : ∀ m : ℕ, ∀ p ∈ S, p.coeff (Finsupp.single i m + α) = 0 := by
        intro m
        induction m with
        | zero => simpa using ih
        | succ m ihm =>
          intro p hp
          have h := ihm (pderiv i p) (hderiv p hp i)
          rw [coeff_pderiv] at h
          have hindex : Finsupp.single i (m + 1) + α =
              (Finsupp.single i m + α) + Finsupp.single i 1 := by
            rw [Finsupp.single_add]
            abel
          rw [hindex]
          apply (mul_eq_zero.mp h).resolve_right
          exact_mod_cast Nat.succ_ne_zero ((Finsupp.single i m + α) i)
      exact hsteps n
  intro p hp
  ext α
  simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hcoeff α p hp

theorem polynomial_submodule_eq_bot_of_pderiv_closed
    (W : Submodule ℚ (MvPolynomial σ ℚ))
    (hderiv : ∀ p ∈ W, ∀ i, pderiv i p ∈ W)
    (hconstant : ∀ p ∈ W, p.coeff 0 = 0) : W = ⊥ := by
  apply le_antisymm
  · intro p hp
    exact (Submodule.mem_bot ℚ).mpr
      (polynomial_eq_zero_of_pderiv_closed W hderiv hconstant p hp)
  · exact bot_le

end Erdos3

end

end OAI
