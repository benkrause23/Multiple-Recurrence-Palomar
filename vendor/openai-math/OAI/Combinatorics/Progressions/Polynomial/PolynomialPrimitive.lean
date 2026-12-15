-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Coeff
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

open Polynomial

variable {A : Type*} [CommRing A] [Algebra ℚ A]

noncomputable def polynomialPrimitive (p : Polynomial A) : Polynomial A :=
  p.sum fun n a => monomial (n + 1) (((n + 1 : ℕ) : ℚ)⁻¹ • a)

@[simp] theorem polynomialPrimitive_derivative (p : Polynomial A) :
    (polynomialPrimitive p).derivative = p := by
  classical
  have hcoef (n : ℕ) (a : A) :
      (((n + 1 : ℕ) : ℚ)⁻¹ • a) * ((n : A) + 1) = a := by
    rw [← Nat.cast_add_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
  simp only [polynomialPrimitive, sum_def, derivative_sum, derivative_monomial_succ, hcoef]
  exact sum_monomial_eq p

@[simp] theorem polynomialPrimitive_eval_zero (p : Polynomial A) :
    (polynomialPrimitive p).eval 0 = 0 := by
  classical
  simp only [polynomialPrimitive, sum_def, eval_finsetSum, eval_monomial]
  simp

omit [Algebra ℚ A] in
theorem polynomial_eq_of_derivative_of_eval_zero [IsAddTorsionFree A]
    {p q : Polynomial A} (hderiv : p.derivative = q.derivative)
    (hzero : p.eval 0 = q.eval 0) : p = q := by
  have : HasUniqueDiv A := ⟨fun n hn a b h =>
    IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all a b) h⟩
  have hd : (p - q).derivative = 0 := by rw [derivative_sub, hderiv, sub_self]
  have hconst := eq_C_of_derivative_eq_zero hd
  have hz : (p - q).coeff 0 = 0 := by
    simpa only [← coeff_zero_eq_eval_zero, coeff_sub, sub_eq_zero] using hzero
  rw [hz, map_zero] at hconst
  exact sub_eq_zero.mp hconst

theorem polynomialPrimitive_unique [IsAddTorsionFree A]
    {p q : Polynomial A} (hderiv : q.derivative = p) (hzero : q.eval 0 = 0) :
    polynomialPrimitive p = q := by
  apply polynomial_eq_of_derivative_of_eval_zero
  · simpa using hderiv.symm
  · simpa using hzero.symm

end Erdos3

end

end OAI
