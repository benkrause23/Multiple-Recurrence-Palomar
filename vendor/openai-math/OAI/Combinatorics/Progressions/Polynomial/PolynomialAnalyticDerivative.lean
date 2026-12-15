-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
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
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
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
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
@[expose] public section

namespace OAI

section

namespace Erdos3

open scoped ContDiff

theorem mvPolynomial_contDiff_eval {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) : ContDiff ℝ ∞ (fun a : ι → ℝ => MvPolynomial.eval a p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using (contDiff_const (c := r))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff
    simp only [ContinuousLinearMap.proj_apply] at h
    simp only [map_mul, MvPolynomial.eval_X]
    exact h

theorem mvPolynomial_hasDerivAt_update {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (j : ι) (a : ι → ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval (Function.update a j t) p)
      (MvPolynomial.eval a (MvPolynomial.pderiv j p)) (a j) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero] using hasDerivAt_const (a j) r
  | add p q hp hq =>
    have h := HasDerivAt.add hp hq
    simp only [map_add]
    exact h
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i
      have h := hp.mul (hasDerivAt_id (a j))
      simp only [id_eq, Function.update_eq_self, mul_one] at h
      simp only [map_mul, MvPolynomial.eval_X, Function.update_self, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, map_add, mul_one]
      exact h
    · have h := hp.mul (hasDerivAt_const (a j) (a i))
      simp only [Function.update_eq_self, mul_zero, add_zero] at h
      simp only [map_mul, MvPolynomial.eval_X, Function.update_of_ne hi, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne hi, mul_zero,
        add_zero]
      exact h

theorem mvPolynomial_fderiv_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (a : ι → ℝ) (j : ι) :
    fderiv ℝ (fun x : ι → ℝ => MvPolynomial.eval x p) a (Pi.single j 1) =
      MvPolynomial.eval a (MvPolynomial.pderiv j p) := by
  have hupdate : HasDerivAt (fun t => Function.update a j t) (Pi.single j 1) (a j) := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id (a j)
    · simpa [Function.update_of_ne hi, Pi.single_eq_of_ne hi] using hasDerivAt_const (a j) (a i)
  have hp := (mvPolynomial_contDiff_eval p).differentiable (by norm_num)
  have hf : HasFDerivAt (fun x : ι → ℝ => MvPolynomial.eval x p)
      (fderiv ℝ (fun x : ι → ℝ => MvPolynomial.eval x p) a) (Function.update a j (a j)) := by
    rw [Function.update_eq_self]
    exact (hp a).hasFDerivAt
  have h := hf.comp_hasDerivAt (a j) hupdate
  simp only [Function.comp_def] at h
  exact h.unique (mvPolynomial_hasDerivAt_update p j a)

end Erdos3

end

end OAI
