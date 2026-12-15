-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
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

open scoped BigOperators

noncomputable def dilateMvPolynomial {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m
    (p.coeff m * ∏ i ∈ m.support, R ^ m i)

theorem dilateMvPolynomial_coeff {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ) (m : ι →₀ ℕ) :
    (dilateMvPolynomial R p).coeff m =
      p.coeff m * ∏ i ∈ m.support, R ^ m i := by
  classical
  rw [dilateMvPolynomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [MvPolynomial.notMem_support_iff.mp h, zero_mul]

theorem dilateMvPolynomial_support_subset {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ) :
    (dilateMvPolynomial R p).support ⊆ p.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, dilateMvPolynomial_coeff] at hm
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)

theorem dilateMvPolynomial_degree_le {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ)
    (i : ι) {d : ℕ} (hp : p.degreeOf i ≤ d) : (dilateMvPolynomial R p).degreeOf i ≤ d := by
  rw [MvPolynomial.degreeOf_le_iff] at hp ⊢
  exact fun m hm => hp m (dilateMvPolynomial_support_subset R p hm)

theorem dilateMvPolynomial_eval {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (dilateMvPolynomial R p) = MvPolynomial.eval (R • x) p := by
  classical
  rw [dilateMvPolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem dilateMvPolynomial_coeff_abs_le {ι : Type*} {R : ℝ} (hR : 1 ≤ R)
    (p : MvPolynomial ι ℝ) (m : ι →₀ ℕ) :
    |p.coeff m| ≤ |(dilateMvPolynomial R p).coeff m| := by
  have hw : 1 ≤ ∏ i ∈ m.support, R ^ m i := by
    calc
      1 = ∏ _i ∈ m.support, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ m.support, R ^ m i := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun index _ => one_le_pow₀ hR)
  rw [dilateMvPolynomial_coeff, abs_mul, abs_of_nonneg (zero_le_one.trans hw)]
  exact le_mul_of_one_le_right (abs_nonneg _) hw

end Erdos3

end

end OAI
