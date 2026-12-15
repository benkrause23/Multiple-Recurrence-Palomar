-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.MvPolynomial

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

noncomputable def polynomialCoordinateSlice {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) : Polynomial ℝ :=
  (MvPolynomial.finSuccEquiv ℝ n p).map (MvPolynomial.eval x)

theorem polynomialCoordinateSlice_eval {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) (y : ℝ) :
    (polynomialCoordinateSlice p x).eval y = MvPolynomial.eval (Fin.cons y x) p :=
  (MvPolynomial.eval_eq_eval_mv_eval' x y p).symm

theorem polynomialCoordinateSlice_coeff {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) (k : ℕ) :
    (polynomialCoordinateSlice p x).coeff k =
      MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ n p).coeff k) := by
  simp only [polynomialCoordinateSlice, Polynomial.coeff_map]

theorem polynomialCoordinateSlice_degree_le {n d : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hp : p.degreeOf 0 ≤ d) (x : Fin n → ℝ) :
    (polynomialCoordinateSlice p x).natDegree ≤ d := by
  apply (Polynomial.natDegree_map_le).trans
  exact (MvPolynomial.natDegree_finSuccEquiv p).le.trans hp

theorem polynomialCoordinateSlice_coefficient_degrees {n d : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hp : ∀ j, p.degreeOf j ≤ d) (k : ℕ) (j : Fin n) :
    ((MvPolynomial.finSuccEquiv ℝ n p).coeff k).degreeOf j ≤ d :=
  (MvPolynomial.degreeOf_coeff_finSuccEquiv p j k).trans (hp j.succ)

theorem polynomialCoordinateSlice_selected_coefficient {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (m : Fin (n + 1) →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv ℝ n p).coeff (m 0)).coeff m.tail =
      p.coeff m := by
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]

theorem polynomialCoordinateSlice_measurable_eval {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => (polynomialCoordinateSlice p z.1).eval z.2) := by
  have hcons : Continuous (fun z : (Fin n → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ)) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_snd
    · exact (continuous_apply j).comp continuous_fst
  have h := (p.continuous_eval.comp hcons).measurable
  simp only [Function.comp_def] at h
  simpa only [polynomialCoordinateSlice_eval] using h

theorem polynomialCoordinateSlice_measurable_coeff {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (k : ℕ) :
    Measurable (fun x => (polynomialCoordinateSlice p x).coeff k) := by
  simpa only [polynomialCoordinateSlice_coeff] using
    ((MvPolynomial.finSuccEquiv ℝ n p).coeff k).continuous_eval.measurable

end Erdos3

end

end OAI
