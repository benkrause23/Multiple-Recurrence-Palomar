-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
@[expose] public section

namespace OAI

section

namespace Erdos3

noncomputable def homogenizingMonomial {I R : Type*} [CommRing R]
    (h : ℕ) (d : I →₀ ℕ) : MvPolynomial (Option I) R :=
  MvPolynomial.X none ^ (h - d.degree) *
    MvPolynomial.rename some (MvPolynomial.monomial d 1)

noncomputable def dehomogenizingSubstitution {I R : Type*} [CommRing R] : Option I → MvPolynomial I R
  | none => 1
  | some i => MvPolynomial.X i

theorem homogenizingMonomial_homogeneous {I R : Type*} [CommRing R]
    (h : ℕ) (d : I →₀ ℕ) (hd : d.degree ≤ h) :
    (homogenizingMonomial (R := R) h d).IsHomogeneous h := by
  have hh := (MvPolynomial.isHomogeneous_X_pow (R := R) (none : Option I) (h - d.degree)).mul
    ((MvPolynomial.isHomogeneous_monomial (1 : R) (rfl : d.degree = d.degree)).rename_isHomogeneous
      (f := some))
  simpa only [homogenizingMonomial, Nat.sub_add_cancel hd] using hh

theorem homogenizingMonomial_dehomogenize {I R : Type*} [CommRing R]
    (h : ℕ) (d : I →₀ ℕ) :
    MvPolynomial.aeval (dehomogenizingSubstitution (R := R)) (homogenizingMonomial (R := R) h d) =
      MvPolynomial.monomial d (1 : R) := by
  simp only [homogenizingMonomial, map_mul, map_pow, MvPolynomial.aeval_X,
    dehomogenizingSubstitution, one_pow, one_mul, MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply _

end Erdos3

end

end OAI
