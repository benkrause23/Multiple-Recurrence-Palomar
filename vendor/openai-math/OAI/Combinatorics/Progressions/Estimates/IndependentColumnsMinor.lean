-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
@[expose] public section

namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem independent_columns_of_nonzero_row_minor {K ι : Type*} [Field K] {k : ℕ}
    (Q : Matrix ι (Fin k) K) (p : Fin k → ι) (hp : (Q.submatrix p id).det ≠ 0) :
    LinearIndependent K Q.col := by
  apply Matrix.mulVec_injective_iff.mp
  intro x y hxy
  apply Matrix.mulVec_injective_of_isUnit
    ((Q.submatrix p id).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp))
  funext i
  exact congrFun hxy (p i)

theorem independent_columns_of_identity_minor {K ι : Type*} [Field K] {k : ℕ}
    (Q : Matrix ι (Fin k) K) (p : Fin k → ι) (hp : Q.submatrix p id = 1) :
    LinearIndependent K Q.col := by
  apply independent_columns_of_nonzero_row_minor Q p
  rw [hp, Matrix.det_one]
  exact one_ne_zero

end Erdos3

end

end OAI
