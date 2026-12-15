-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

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
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
@[expose] public section

namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

def rootDifferenceMatrix {I J R : Type*} [CommRing R]
    (root : J → R) (D : Matrix I J R) : Matrix (Unit ⊕ I) (Unit ⊕ J) R :=
  Matrix.fromBlocks (1 : Matrix Unit Unit R) (Matrix.of (fun (_ : Unit) j => root j)) (0 : Matrix I Unit R) D

theorem rootDifferenceMatrix_mulVec {I J R : Type*} [Fintype J] [CommRing R]
    (root : J → R) (D : Matrix I J R) (x : R) (v : J → R) :
    rootDifferenceMatrix root D *ᵥ Sum.elim (fun _ : Unit => x) v =
      Sum.elim (fun _ : Unit => x + ∑ j, root j * v j) (D *ᵥ v) := by
  funext i
  cases i with
  | inl i =>
    cases i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rootDifferenceMatrix, Matrix.fromBlocks]
  | inr i => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rootDifferenceMatrix, Matrix.fromBlocks]

theorem rootDifferenceMatrix_det {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (root : I → R) (A : Matrix I I R) : (rootDifferenceMatrix root A).det = A.det := by
  change (Matrix.fromBlocks (1 : Matrix Unit Unit R) (Matrix.of (fun (_ : Unit) j => root j))
    (0 : Matrix I Unit R) A).det = A.det
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

theorem rootDifferenceMatrix_submatrix {I J R : Type*} [CommRing R]
    (root : J → R) (D : Matrix I J R) (s : I → J) :
    (rootDifferenceMatrix root D).submatrix id (Sum.map id s) =
      rootDifferenceMatrix (fun i => root (s i)) (D.submatrix id s) := by
  ext i j
  cases i <;> cases j <;> rfl

end Erdos3

end

end OAI
