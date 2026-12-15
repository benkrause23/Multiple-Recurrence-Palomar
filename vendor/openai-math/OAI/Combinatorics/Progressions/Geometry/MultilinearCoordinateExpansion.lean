-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Pi

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
@[expose] public section

namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem multilinear_coordinate_expansion {H I R : Type*} [Fintype H] [Fintype I]
    [DecidableEq H] [DecidableEq I] [CommRing R]
    (F : MultilinearMap R (fun _ : H => I → R) R) (u : H → I → R) :
    F u = ∑ j : H → I, F (fun i => Pi.single (j i) (1 : R)) * ∏ i, u i (j i) := by
  have hu : u = fun h => ∑ i, u h i • Pi.single i (1 : R) := by
    funext h i
    simp [Pi.single_apply]
  calc
    F u = F (fun h => ∑ i, u h i • Pi.single i (1 : R)) := congrArg F hu
    _ = ∑ j : H → I, F (fun h => u h (j h) • Pi.single (j h) (1 : R)) :=
      F.map_sum (fun h i => u h i • Pi.single i (1 : R))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [F.map_smul_univ, smul_eq_mul, mul_comm]

theorem multilinear_diagonal_expansion {H I R : Type*} [Fintype H] [Fintype I]
    [DecidableEq H] [DecidableEq I] [CommRing R]
    (F : MultilinearMap R (fun _ : H => I → R) R) (w : I → R) :
    F (fun _ => w) = ∑ j : H → I, F (fun i => Pi.single (j i) (1 : R)) * ∏ i, w (j i) :=
  multilinear_coordinate_expansion F (fun _ => w)

end Erdos3

end

end OAI
