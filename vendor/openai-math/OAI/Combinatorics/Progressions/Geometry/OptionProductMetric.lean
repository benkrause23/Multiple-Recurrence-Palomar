-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.Except
public import Batteries.Data.UInt
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Topology.WithTopology
@[expose] public section

namespace OAI

section

namespace Erdos3

theorem piOptionEquivProd_isometry {ι : Type*} [Fintype ι] {X : Option ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] :
    Isometry (Equiv.piOptionEquivProd : (∀ i, X i) → X none × (∀ i, X (some i))) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (x none, fun i => x (some i)) (y none, fun i => y (some i)) = dist x y
  rw [Prod.dist_eq]
  apply le_antisymm
  · apply max_le (dist_le_pi_dist x y none)
    exact (dist_pi_le_iff dist_nonneg).mpr (fun i => dist_le_pi_dist x y (some i))
  · apply (dist_pi_le_iff (le_trans dist_nonneg (le_max_left _ _))).mpr
    intro i
    cases i with
    | none => exact le_max_left _ _
    | some i => exact (dist_le_pi_dist (fun i => x (some i)) (fun i => y (some i)) i).trans (le_max_right _ _)

noncomputable def optionPiIsometryEquiv {ι : Type*} [Fintype ι] {X : Option ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] : (∀ i, X i) ≃ᵢ X none × (∀ i, X (some i)) where
  toEquiv := Equiv.piOptionEquivProd
  isometry_toFun := piOptionEquivProd_isometry

end Erdos3

end

end OAI
