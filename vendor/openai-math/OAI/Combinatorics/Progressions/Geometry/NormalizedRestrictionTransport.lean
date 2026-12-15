-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Restrict

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Data.String.Defs
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
@[expose] public section

namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ENNReal

theorem normalizedRestriction_map_equiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    (μ : Measure X) (ν : Measure Y) {c : ℝ≥0∞} (hc : c ≠ 0) (hcfin : c ≠ ⊤)
    (hmap : μ.map e = c • ν) (s : Set X) :
    ((μ s)⁻¹ • μ.restrict s).map e =
      (ν (e '' s))⁻¹ • ν.restrict (e '' s) := by
  have hm : μ s = c * ν (e '' s) := by
    have h := congrArg (fun m : Measure Y => m (e '' s)) hmap
    simpa only [e.map_apply, Set.preimage_image_eq _ e.injective,
      Measure.smul_apply, smul_eq_mul] using h
  have hr : (μ.restrict s).map e = c • ν.restrict (e '' s) := by
    have h := e.restrict_map μ (e '' s)
    rw [hmap, Measure.restrict_smul, Set.preimage_image_eq _ e.injective] at h
    exact h.symm
  rw [Measure.map_smul _ e.measurable.aemeasurable, hr, hm, smul_smul,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hcfin), mul_right_comm,
    ENNReal.inv_mul_cancel hc hcfin, one_mul]

end Erdos3

end

end OAI
