-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.MeasureTheory.Integral.Prod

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
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Data.String.Defs
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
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

theorem integral_dirac_first {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (z : Z) (f : Z × X → ℝ) (hf : Measurable f) :
    (∫ p, f p ∂(Measure.dirac z).prod ν) = ∫ x, f (z, x) ∂ν := by
  rw [Measure.dirac_prod]
  exact integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem integral_dirac_first_nested {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (z : Z) (f : (Z × X) × Y → ℝ) (hf : Measurable f) :
    (∫ p, f p ∂((Measure.dirac z).prod μ).prod ν) =
      ∫ p : X × Y, f ((z, p.1), p.2) ∂μ.prod ν := by
  have he : ((Measure.dirac z).prod μ).prod ν =
      (μ.prod ν).map (fun p : X × Y => ((z, p.1), p.2)) := by
    calc
      _ = (μ.map (Prod.mk z)).prod (ν.map id) := by
        rw [Measure.dirac_prod, Measure.map_id]
      _ = _ := Measure.map_prod_map μ ν measurable_prodMk_left measurable_id
  rw [he]
  exact integral_map
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd).aemeasurable hf.aestronglyMeasurable

end Erdos3

end

end OAI
