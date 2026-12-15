-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Basic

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

theorem finite_cover_inside_image {X Y I : Type*} [Nonempty X] [PseudoMetricSpace Y]
    (f : X → Y) (c : I → Y) {δ : ℝ} (hcover : ∀ x, ∃ i, dist (f x) (c i) ≤ δ) :
    ∃ a : I → X, ∀ x, ∃ i, dist (f x) (f (a i)) ≤ 2 * δ := by
  classical
  let a : I → X := fun i => if h : ∃ x, dist (f x) (c i) ≤ δ then Classical.choose h
    else Classical.ofNonempty
  have ha (i : I) (h : ∃ x, dist (f x) (c i) ≤ δ) : dist (f (a i)) (c i) ≤ δ := by
    simpa only [a, dite_eq_left h] using Classical.choose_spec h
  refine ⟨a, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  refine ⟨i, (dist_triangle (f x) (c i) (f (a i))).trans ?_⟩
  rw [dist_comm (c i)]
  linarith [ha i ⟨x, hi⟩]

end Erdos3

end

end OAI
