-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Lipschitz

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

open scoped NNReal

variable {X Y : Type*} [Nonempty X] [PseudoMetricSpace Y]
  (φ : X → Y) (L : ℝ≥0)

noncomputable def mcShaneEnvelope (f : X → ℝ) (y : Y) : ℝ :=
  ⨅ x, f x + L * dist y (φ x)

omit [Nonempty X] in
theorem mcShaneEnvelope_bddBelow (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Y) :
    BddBelow (Set.range (fun x => f x + L * dist y (φ x))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact add_nonneg (hf x) (mul_nonneg L.coe_nonneg dist_nonneg)

theorem mcShaneEnvelope_nonneg (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Y) :
    0 ≤ mcShaneEnvelope φ L f y :=
  le_ciInf (fun x => add_nonneg (hf x) (mul_nonneg L.coe_nonneg dist_nonneg))

omit [Nonempty X] in
theorem mcShaneEnvelope_le (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Y) (x : X) :
    mcShaneEnvelope φ L f y ≤ f x + L * dist y (φ x) :=
  ciInf_le (mcShaneEnvelope_bddBelow φ L f hf y) x

theorem mcShaneEnvelope_lipschitz (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    LipschitzWith L (mcShaneEnvelope φ L f) := by
  apply LipschitzWith.of_le_add_mul
  intro y z
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro x
  rw [sub_le_iff_le_add]
  calc
    mcShaneEnvelope φ L f y ≤ f x + L * dist y (φ x) := mcShaneEnvelope_le φ L f hf y x
    _ ≤ f x + L * dist z (φ x) + L * dist y z := by
      have h := mul_le_mul_of_nonneg_left (dist_triangle y z (φ x)) L.coe_nonneg
      linarith

theorem mcShaneEnvelope_eq (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hLip : ∀ x z, |f x - f z| ≤ L * dist (φ x) (φ z)) (x : X) :
    mcShaneEnvelope φ L f (φ x) = f x := by
  apply le_antisymm
  · simpa only [dist_self, mul_zero, add_zero] using mcShaneEnvelope_le φ L f hf (φ x) x
  · apply le_ciInf
    intro z
    have h := (le_abs_self (f x - f z)).trans (hLip x z)
    linarith

theorem mcShaneEnvelope_le_add (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) {δ : ℝ}
    (hfg : ∀ x, f x ≤ g x + δ) (y : Y) :
    mcShaneEnvelope φ L f y ≤ mcShaneEnvelope φ L g y + δ := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro x
  have h := mcShaneEnvelope_le φ L f hf y x
  linarith [hfg x]

theorem mcShaneEnvelope_abs_sub_le (f g : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {δ : ℝ}
    (hfg : ∀ x, |f x - g x| ≤ δ) (y : Y) :
    |mcShaneEnvelope φ L f y - mcShaneEnvelope φ L g y| ≤ δ := by
  apply abs_le.mpr
  constructor
  · have h := mcShaneEnvelope_le_add φ L g f hg
      (fun x => by have hx := (abs_le.mp (hfg x)).1; linarith) y
    linarith
  · have h := mcShaneEnvelope_le_add φ L f g hf
      (fun x => by have hx := (abs_le.mp (hfg x)).2; linarith) y
    linarith

end Erdos3

end

end OAI
