-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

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

open MeasureTheory Module

theorem euclidean_closedBall_volume_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (B : ℝ) (hB : 0 ≤ B) :
    volume.real (Metric.closedBall (0 : E) B) ≤ (2 * B) ^ finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  let e : E ≃ᵐ (Fin (finrank ℝ E) → ℝ) :=
    b.repr.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm
  have he : MeasurePreserving e :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).comp b.measurePreserving_repr
  let C : Set (Fin (finrank ℝ E) → ℝ) := Set.Icc (fun _ => -B) (fun _ => B)
  have hsub : Metric.closedBall (0 : E) B ⊆ e ⁻¹' C := by
    intro x hx
    have hxnorm : ‖x‖ ≤ B := mem_closedBall_zero_iff.mp hx
    have hi : ∀ i, |e x i| ≤ B := by
      intro i
      change |b.repr x i| ≤ B
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (b.repr x) i).trans ((b.repr.norm_map x).le.trans hxnorm)
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  have hmeas : MeasurableSet C := measurableSet_Icc
  have hfinite : volume C ≠ ⊤ := by
    simp only [C, Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have hvolume : volume.real (e ⁻¹' C) = (2 * B) ^ finrank ℝ E := by
    rw [measureReal_def, he.measure_preimage hmeas.nullMeasurableSet]
    have horder : (fun _ : Fin (finrank ℝ E) => -B) ≤ (fun _ => B) := fun _ => by linarith
    simp only [C, Real.volume_Icc_pi_toReal horder, sub_neg_eq_add, ← two_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hvolume]
  exact measureReal_mono hsub (by rw [he.measure_preimage hmeas.nullMeasurableSet]; exact hfinite)

end Erdos3

end

end OAI
