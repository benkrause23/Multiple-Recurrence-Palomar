-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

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
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.WithTopology
@[expose] public section

namespace OAI

section

namespace Erdos3

theorem exists_orthogonal_section
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π) :
    ∃ L : F →ₗ[ℝ] E, (∀ y, π (L y) = y) ∧
      ∀ x, L (π x) = x - (LinearMap.ker π).starProjection x := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hret : ∀ y, π (s y) = y := fun y => LinearMap.congr_fun hs y
  let K := LinearMap.ker π
  let L : F →ₗ[ℝ] E := (LinearMap.id - K.starProjection.toLinearMap).comp s
  have hL (y : F) : L y = s y - K.starProjection (s y) := rfl
  have hzero (x : E) : π (K.starProjection x) = 0 := K.starProjection_apply_mem x
  have hright (y : F) : π (L y) = y := by rw [hL, map_sub, hret, hzero, sub_zero]
  have horth (y : F) : L y ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (s y)
  refine ⟨L, hright, ?_⟩
  intro x
  let w := x - K.starProjection x
  have hw : w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hpw : π w = π x := by change π (x - K.starProjection x) = π x; rw [map_sub, hzero, sub_zero]
  have hk : L (π x) - w ∈ K := by
    change π (L (π x) - w) = 0
    rw [map_sub, hright, hpw, sub_self]
  have ho : L (π x) - w ∈ Kᗮ := Kᗮ.sub_mem (horth _) hw
  have hz : inner ℝ (L (π x) - w) (L (π x) - w) = 0 :=
    Submodule.inner_right_of_mem_orthogonal hk ho
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end Erdos3

end

end OAI
