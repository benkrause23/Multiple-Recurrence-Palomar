-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic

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

variable {G : Type*} [Group G]

def powerSubgroup (G : Type*) [Group G] (m : ℕ) : Subgroup G :=
  Subgroup.closure (Set.range (fun g : G => g ^ m))

theorem pow_mem_powerSubgroup (g : G) (m : ℕ) : g ^ m ∈ powerSubgroup G m :=
  Subgroup.subset_closure ⟨g, rfl⟩

theorem powerSubgroup_map_le (f : G →* G) (m : ℕ) :
    (powerSubgroup G m).map f ≤ powerSubgroup G m := by
  rw [Subgroup.map_le_iff_le_comap]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨g, rfl⟩
  change f (g ^ m) ∈ powerSubgroup G m
  rw [map_pow]
  exact pow_mem_powerSubgroup _ _

instance powerSubgroup_characteristic (m : ℕ) : (powerSubgroup G m).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr (fun f => powerSubgroup_map_le f.toMonoidHom m)

def subgroupPowerCover (Γ : Subgroup G) (m : ℕ) : Subgroup G :=
  (powerSubgroup Γ m).map Γ.subtype

theorem subgroupPowerCover_le (Γ : Subgroup G) (m : ℕ) : subgroupPowerCover Γ m ≤ Γ := by
  rintro _ ⟨g, _, rfl⟩
  exact g.property

theorem pow_mem_subgroupPowerCover (Γ : Subgroup G) {g : G} (hg : g ∈ Γ) (m : ℕ) :
    g ^ m ∈ subgroupPowerCover Γ m :=
  Subgroup.mem_map.mpr ⟨(⟨g, hg⟩ : Γ) ^ m, pow_mem_powerSubgroup _ _, rfl⟩

theorem subgroupPowerCover_le_iff (Γ Λ : Subgroup G) (m : ℕ) :
    subgroupPowerCover Γ m ≤ Λ ↔ ∀ g ∈ Γ, g ^ m ∈ Λ := by
  constructor
  · intro h g hg
    exact h (pow_mem_subgroupPowerCover Γ hg m)
  · intro h
    apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g, rfl⟩
    exact h g g.property

theorem subgroupPowerCover_subgroupOf (Γ : Subgroup G) (m : ℕ) :
    (subgroupPowerCover Γ m).subgroupOf Γ = powerSubgroup Γ m := by
  change ((powerSubgroup Γ m).map Γ.subtype).comap Γ.subtype = _
  exact Subgroup.comap_map_eq_self_of_injective (f := Γ.subtype) Subtype.val_injective _

instance subgroupPowerCover_characteristic (Γ : Subgroup G) (m : ℕ) :
    ((subgroupPowerCover Γ m).subgroupOf Γ).Characteristic := by
  rw [subgroupPowerCover_subgroupOf]
  infer_instance

instance subgroupPowerCover_normal (Γ : Subgroup G) (m : ℕ) :
    ((subgroupPowerCover Γ m).subgroupOf Γ).Normal := inferInstance

end Erdos3

end

end OAI
