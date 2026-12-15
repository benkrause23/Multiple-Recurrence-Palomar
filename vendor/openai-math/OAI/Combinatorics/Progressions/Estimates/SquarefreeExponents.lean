-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finsupp.Fintype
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

def SquarefreeExponent {ι : Type*} (a : ι →₀ ℕ) : Prop := ∀ i, a i ≤ 1

abbrev SquarefreeIndex (ι : Type*) := {a : ι →₀ ℕ // SquarefreeExponent a}

theorem not_squarefreeExponent_add_right {ι : Type*} (a b : ι →₀ ℕ)
    (hb : ¬SquarefreeExponent b) : ¬SquarefreeExponent (a + b) := by
  intro h
  apply hb
  intro i
  have hi : a i + b i ≤ 1 := h i
  omega

theorem squarefreeExponent_add_iff {ι : Type*} (a b : ι →₀ ℕ)
    (ha : SquarefreeExponent a) (hb : SquarefreeExponent b) :
    SquarefreeExponent (a + b) ↔ Disjoint a.support b.support := by
  classical
  rw [Finset.disjoint_left]
  constructor
  · intro h i hi hj
    have hsum : a i + b i ≤ 1 := h i
    have hai := Finsupp.mem_support_iff.mp hi
    have hbi := Finsupp.mem_support_iff.mp hj
    omega
  · intro h i
    have hai := ha i
    have hbi := hb i
    change a i + b i ≤ 1
    by_cases hzero : a i = 0
    · omega
    · have hz : b i = 0 := by
        by_contra hn
        exact h (Finsupp.mem_support_iff.mpr hzero) (Finsupp.mem_support_iff.mpr hn)
      omega

noncomputable def squarefreeIndexEquiv (ι : Type*) [Fintype ι] :
    SquarefreeIndex ι ≃ (ι → Fin 2) where
  toFun a i := ⟨a.val i, Nat.lt_succ_of_le (a.property i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),
    fun i => Nat.le_of_lt_succ (f i).isLt⟩
  left_inv _ := Subtype.ext (Finsupp.ext fun _ => rfl)
  right_inv _ := funext fun _ => Fin.ext rfl

noncomputable instance squarefreeIndexFintype (ι : Type*) [Fintype ι] : Fintype (SquarefreeIndex ι) := by
  classical
  exact Fintype.ofEquiv (ι → Fin 2) (squarefreeIndexEquiv ι).symm

theorem card_squarefreeIndex (ι : Type*) [Fintype ι] :
    Fintype.card (SquarefreeIndex ι) = 2 ^ Fintype.card ι := by
  classical
  rw [Fintype.card_congr (squarefreeIndexEquiv ι), Fintype.card_fun, Fintype.card_fin]

end Erdos3

end

end OAI
