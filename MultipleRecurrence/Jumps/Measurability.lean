module

public import MultipleRecurrence.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Instances.ENat

/-! # Measurability of the jump count, the `r`-variation and the multilinear averages

All four objects of the frozen definitions are measurable functions of the base point once the
coordinate maps `y ↦ z y N` are measurable. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

variable {m : ℕ}

namespace Measurability

/-- The set of points where there are `k` admissible pairs is measurable. -/
private lemma measurableSet_pairs {X : Type u} [MeasurableSpace X] {z : X → ℕ → ℂ}
    (hz : ∀ N, Measurable fun y ↦ z y N) (lam : ℝ) (k : ℕ) :
    MeasurableSet {y | ∃ u v : ℕ → ℕ,
      (∀ j < k, 0 < u j ∧ u j < v j ∧ lam < ‖z y (v j) - z y (u j)‖) ∧
      ∀ j, j + 1 < k → v j ≤ u (j + 1)} := by
  have key : {y | ∃ u v : ℕ → ℕ,
      (∀ j < k, 0 < u j ∧ u j < v j ∧ lam < ‖z y (v j) - z y (u j)‖) ∧
      ∀ j, j + 1 < k → v j ≤ u (j + 1)} =
      ⋃ (u : Fin k → ℕ) (v : Fin k → ℕ) (_ : (∀ j, 0 < u j ∧ u j < v j) ∧
          ∀ (j : ℕ) (h : j + 1 < k), v ⟨j, by omega⟩ ≤ u ⟨j + 1, h⟩),
        ⋂ j : Fin k, {y | lam < ‖z y (v j) - z y (u j)‖} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨u, v, hp, hc⟩
      refine ⟨fun j => u j, fun j => v j, ⟨fun j => ⟨(hp j j.2).1, (hp j j.2).2.1⟩,
        fun j h => hc j h⟩, fun j => (hp j j.2).2.2⟩
    · rintro ⟨u, v, ⟨h1, h2⟩, h3⟩
      refine ⟨fun j => if h : j < k then u ⟨j, h⟩ else 0,
        fun j => if h : j < k then v ⟨j, h⟩ else 0, fun j hj => ?_, fun j hj => ?_⟩
      · simpa [hj] using ⟨(h1 ⟨j, hj⟩).1, (h1 ⟨j, hj⟩).2, h3 ⟨j, hj⟩⟩
      · have h4 : j < k := by omega
        simpa [hj, h4] using h2 j hj
  rw [key]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun j => ?_
  exact measurableSet_lt measurable_const (((hz _).sub (hz _)).norm)

end Measurability

theorem measurable_jumpCount {X : Type u} [MeasurableSpace X] {z : X → ℕ → ℂ}
    (hz : ∀ N, Measurable fun y ↦ z y N) (lam : ℝ) :
    Measurable fun y ↦ jumpCount lam (z y) := by
  classical
  have : BorelSpace ℕ∞ := ⟨(borel_eq_top_of_countable).symm⟩
  unfold jumpCount
  refine Measurable.iSup fun k => ?_
  simp_rw [iSup_eq_if]
  exact Measurable.ite (Measurability.measurableSet_pairs hz lam k) measurable_const
    measurable_const

theorem measurable_rVariation {X : Type u} [MeasurableSpace X] {z : X → ℕ → ℂ}
    (hz : ∀ N, Measurable fun y ↦ z y N) (r : ℝ) :
    Measurable fun y ↦ rVariation r (z y) := by
  unfold rVariation
  refine Measurable.iSup fun l => Measurable.iSup fun N => Measurable.iSup_Prop _ ?_
  refine Measurable.iSup_Prop _ ?_
  refine Measurable.pow_const (Finset.measurable_sum _ fun j _ => ?_) _
  exact (((hz _).sub (hz _)).enorm).pow_const _

namespace Measurability

private lemma measurable_perm_pow {X : Type u} [MeasurableSpace X] (e : Equiv.Perm X)
    (he : Measurable e) (n : ℕ) : Measurable ⇑(e ^ n) := by
  rw [Equiv.Perm.coe_pow]
  exact he.iterate n

private lemma measurable_perm_zpow {X : Type u} [MeasurableSpace X] (T : X ≃ᵐ X) (s : ℤ) :
    Measurable ⇑(T.toEquiv ^ s) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg s
  · rw [zpow_natCast]
    exact measurable_perm_pow _ T.measurable n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact measurable_perm_pow _ T.symm.measurable n

end Measurability

theorem measurable_multilinearAverage {X : Type u} [MeasurableSpace X] (T : X ≃ᵐ X)
    (b : Fin m → ℤ) {f : Fin m → X → ℂ} (hf : ∀ i, Measurable (f i)) (N : ℕ) :
    Measurable (multilinearAverage T b f N) := by
  unfold multilinearAverage
  refine Measurable.const_mul (Finset.measurable_sum _ fun n _ => ?_) _
  exact Finset.measurable_prod _ fun i _ =>
    (hf i).comp (Measurability.measurable_perm_zpow T _)

theorem measurable_multilinearAverageIter {X : Type u} [MeasurableSpace X] {T : X → X}
    (hT : Measurable T) (b : Fin m → ℤ) {f : Fin m → X → ℂ} (hf : ∀ i, Measurable (f i))
    (N : ℕ) : Measurable (multilinearAverageIter T b f N) := by
  unfold multilinearAverageIter
  refine Measurable.const_mul (Finset.measurable_sum _ fun n _ => ?_) _
  exact Finset.measurable_prod _ fun i _ => (hf i).comp (hT.iterate _)

end MultilinearJumps

end
