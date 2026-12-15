module

public import OAI.Combinatorics.Progressions.Linear.ShiftFailurePositiveBasis
public import OAI.Combinatorics.Progressions.Estimates.CommonPositivePartitionRefinement
public import OAI.Combinatorics.Progressions.Estimates.FactoredPositiveShiftContradiction

/-! # The conclusion of the two-site expansion

`ExpansionData s N P e Hs t` says that the family of functions `t h` (`h ∈ Hs`) is, up to mean
error `e`, a sum `∑ i, ∑ j, A i x * A j (x + h) * U h i j x` over a partition of unity `A` into
positive nilsequences of degree `s + 2`, with coefficients `U h i j` of degree `s`. `ExpOut B P`
packages this for the tests of a positive shift basis. -/

@[expose] public section

open OAI.Erdos3
open scoped BigOperators TensorProduct

namespace MultilinearJumps

namespace RecoveryExpansion

/-- A partition of unity into degree-`s + 2` positive nilsequences with degree-`s` coefficients
reproducing the family `t` on `Hs` up to mean error `e`. -/
def ExpansionData (s N : ℕ) [NeZero N] (P e : ℝ) (Hs : Finset (ZMod N))
    (t : ZMod N → ZMod N → ℝ) : Prop :=
  ∃ (I : ℕ) (A : Fin I → ZMod N → ℝ), (I : ℝ) ≤ Real.exp P ∧
    (∀ i, PositiveCyclicNiltest.{0} (s + 2) N P (A i)) ∧ (∀ x, ∑ i, A i x = 1) ∧
    ∃ U : ZMod N → Fin I → Fin I → ZMod N → ℝ,
      (∀ h ∈ Hs, ∀ i j, PositiveCyclicNiltest.{0} s N P (U h i j)) ∧
      ∀ h ∈ Hs, 𝔼 x, |t h x - ∑ i, ∑ j, A i x * A j (x + h) * U h i j x| ≤ e

theorem ExpansionData.mono {s N : ℕ} [NeZero N] {P P' e e' : ℝ} {Hs : Finset (ZMod N)}
    {t : ZMod N → ZMod N → ℝ} (h : ExpansionData s N P e Hs t) (hP : P ≤ P') (he : e ≤ e') :
    ExpansionData s N P' e' Hs t := by
  obtain ⟨I, A, hI, hA, hsum, U, hU, herr⟩ := h
  exact ⟨I, A, hI.trans (Real.exp_le_exp.mpr hP), fun i => (hA i).mono le_rfl hP, hsum, U,
    fun h hh i j => (hU h hh i j).mono le_rfl hP, fun h hh => (herr h hh).trans he⟩

theorem ExpansionData.mono_shifts {s N : ℕ} [NeZero N] {P e : ℝ} {Hs Hs' : Finset (ZMod N)}
    {t : ZMod N → ZMod N → ℝ} (h : ExpansionData s N P e Hs t) (hH : Hs' ⊆ Hs) :
    ExpansionData s N P e Hs' t := by
  obtain ⟨I, A, hI, hA, hsum, U, hU, herr⟩ := h
  exact ⟨I, A, hI, hA, hsum, U, fun h hh => hU h (hH hh), fun h hh => herr h (hH hh)⟩

/-- Reindex a finite-type partition by `Fin`. -/
theorem ExpansionData.of_fintype {s N : ℕ} [NeZero N] {P e : ℝ} {Hs : Finset (ZMod N)}
    {t : ZMod N → ZMod N → ℝ} {I : Type} [Fintype I] (A : I → ZMod N → ℝ)
    (U : ZMod N → I → I → ZMod N → ℝ) (hcard : (Fintype.card I : ℝ) ≤ Real.exp P)
    (hA : ∀ i, PositiveCyclicNiltest.{0} (s + 2) N P (A i)) (hsum : ∀ x, ∑ i, A i x = 1)
    (hU : ∀ h ∈ Hs, ∀ i j, PositiveCyclicNiltest.{0} s N P (U h i j))
    (herr : ∀ h ∈ Hs, 𝔼 x, |t h x - ∑ i, ∑ j, A i x * A j (x + h) * U h i j x| ≤ e) :
    ExpansionData s N P e Hs t := by
  let σ := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun k => A (σ k), hcard, fun k => hA _, fun x => ?_,
    fun h k l => U h (σ k) (σ l), fun h hh k l => hU h hh _ _, fun h hh => ?_⟩
  · exact (Equiv.sum_comp σ (fun i => A i x)).trans (hsum x)
  · have key : ∀ x, ∑ k, ∑ l, A (σ k) x * A (σ l) (x + h) * U h (σ k) (σ l) x =
        ∑ i, ∑ j, A i x * A j (x + h) * U h i j x := fun x => by
      rw [← Equiv.sum_comp σ (fun i => ∑ j, A i x * A j (x + h) * U h i j x)]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Equiv.sum_comp σ (fun j => A (σ k) x * A j (x + h) * U h (σ k) j x)
    simpa only [key] using herr h hh

/-- Transport along an equality of the expanded families on `Hs`. -/
theorem ExpansionData.congr {s N : ℕ} [NeZero N] {P e : ℝ} {Hs : Finset (ZMod N)}
    {t t' : ZMod N → ZMod N → ℝ} (h : ExpansionData s N P e Hs t)
    (ht : ∀ h ∈ Hs, ∀ x, t h x = t' h x) : ExpansionData s N P e Hs t' := by
  obtain ⟨I, A, hI, hA, hsum, U, hU, herr⟩ := h
  refine ⟨I, A, hI, hA, hsum, U, hU, fun h hh => ?_⟩
  simpa only [← ht h hh] using herr h hh

/-- Package an identity `t h x = ∑ i, ∑ j, A i x * A j (x + h) * U h i j x + err h x` with a
mean bound on `err`. -/
theorem ExpansionData.of_identity {s N : ℕ} [NeZero N] {P e : ℝ} {Hs : Finset (ZMod N)}
    {t : ZMod N → ZMod N → ℝ} {I : Type} [Fintype I] (A : I → ZMod N → ℝ)
    (U : ZMod N → I → I → ZMod N → ℝ) (err : ZMod N → ZMod N → ℝ)
    (hcard : (Fintype.card I : ℝ) ≤ Real.exp P)
    (hA : ∀ i, PositiveCyclicNiltest.{0} (s + 2) N P (A i)) (hsum : ∀ x, ∑ i, A i x = 1)
    (hU : ∀ h ∈ Hs, ∀ i j, PositiveCyclicNiltest.{0} s N P (U h i j))
    (heval : ∀ h ∈ Hs, ∀ x,
      t h x = (∑ i, ∑ j, A i x * A j (x + h) * U h i j x) + err h x)
    (hmean : ∀ h ∈ Hs, (𝔼 x, |err h x|) ≤ e) : ExpansionData s N P e Hs t := by
  refine ExpansionData.of_fintype A U hcard hA hsum hU fun h hh => ?_
  have hE : ∀ x, t h x - ∑ i, ∑ j, A i x * A j (x + h) * U h i j x = err h x := fun x => by
    rw [heval h hh x]
    ring
  simp only [hE]
  exact hmean h hh

/-- The error bound of the partition expansion, at precision `exp (-1)`. -/
theorem partition_error_le {p E A N : ℝ} (hE : 0 ≤ E) (hA : E + 1 + 2 * p + 32 ≤ A)
    (hN : Real.exp A ≤ N) : Real.exp E * Real.exp (-A) + 3 / N ≤ Real.exp (-(2 * p)) := by
  have h1 := partition_expansion_error_small (p := p) (R := 1) (E := E) (A := A) (N := N)
    (δ := 1) hE hA hN (Real.exp_le_one_iff.mpr (by norm_num))
  have h2 : Real.exp (-2 * p) = Real.exp (-(2 * p)) := by ring_nf
  have h3 : 0 < Real.exp (-(2 * p)) := Real.exp_pos _
  rw [h2] at h1
  linarith

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

/-- The expansion of the tests of a positive shift basis at complexity `P`: a set of shifts of
density `exp (-P)` inside `B.shifts` on which `Re (B.test h)` has a two-site expansion with mean
error `exp (-(2 q))`. -/
def ExpOut {s N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
    (B : PositiveShiftBasis.{0} (s + 1) N q a J) (P : ℝ) : Prop :=
  ∃ H ⊆ B.shifts, Real.exp (-P) * N ≤ H.card ∧
    ExpansionData s N P (Real.exp (-(2 * q))) H
      (fun h x => ((B.test h).evalCyclic N (fun _ => x)).re)

theorem ExpOut.mono {s N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
    {B : PositiveShiftBasis.{0} (s + 1) N q a J} {P P' : ℝ} (h : ExpOut B P) (hP : P ≤ P') :
    ExpOut B P' := by
  obtain ⟨H, hHB, hcard, hexp⟩ := h
  refine ⟨H, hHB, ?_, hexp.mono hP le_rfl⟩
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hP))
    (Nat.cast_nonneg N)).trans hcard

end RecoveryExpansion

end MultilinearJumps

end
