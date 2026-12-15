module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Cauchy–Schwarz moment bound for the localized convolution

The `n`-th moment of the convolution `A * F` over `S + S` is bounded by the geometric mean of the
`n`-th moments of the autocorrelations of `A` and `F`. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

universe u

namespace MultilinearJumps

namespace ConvolutionMomentCS

variable {G : Type*} [Fintype G]

lemma pow_sum_eq (g : G → ℝ) (n : ℕ) :
    (∑ x, g x) ^ n = ∑ t : Fin n → G, ∏ i, g (t i) := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset G)) (fun _ x => g x)
  simpa [Fintype.piFinset_univ] using this

lemma sum_sq_eq (S : Finset G) (φ : G → G → ℝ) (n : ℕ) :
    ∑ t : Fin n → G, (∑ s ∈ S, ∏ i, φ s (t i)) ^ 2 =
      ∑ s ∈ S, ∑ s' ∈ S, (∑ t, φ s t * φ s' t) ^ n := by
  have h1 : ∀ t : Fin n → G, (∑ s ∈ S, ∏ i, φ s (t i)) ^ 2 =
      ∑ s ∈ S, ∑ s' ∈ S, ∏ i, (φ s (t i) * φ s' (t i)) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [pow_sum_eq]

end ConvolutionMomentCS

open ConvolutionMomentCS in
theorem convolution_moment_cauchy_schwarz {G : Type u} [AddCommGroup G] [Fintype G]
    (S : Finset G) (A F : G → ℝ) (n : ℕ) :
    ∑ s₁ ∈ S, ∑ s₂ ∈ S, (∑ x, A x * F (s₁ + s₂ - x)) ^ n ≤
      Real.sqrt (∑ s ∈ S, ∑ s' ∈ S, (∑ x, A (x + (s - s')) * A x) ^ n) *
        Real.sqrt (∑ s ∈ S, ∑ s' ∈ S, (∑ x, F (x + (s - s')) * F x) ^ n) := by
  set a : (Fin n → G) → ℝ := fun t => ∑ s ∈ S, ∏ i, A (s - t i) with ha
  set f : (Fin n → G) → ℝ := fun t => ∑ s ∈ S, ∏ i, F (s + t i) with hf
  have hconv : ∀ s₁ s₂ : G, (∑ x, A x * F (s₁ + s₂ - x)) ^ n =
      ∑ t : Fin n → G, (∏ i, A (s₁ - t i)) * ∏ i, F (s₂ + t i) := by
    intro s₁ s₂
    have e : (∑ x, A x * F (s₁ + s₂ - x)) = ∑ t, A (s₁ - t) * F (s₂ + t) := by
      refine (Fintype.sum_equiv (Equiv.subLeft s₁) _ _ ?_).symm
      intro t
      simp only [Equiv.subLeft_apply]
      congr 2
      abel
    rw [e, pow_sum_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.prod_mul_distrib]
  have hL : ∑ s₁ ∈ S, ∑ s₂ ∈ S, (∑ x, A x * F (s₁ + s₂ - x)) ^ n = ∑ t, a t * f t := by
    simp_rw [hconv]
    simp only [ha, hf, Finset.sum_mul_sum]
    refine (Finset.sum_congr rfl fun s _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  have hA : ∑ t, a t ^ 2 = ∑ s ∈ S, ∑ s' ∈ S, (∑ x, A (x + (s - s')) * A x) ^ n := by
    rw [sum_sq_eq S (fun s t => A (s - t)) n]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    congr 1
    refine Fintype.sum_equiv (Equiv.subLeft s') _ _ ?_
    intro t
    simp only [Equiv.subLeft_apply]
    congr 2
    abel
  have hF : ∑ t, f t ^ 2 = ∑ s ∈ S, ∑ s' ∈ S, (∑ x, F (x + (s - s')) * F x) ^ n := by
    rw [sum_sq_eq S (fun s t => F (s + t)) n]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft s') _ _ ?_
    intro t
    simp only [Equiv.coe_addLeft]
    congr 2
    abel
  rw [hL, ← hA, ← hF]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end MultilinearJumps

end
