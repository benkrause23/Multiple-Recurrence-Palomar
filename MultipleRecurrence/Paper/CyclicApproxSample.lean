module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import OAI.Combinatorics.Progressions.Estimates.ConvexEmpiricalApproximation
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.CyclicApproxDuality

/-! # The sampling step of Lemma `cyclicapprox`
Paper `sources/Multilinear_Jumps_Standalone.tex`, lines 676–681: a point of the convex hull of a
bounded set of pairs is approximated by an average of `K` atoms, with mean-square error
`O(B²/K)`. We use the vendored empirical-average lemma in the Euclidean space `ℓ²(G ⊕ G)`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace CyclicApprox

variable {n : ℕ} [NeZero n]

/-- The linear embedding of pairs of functions into a Euclidean space. -/
noncomputable def emb (n : ℕ) : P n →ₗ[ℝ] EuclideanSpace ℝ (ZMod n ⊕ ZMod n) where
  toFun p := WithLp.toLp 2 (Sum.elim p.1 p.2)
  map_add' p q := by ext i; cases i <;> simp
  map_smul' c p := by ext i; cases i <;> simp

lemma norm_emb_sq (p : P n) : ‖emb n p‖ ^ 2 = ∑ g, p.1 g ^ 2 + ∑ g, p.2 g ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp [emb]

/-- Maurey sampling: `K` atoms whose average is within mean square `2B²/K` of `z`. -/
theorem exists_sample {S : Set (P n)} {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hS : ∀ p ∈ S, (∀ g, |p.1 g| ≤ B₁) ∧ (∀ g, |p.2 g| ≤ B₁)) {z : P n}
    (hz : z ∈ convexHull ℝ S) (K : ℕ) (hK : 0 < K) :
    ∃ s : Fin K → P n, (∀ i, s i ∈ S) ∧
      ex (fun g => (((K : ℝ)⁻¹ • ∑ i, s i).1 g - z.1 g) ^ 2) ≤ 2 * B₁ ^ 2 / K ∧
      ex (fun g => (((K : ℝ)⁻¹ • ∑ i, s i).2 g - z.2 g) ^ 2) ≤ 2 * B₁ ^ 2 / K := by
  have hz' : emb n z ∈ convexHull ℝ (emb n '' S) := by
    rw [← LinearMap.image_convexHull]; exact ⟨z, hz, rfl⟩
  have hsq : ∀ p ∈ S, ‖emb n p‖ ^ 2 ≤ 2 * (n : ℝ) * B₁ ^ 2 := by
    intro p hp
    rw [norm_emb_sq]
    have h1 : ∀ g, p.1 g ^ 2 ≤ B₁ ^ 2 := fun g => sq_le_sq' (abs_le.1 ((hS p hp).1 g)).1
      (abs_le.1 ((hS p hp).1 g)).2
    have h2 : ∀ g, p.2 g ^ 2 ≤ B₁ ^ 2 := fun g => sq_le_sq' (abs_le.1 ((hS p hp).2 g)).1
      (abs_le.1 ((hS p hp).2 g)).2
    have e1 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => h1 g
    have e2 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => h2 g
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at e1 e2
    linarith
  set R := Real.sqrt (2 * (n : ℝ)) * B₁ with hR
  have hR2 : R ^ 2 = 2 * (n : ℝ) * B₁ ^ 2 := by
    rw [hR, mul_pow, Real.sq_sqrt (by positivity)]
  have hbd : ∀ q ∈ emb n '' S, ‖q‖ ≤ R := by
    rintro _ ⟨p, hp, rfl⟩
    exact abs_le_of_sq_le_sq' (by rw [hR2]; exact hsq p hp)
      (mul_nonneg (Real.sqrt_nonneg _) hB₁) |>.2
  obtain ⟨q, hq, hnorm⟩ := exists_convex_empirical_average hz' hbd K hK
  choose s hs hsq' using fun i => hq i
  refine ⟨s, hs, ?_⟩
  set avg : P n := (K : ℝ)⁻¹ • ∑ i, s i with havg
  have hid : (K : ℝ)⁻¹ • (∑ i, q i) - emb n z = emb n (avg - z) := by
    simp only [havg, map_sub, map_smul, map_sum, hsq']
  rw [hid, norm_emb_sq, hR2] at hnorm
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have c : ∑ g, (avg.1 g - z.1 g) ^ 2 + ∑ g, (avg.2 g - z.2 g) ^ 2 ≤
      2 * (n : ℝ) * B₁ ^ 2 / K := hnorm
  have e1 : 0 ≤ ∑ g, (avg.1 g - z.1 g) ^ 2 := Finset.sum_nonneg fun g _ => sq_nonneg _
  have e2 : 0 ≤ ∑ g, (avg.2 g - z.2 g) ^ 2 := Finset.sum_nonneg fun g _ => sq_nonneg _
  have hn := (n_pos (n := n)).ne'
  have hfin : (n : ℝ)⁻¹ * (2 * (n : ℝ) * B₁ ^ 2 / K) = 2 * B₁ ^ 2 / K := by
    field_simp
  constructor
  · unfold ex
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 n_pos.le)) hfin.le
  · unfold ex
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 n_pos.le)) hfin.le

end CyclicApprox

end MultilinearJumps

end
