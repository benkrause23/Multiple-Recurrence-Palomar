module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.ZMod.Basic
public import MultipleRecurrence.Nilseq.MotionBase

/-! # Property N4 layer: boxes, parts and residues

Combinatorial lemmas for `motion_residue_mode`: splitting `motionBox` in the first coordinate into
consecutive parts, counting residues in an interval, and a convex-combination pigeonhole. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

namespace W62A

/-! #### convex pigeonhole -/

theorem exists_pos_weight_le_norm {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (x : ι → ℂ) {ε : ℝ} (h : ε ≤ ‖∑ i, (w i : ℂ) * x i‖) :
    ∃ i, 0 < w i ∧ ε ≤ ‖x i‖ := by
  by_contra hcon
  push Not at hcon
  have hnorm : ∀ i, ‖(w i : ℂ) * x i‖ = w i * ‖x i‖ := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
  have h1 : ‖∑ i, (w i : ℂ) * x i‖ < ε := by
    calc ‖∑ i, (w i : ℂ) * x i‖ ≤ ∑ i, ‖(w i : ℂ) * x i‖ := norm_sum_le _ _
      _ < ∑ i, w i * ε := by
        apply Finset.sum_lt_sum
        · intro i _
          rw [hnorm]
          rcases (hw i).eq_or_lt with h0 | h0
          · rw [← h0]; simp
          · exact mul_le_mul_of_nonneg_left (hcon i h0).le (hw i)
        · obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
            by_contra hh
            push Not at hh
            have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hh i
            linarith
          refine ⟨i, Finset.mem_univ _, ?_⟩
          rw [hnorm]
          exact mul_lt_mul_of_pos_left (hcon i hi) hi
      _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]
  linarith

theorem norm_expect_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖𝔼 i ∈ s, f i‖ ≤ c := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · exact Finset.expect_le hs h

/-! #### the box `motionBox` -/

theorem mem_motionBox {a : ℤ} {ℓ : ℕ} {N : Fin 2 → ℕ} {v : Var → ℤ} :
    v ∈ motionBox a ℓ N ↔
      a ≤ v 0 ∧ v 0 < a + ℓ ∧ 1 ≤ v 1 ∧ v 1 < 1 + N 0 ∧ 1 ≤ v 2 ∧ v 2 < 1 + N 1 := by
  unfold motionBox
  rw [mem_translatedIntegerBox, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [and_assoc]

theorem motionBox_eq_piFinset (a : ℤ) (ℓ : ℕ) (N : Fin 2 → ℕ) :
    motionBox a ℓ N = Fintype.piFinset
      ![Finset.Ico a (a + ℓ), Finset.Ico 1 (1 + (N 0 : ℤ)), Finset.Ico 1 (1 + (N 1 : ℤ))] := by
  ext v
  rw [mem_motionBox, Fintype.mem_piFinset]
  simp [Fin.forall_fin_succ, and_assoc]

theorem card_motionBox (a : ℤ) (ℓ : ℕ) (N : Fin 2 → ℕ) :
    (motionBox a ℓ N).card = ℓ * N 0 * N 1 := by
  rw [motionBox_eq_piFinset, Fintype.card_piFinset, Fin.prod_univ_three]
  simp [mul_assoc]

theorem sum_motionBox_split (a : ℤ) (ℓ₁ ℓ₂ : ℕ) (N : Fin 2 → ℕ) (g : (Var → ℤ) → ℂ) :
    ∑ v ∈ motionBox a (ℓ₁ + ℓ₂) N, g v =
      ∑ v ∈ motionBox a ℓ₁ N, g v + ∑ v ∈ motionBox (a + ℓ₁) ℓ₂ N, g v := by
  classical
  have hu : motionBox a (ℓ₁ + ℓ₂) N = motionBox a ℓ₁ N ∪ motionBox (a + ℓ₁) ℓ₂ N := by
    ext v
    simp only [Finset.mem_union, mem_motionBox]
    push_cast
    omega
  have hd : Disjoint (motionBox a ℓ₁ N) (motionBox (a + ℓ₁) ℓ₂ N) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [mem_motionBox] at h1 h2
    omega
  rw [hu, Finset.sum_union hd]

theorem motionBox_zero (a : ℤ) (N : Fin 2 → ℕ) : motionBox a 0 N = ∅ := by
  ext v
  simp only [mem_motionBox, Finset.notMem_empty, iff_false]
  omega

/-- splitting the first side of a box into consecutive parts with monotone endpoints `f`. -/
theorem sum_motionBox_parts (a : ℤ) (f : ℕ → ℕ) (hf : Monotone f) (hf0 : f 0 = 0)
    (N : Fin 2 → ℕ) (g : (Var → ℤ) → ℂ) (M : ℕ) :
    ∑ v ∈ motionBox a (f M) N, g v =
      ∑ j ∈ Finset.range M, ∑ v ∈ motionBox (a + f j) (f (j + 1) - f j) N, g v := by
  induction M with
  | zero => simp [hf0, motionBox_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : f (M + 1) = f M + (f (M + 1) - f M) := by
      have := hf (Nat.le_add_right M 1); omega
    conv_lhs => rw [h1]
    rw [sum_motionBox_split]

/-! #### parts of an interval -/

/-- the starting offset of the `j`-th of `M` nearly equal consecutive parts of an interval of length `ℓ` -/
def partStart (ℓ M j : ℕ) : ℕ := j * ℓ / M

theorem partStart_zero (ℓ M : ℕ) : partStart ℓ M 0 = 0 := by simp [partStart]

theorem partStart_self (ℓ : ℕ) {M : ℕ} (hM : 0 < M) : partStart ℓ M M = ℓ := by
  simp [partStart, hM]

theorem partStart_mono (ℓ M : ℕ) : Monotone (partStart ℓ M) := fun _ _ h =>
  Nat.div_le_div_right (Nat.mul_le_mul_right ℓ h)

theorem partLen_bounds (ℓ : ℕ) {M : ℕ} (hM : 0 < M) (j : ℕ) :
    ℓ < M * (partStart ℓ M (j + 1) - partStart ℓ M j + 1) ∧
      M * (partStart ℓ M (j + 1) - partStart ℓ M j) < ℓ + M := by
  have hmono := partStart_mono ℓ M (Nat.le_succ j)
  obtain ⟨k, hk⟩ : ∃ k, partStart ℓ M (j + 1) = partStart ℓ M j + k := ⟨_, (Nat.add_sub_cancel' hmono).symm⟩
  have hA := Nat.div_add_mod (j * ℓ) M
  have hB := Nat.div_add_mod ((j + 1) * ℓ) M
  have hA' := Nat.mod_lt (j * ℓ) hM
  have hB' := Nat.mod_lt ((j + 1) * ℓ) hM
  have hAB : (j + 1) * ℓ = j * ℓ + ℓ := by ring
  unfold partStart at hk ⊢
  rw [hk, Nat.add_sub_cancel_left]
  rw [hk] at hB
  rw [hAB] at hB hB'
  rw [Nat.mul_add] at hB
  rw [Nat.mul_add, Nat.mul_one]
  constructor <;> omega

end W62A

end MultilinearJumps.Nilseq

end
