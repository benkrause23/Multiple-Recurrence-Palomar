module

public import MultipleRecurrence.Paper.AvoidTupleAux
public import MultipleRecurrence.Paper.AvoidTupleBase
public import MultipleRecurrence.Paper.AvoidBlockBasic
public import MultipleRecurrence.Paper.AvoidBlockEta
public import MultipleRecurrence.Paper.AvoidBlockLabel
public import MultipleRecurrence.Paper.AvoidTruncation

/-! # Lemma `avoid`: block bookkeeping for the same-block mass

Block indices, the mass of the entries of a block, and the one-label comparison in the form
needed by `propagate_with_errors`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

theorem blk_le (blk : ℕ → ℕ) (L0 : ℕ) (h0 : blk 0 = 0)
    (hstep : ∀ k < L0, blk k ≤ blk (k + 1) ∧ blk (k + 1) ≤ blk k + 1) :
    ∀ k ≤ L0, blk k ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp [h0]
  | succ k ih =>
    intro hk
    have := (hstep k (by omega)).2
    have := ih (by omega)
    omega

theorem host_card_mono (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ M₁ : ℕ) (hM₁ : 0 < M₁)
    (hdvd : M₀ ∣ M₁) (a : Fin X.L.length) :
    (subdivisionHost X.A X.L M₁ X.L[a]).card ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card :=
  Finset.card_le_card (subdivisionHost_subset_of_dvd b C₀ X.A X.isDyadicRoot X.L X.hL hM₁ hdvd _
    (X.mem_L a))

theorem etaB_nonneg (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ) (B : Finset ℤ) (k : ℕ) :
    0 ≤ X.etaB M₀ B k := by
  classical
  unfold AvoidCtx.etaB
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun a _ => ?_)
  split_ifs
  · exact (AvoidLoss.weight_pos X a).le
  · exact le_rfl

/-- the entries of a block have total weight at most the size of the block. -/
theorem block_weight_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L)
    (hlen : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B → X.L[a].len ≤ B.card) :
    (B.card : ℝ)⁻¹ * ∑ a : Fin X.L.length,
        (if subdivisionHost X.A X.L M₀ X.L[a] = B then X.L[a].weight else 0) ≤ 1 := by
  have hsum := etaB_sum_le X M₀ B (AvoidBlock.occ_mem_grid X hB) (Finset.range (X.e + 1))
  have h1 : ∀ k, X.etaB M₀ B k = (B.card : ℝ)⁻¹ * ∑ a : Fin X.L.length,
      (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then
        X.L[a].weight else 0) := by
    intro k
    unfold AvoidCtx.etaB
    congr 1
  simp only [h1] at hsum
  refine le_trans (le_of_eq ?_) hsum
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_eq_mul_left_iff.2 (Or.inl ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hh : subdivisionHost X.A X.L M₀ X.L[a] = B
  · have hk : Nat.log 2 X.L[a].len ∈ Finset.range (X.e + 1) := by
      rw [Finset.mem_range]
      have h1 : Nat.log 2 X.L[a].len ≤ Nat.log 2 (2 ^ X.e) :=
        Nat.log_mono_right ((hlen a hh).trans (card_host_le X B hB))
      rw [Nat.log_pow (by norm_num)] at h1
      omega
    simp only [hh, true_and, ite_true]
    rw [Finset.sum_ite_eq]
    simp only [hk, ite_true]
  · simp only [hh, false_and, ite_false, Finset.sum_const_zero]

end AvoidTuple

end MultilinearJumps

end
