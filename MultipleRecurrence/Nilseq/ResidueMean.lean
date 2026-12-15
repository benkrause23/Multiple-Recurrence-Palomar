module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import MultipleRecurrence.Nilseq.ResidueCount

/-! # Property N4 layer: means over parts and residues

Averaging lemmas for `motion_residue_mode`: a box mean is the weighted average of the means over the
parts of the first side, and of the means over the residue classes. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

namespace W62A

section Residue

variable {r : ℕ} [NeZero r]

theorem expect_eq_sum_wt (s : Finset (Var → ℤ)) (h : (Var → ℤ) → ℂ) :
    𝔼 v ∈ s, h v = ∑ ω : Var → ZMod r,
      (((s.filter (fun v => resOf r v = ω)).card : ℂ) / (s.card : ℂ)) *
        𝔼 v ∈ s.filter (fun v => resOf r v = ω), h v := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hc : (s.card : ℂ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    have h1 : ∀ ω : Var → ZMod r, (((s.filter (fun v => resOf r v = ω)).card : ℂ) / (s.card : ℂ)) *
        𝔼 v ∈ s.filter (fun v => resOf r v = ω), h v =
        (∑ v ∈ s.filter (fun v => resOf r v = ω), h v) / (s.card : ℂ) := by
      intro ω
      rw [← Finset.card_smul_expect, nsmul_eq_mul]
      ring
    simp_rw [h1]
    rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to (g := fun v => resOf r v)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.expect_eq_sum_div_card]

theorem exists_residue_diff (a : ℤ) (ℓ : ℕ) (N : Fin 2 → Fin 2 → ℕ) (hℓ : 0 < ℓ) {T₀ : ℕ}
    (hT : 0 < T₀) (hN : ∀ b i, T₀ ≤ N b i) (h : (Var → ℤ) → ℂ) (hh : ∀ v, ‖h v‖ ≤ 1) :
    ∃ ω : Var → ZMod r,
      ‖(𝔼 v ∈ motionBox a ℓ (N 0), h v) - 𝔼 v ∈ motionBox a ℓ (N 1), h v‖ - 4 * r / T₀ ≤
        ‖(𝔼 v ∈ (motionBox a ℓ (N 0)).filter (fun v => resOf r v = ω), h v) -
          𝔼 v ∈ (motionBox a ℓ (N 1)).filter (fun v => resOf r v = ω), h v‖ := by
  have hNpos : ∀ b i, 0 < N b i := fun b i => lt_of_lt_of_le hT (hN b i)
  have hpos : ∀ b, 0 < ℓ * N b 0 * N b 1 := fun b =>
    Nat.mul_pos (Nat.mul_pos hℓ (hNpos b 0)) (hNpos b 1)
  set m : Fin 2 → (Var → ZMod r) → ℂ := fun b ω =>
    𝔼 v ∈ (motionBox a ℓ (N b)).filter (fun v => resOf r v = ω), h v with hm
  set w : Fin 2 → (Var → ZMod r) → ℝ := fun b ω => wt r a ℓ (N b) ω with hw
  have hE : ∀ b, 𝔼 v ∈ motionBox a ℓ (N b), h v = ∑ ω, (w b ω : ℂ) * m b ω := by
    intro b
    rw [expect_eq_sum_wt (r := r)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hw, hm, wt]
    push_cast
    rfl
  have hm1 : ∀ ω, ‖m 1 ω‖ ≤ 1 := fun ω =>
    norm_expect_le_of_forall _ _ zero_le_one fun v _ => hh v
  have hdec : (𝔼 v ∈ motionBox a ℓ (N 0), h v) - 𝔼 v ∈ motionBox a ℓ (N 1), h v =
      ∑ ω, (w 0 ω : ℂ) * (m 0 ω - m 1 ω) + ∑ ω, ((w 0 ω - w 1 ω : ℝ) : ℂ) * m 1 ω := by
    rw [hE 0, hE 1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    ring
  have herr : ‖∑ ω, ((w 0 ω - w 1 ω : ℝ) : ℂ) * m 1 ω‖ ≤ 4 * r / T₀ := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun ω _ => ?_) (sum_abs_wt_diff a ℓ N hℓ hT hN)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |w 0 ω - w 1 ω| * ‖m 1 ω‖ ≤ |w 0 ω - w 1 ω| * 1 :=
          mul_le_mul_of_nonneg_left (hm1 ω) (abs_nonneg _)
      _ = _ := mul_one _
  have hmain : ‖(𝔼 v ∈ motionBox a ℓ (N 0), h v) - 𝔼 v ∈ motionBox a ℓ (N 1), h v‖ - 4 * r / T₀ ≤
      ‖∑ ω, (w 0 ω : ℂ) * (m 0 ω - m 1 ω)‖ := by
    rw [hdec]
    have := norm_add_le (∑ ω, (w 0 ω : ℂ) * (m 0 ω - m 1 ω))
      (∑ ω, ((w 0 ω - w 1 ω : ℝ) : ℂ) * m 1 ω)
    have h2 := norm_sub_le_norm_add (∑ ω, (w 0 ω : ℂ) * (m 0 ω - m 1 ω))
      (∑ ω, ((w 0 ω - w 1 ω : ℝ) : ℂ) * m 1 ω)
    linarith
  obtain ⟨ω, -, hω⟩ := exists_pos_weight_le_norm (w 0) (fun ω => wt_nonneg a ℓ (N 0) ω)
    (sum_wt a ℓ (N 0) (hpos 0)) (fun ω => m 0 ω - m 1 ω) hmain
  exact ⟨ω, hω⟩

end Residue

section Parts

theorem exists_part_diff (a₀ : ℤ) (ℓ₀ M : ℕ) (hM : 0 < M) (hℓ : 0 < ℓ₀)
    (N : Fin 2 → Fin 2 → ℕ) (hN : ∀ b i, 0 < N b i) (h : (Var → ℤ) → ℂ) {ε : ℝ}
    (hε : ε ≤ ‖(𝔼 v ∈ motionBox a₀ ℓ₀ (N 0), h v) - 𝔼 v ∈ motionBox a₀ ℓ₀ (N 1), h v‖) :
    ∃ j < M, 0 < partStart ℓ₀ M (j + 1) - partStart ℓ₀ M j ∧
      ε ≤ ‖(𝔼 v ∈ motionBox (a₀ + (partStart ℓ₀ M j : ℕ))
            (partStart ℓ₀ M (j + 1) - partStart ℓ₀ M j) (N 0), h v) -
          𝔼 v ∈ motionBox (a₀ + (partStart ℓ₀ M j : ℕ))
            (partStart ℓ₀ M (j + 1) - partStart ℓ₀ M j) (N 1), h v‖ := by
  set f := partStart ℓ₀ M with hf
  have hmono : Monotone f := partStart_mono ℓ₀ M
  have hfM : f M = ℓ₀ := partStart_self ℓ₀ hM
  have hf0 : f 0 = 0 := partStart_zero ℓ₀ M
  set ℓ' : ℕ → ℕ := fun j => f (j + 1) - f j with hℓ'
  set m : Fin 2 → ℕ → ℂ := fun b j => 𝔼 v ∈ motionBox (a₀ + (f j : ℕ)) (ℓ' j) (N b), h v with hm
  have hℓ0 : (0 : ℝ) < ℓ₀ := by exact_mod_cast hℓ
  have hE : ∀ b, 𝔼 v ∈ motionBox a₀ ℓ₀ (N b), h v =
      ∑ j ∈ Finset.range M, (((ℓ' j : ℝ) / ℓ₀ : ℝ) : ℂ) * m b j := by
    intro b
    have hs := sum_motionBox_parts a₀ f hmono hf0 (N b) h M
    rw [hfM] at hs
    rw [Finset.expect_eq_sum_div_card, hs, card_motionBox, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ∑ v ∈ motionBox (a₀ + (f j : ℕ)) (ℓ' j) (N b), h v =
        ((ℓ' j * N b 0 * N b 1 : ℕ) : ℂ) * m b j := by
      rw [← card_motionBox, ← Finset.card_smul_expect, nsmul_eq_mul]
    rw [hj]
    have h1 : ((N b 0 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hN b 0).ne'
    have h2 : ((N b 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hN b 1).ne'
    have h3 : ((ℓ₀ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    push_cast
    field_simp
  have hsum : ∑ j ∈ Finset.range M, (ℓ' j : ℝ) / ℓ₀ = 1 := by
    rw [← Finset.sum_div]
    have : ∑ j ∈ Finset.range M, ℓ' j = ℓ₀ := by
      rw [hℓ', Finset.sum_range_tsub hmono, hfM, hf0, Nat.sub_zero]
    rw [show (∑ j ∈ Finset.range M, (ℓ' j : ℝ)) = ((∑ j ∈ Finset.range M, ℓ' j : ℕ) : ℝ) from
      (Nat.cast_sum _ _).symm, this]
    exact div_self hℓ0.ne'
  have hd : (𝔼 v ∈ motionBox a₀ ℓ₀ (N 0), h v) - 𝔼 v ∈ motionBox a₀ ℓ₀ (N 1), h v =
      ∑ j : Fin M, (((ℓ' j : ℝ) / ℓ₀ : ℝ) : ℂ) * (m 0 j - m 1 j) := by
    rw [hE 0, hE 1, Fin.sum_univ_eq_sum_range (fun j => (((ℓ' j : ℝ) / ℓ₀ : ℝ) : ℂ) *
      (m 0 j - m 1 j)) M, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  obtain ⟨j, hjpos, hj⟩ := exists_pos_weight_le_norm (ε := ε) (fun j : Fin M => (ℓ' j : ℝ) / ℓ₀)
    (fun j => by positivity)
    (by rw [Fin.sum_univ_eq_sum_range (fun j => (ℓ' j : ℝ) / ℓ₀) M]; exact hsum)
    (fun j => m 0 j - m 1 j) (by rw [← hd]; exact hε)
  refine ⟨j, j.2, ?_, hj⟩
  have : (0 : ℝ) < ℓ' j := by
    by_contra hc
    have : (ℓ' j : ℝ) = 0 := le_antisymm (not_lt.mp hc) (by positivity)
    rw [this] at hjpos
    simp at hjpos
  exact_mod_cast this

end Parts

end W62A

end MultilinearJumps.Nilseq

end
