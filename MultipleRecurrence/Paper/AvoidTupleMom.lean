module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.ZMod.Basic
public import MultipleRecurrence.Paper.AvoidTupleBound

/-! # Lemma `avoid`: moments, the label probabilities and the truncated labels

The `4m`-th moment on a good block bounds the mean of `H_j`, the probability `μ_j` completing
`muB`, the moment hypothesis of `label_truncation` for the cycle copies, and the pointwise
comparison of the truncated and the untruncated product means. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

/-- a probability dominating a sub-probability after scaling. -/
theorem exists_prob {Ω : Type} [Fintype Ω] [Nonempty Ω] (w : Ω → ℝ) (hw : ∀ u, 0 ≤ w u)
    (Kc : ℝ) (hK : 0 < Kc) (hs : ∑ u, w u ≤ Kc) :
    ∃ μ : Ω → ℝ, (∀ u, 0 ≤ μ u) ∧ ∑ u, μ u = 1 ∧ ∀ u, w u / Kc ≤ μ u := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty Ω›
  have hs1 : (∑ u, w u) / Kc ≤ 1 := by rwa [div_le_one hK]
  refine ⟨fun u => w u / Kc + if u = u₀ then 1 - (∑ u, w u) / Kc else 0, fun u => ?_, ?_,
    fun u => ?_⟩
  · have := div_nonneg (hw u) hK.le
    dsimp only
    split_ifs <;> linarith
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u₀, ← Finset.sum_div]
    simp
  · dsimp only
    split_ifs <;> linarith

/-- the mean of `H_j` over the enlarged block, from the `4m`-th moment. -/
theorem mean_le_of_moment (S N : ℕ) (hS : 0 < S) (N' : ℝ) (hN : (N : ℝ) = N' * S) (hN1 : 1 ≤ N')
    (T : Finset ℤ) (hT : T.card = N) (H : ℤ → ℝ) (hH : ∀ y, 0 ≤ H y) (p : ℕ) (hp : 1 ≤ p)
    (A₁ : ℝ) (hA₁ : 0 ≤ A₁)
    (hmom : (S : ℝ)⁻¹ * ∑ y ∈ T, H y ^ p ≤ A₁ ^ p) :
    (S : ℝ)⁻¹ * ∑ y ∈ T, H y ≤ N' * A₁ := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have h1 := pow_sum_div_card_le_sum_pow (s := T) (f := H) (fun y _ => hH y) n
  have hcard : (T.card : ℝ) = N' * S := by rw [hT]; exact hN
  rw [hcard] at h1
  have hsum0 : 0 ≤ ∑ y ∈ T, H y := Finset.sum_nonneg fun y _ => hH y
  have h2 : ∑ y ∈ T, H y ^ (n + 1) ≤ S * A₁ ^ (n + 1) := by
    have := mul_le_mul_of_nonneg_left hmom hSR.le
    rwa [← mul_assoc, mul_inv_cancel₀ hSR.ne', one_mul] at this
  have hNpos : 0 < N' * S := by positivity
  have h3 : (∑ y ∈ T, H y) ^ (n + 1) ≤ (N' * S) ^ n * (S * A₁ ^ (n + 1)) := by
    have := h1.trans h2
    rw [div_le_iff₀ (pow_pos hNpos n)] at this
    linarith
  have h4 : (N' * S) ^ n * (S * A₁ ^ (n + 1)) ≤ (N' * S * A₁) ^ (n + 1) := by
    have : (N' * S * A₁) ^ (n + 1) = (N' * S) ^ n * (N' * S) * A₁ ^ (n + 1) := by ring
    rw [this]
    have h5 : S ≤ N' * S := by nlinarith
    have h6 : 0 ≤ (N' * S) ^ n := by positivity
    have h7 : 0 ≤ A₁ ^ (n + 1) := by positivity
    calc (N' * S) ^ n * (S * A₁ ^ (n + 1)) = ((N' * S) ^ n * S) * A₁ ^ (n + 1) := by ring
      _ ≤ ((N' * S) ^ n * (N' * S)) * A₁ ^ (n + 1) := by gcongr
  have h8 := h3.trans h4
  have h9 : ∑ y ∈ T, H y ≤ N' * S * A₁ :=
    le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (by positivity) h8
  rw [inv_mul_le_iff₀ hSR]
  calc ∑ y ∈ T, H y ≤ N' * S * A₁ := h9
    _ = S * (N' * A₁) := by ring

theorem cycleCopy_sum {Ω : Type} [Fintype Ω] (B' : Finset ℤ) (n₀ : ℕ) (f : Ω → ℤ → ℝ)
    (y : ZMod n₀) :
    ∑ u, cycleCopy B' n₀ (f u) y = cycleCopy B' n₀ (fun z => ∑ u, f u z) y := by
  unfold cycleCopy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

theorem cycleCopy_nonneg (B' : Finset ℤ) (n₀ : ℕ) (f : ℤ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (y : ZMod n₀) : 0 ≤ cycleCopy B' n₀ f y :=
  Finset.sum_nonneg fun z _ => by split_ifs <;> simp [hf z]

theorem cycleCopy_pow_sum (B' : Finset ℤ) (n₀ : ℕ) [NeZero n₀]
    (hinj : Set.InjOn (fun z : ℤ => (z : ZMod n₀)) B') (f : ℤ → ℝ) (p : ℕ) (hp : 1 ≤ p) :
    ∑ y : ZMod n₀, (cycleCopy B' n₀ f y) ^ p = ∑ z ∈ B', f z ^ p := by
  classical
  have h1 : ∀ y : ZMod n₀, (cycleCopy B' n₀ f y) ^ p =
      ∑ z ∈ B', if ((z : ℤ) : ZMod n₀) = y then f z ^ p else 0 := by
    intro y
    by_cases hy : ∃ z ∈ B', ((z : ℤ) : ZMod n₀) = y
    · obtain ⟨z, hz, rfl⟩ := hy
      have e1 : cycleCopy B' n₀ f ((z : ℤ) : ZMod n₀) = f z := by
        unfold cycleCopy
        rw [Finset.sum_eq_single z]
        · simp
        · intro z' hz' hne
          exact ite_eq_right_iff.2 fun heq => absurd (hinj hz' hz heq) hne
        · intro hz'; exact absurd hz hz'
      rw [e1, Finset.sum_eq_single z]
      · simp
      · intro z' hz' hne
        exact ite_eq_right_iff.2 fun heq => absurd (hinj hz' hz heq) hne
      · intro hz'; exact absurd hz hz'
    · push Not at hy
      have e1 : cycleCopy B' n₀ f y = 0 := by
        unfold cycleCopy
        exact Finset.sum_eq_zero fun z hz => ite_eq_right_iff.2 fun heq => absurd heq (hy z hz)
      rw [e1, zero_pow (by omega)]
      exact (Finset.sum_eq_zero fun z hz => ite_eq_right_iff.2
        fun heq => absurd heq (hy z hz)).symm
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp

end AvoidTuple

end MultilinearJumps

end
