module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Choosing the number of batches
An explicit polynomial choice of the number `J` of batches making the union bound
`m L P₀^t (1 + 2 L J P₀)^(3 r₀) 4^(-J) < 1/4` hold. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace BatchCount

lemma pow_le_two_pow_mul (x k : ℕ) : x ^ k ≤ 2 ^ (x * k) :=
  calc x ^ k ≤ (2 ^ x) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
    _ = 2 ^ (x * k) := by rw [← pow_mul]

lemma exponent_lt (a b X : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hX : 3 ≤ X) :
    2 + (b + 1 + 6 * a) * X + 6 * a * (100 * a * X) + 3 * a * b <
      2 * ((100 * a * X) ^ 2 * b) := by
  have hXX : 1 ≤ X * X := by nlinarith
  have hW : 1 ≤ a * a * b * (X * X) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero
      (Nat.mul_ne_zero (by omega) (by omega)) (by omega)) (by omega))
  have e1 : b + 1 + 6 * a ≤ 8 * (a * b) := by nlinarith
  have t2 : (b + 1 + 6 * a) * X ≤ 8 * (a * a * b * (X * X)) :=
    calc (b + 1 + 6 * a) * X ≤ (8 * (a * b)) * X := Nat.mul_le_mul_right _ e1
      _ ≤ (8 * (a * b)) * (a * X * X) := by
          apply Nat.mul_le_mul_left
          nlinarith
      _ = 8 * (a * a * b * (X * X)) := by ring
  have hXb : X ≤ b * (X * X) := by nlinarith
  have t3 : 6 * a * (100 * a * X) ≤ 600 * (a * a * b * (X * X)) :=
    calc 6 * a * (100 * a * X) = 600 * (a * a * X) := by ring
      _ ≤ 600 * (a * a * (b * (X * X))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXb)
      _ = 600 * (a * a * b * (X * X)) := by ring
  have t4 : 3 * a * b ≤ 3 * (a * a * b * (X * X)) := by
    have : a * b ≤ a * a * b * (X * X) := by
      calc a * b = a * b * 1 := by ring
        _ ≤ (a * b) * (a * (X * X)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = a * a * b * (X * X) := by ring
    linarith
  have e : 2 * ((100 * a * X) ^ 2 * b) = 20000 * (a * a * b * (X * X)) := by ring
  rw [e]
  linarith

lemma key {m L P t r : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hP : 1 ≤ P) (hr : r ≤ m) :
    4 * (m * L * P ^ t * (1 + 2 * L * ((100 * (r + 1) * (m + L + P)) ^ 2 * (t + 1)) * P) ^ (3 * r))
      < 4 ^ ((100 * (r + 1) * (m + L + P)) ^ 2 * (t + 1)) := by
  have _ := hr
  obtain ⟨a, ha⟩ : ∃ a, a = r + 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = t + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = m + L + P := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 100 * a * X := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = s ^ 2 * b := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hX, ← hs, ← hJ]
  have hX3 : 3 ≤ X := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hs1 : 1 ≤ s := by rw [hs]; nlinarith
  have hJ1 : 1 ≤ J := by rw [hJ]; nlinarith
  have hmX : m ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hPX : P ≤ X := by omega
  have h1 : m * L * P ^ t ≤ X ^ (t + 2) := by
    calc m * L * P ^ t ≤ X * X * X ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul hmX hLX) (Nat.pow_le_pow_left hPX t)
      _ = X ^ (t + 2) := by ring
  have h2 : 1 + 2 * L * J * P ≤ J * X ^ 2 := by
    have hLP : 1 ≤ L * P := Nat.mul_le_mul hL hP
    have : 1 + 2 * (L * P) ≤ X ^ 2 := by
      have : (L + P) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc 1 + 2 * L * J * P = 1 + J * (2 * (L * P)) := by ring
      _ ≤ J * 1 + J * (2 * (L * P)) := by omega
      _ = J * (1 + 2 * (L * P)) := by ring
      _ ≤ J * X ^ 2 := Nat.mul_le_mul_left _ this
  have h3 : (1 + 2 * L * J * P) ^ (3 * r) ≤ J ^ (3 * r) * X ^ (6 * r) :=
    calc (1 + 2 * L * J * P) ^ (3 * r) ≤ (J * X ^ 2) ^ (3 * r) :=
          Nat.pow_le_pow_left h2 _
      _ = J ^ (3 * r) * X ^ (6 * r) := by rw [mul_pow, ← pow_mul]; ring_nf
  have h4 : J ^ (3 * r) = s ^ (6 * r) * b ^ (3 * r) := by
    rw [hJ, mul_pow, ← pow_mul]; ring_nf
  have h5 : m * L * P ^ t * (1 + 2 * L * J * P) ^ (3 * r) ≤
      X ^ (t + 2 + 6 * r) * (s ^ (6 * r) * b ^ (3 * r)) := by
    calc _ ≤ X ^ (t + 2) * (J ^ (3 * r) * X ^ (6 * r)) := Nat.mul_le_mul h1 h3
      _ = X ^ (t + 2 + 6 * r) * J ^ (3 * r) := by rw [pow_add]; ring
      _ = _ := by rw [h4]
  have h6 : X ^ (t + 2 + 6 * r) * (s ^ (6 * r) * b ^ (3 * r)) ≤
      2 ^ ((b + 1 + 6 * a) * X) * (2 ^ (6 * a * s) * 2 ^ (3 * a * b)) := by
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · refine (pow_le_two_pow_mul X _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [mul_comm]; apply Nat.mul_le_mul_right; omega
    · refine (pow_le_two_pow_mul s _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [mul_comm s]; apply Nat.mul_le_mul_right; omega
    · refine (pow_le_two_pow_mul b _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [mul_comm b]; nlinarith
  have h7 := exponent_lt a b X ha1 hb1 hX3
  rw [← hs, ← hJ] at h7
  calc 4 * (m * L * P ^ t * (1 + 2 * L * J * P) ^ (3 * r))
      ≤ 2 ^ 2 * (2 ^ ((b + 1 + 6 * a) * X) * (2 ^ (6 * a * s) * 2 ^ (3 * a * b))) :=
        by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.mul_le_mul_left _ (h5.trans h6)
    _ = 2 ^ (2 + (b + 1 + 6 * a) * X + 6 * a * s + 3 * a * b) := by
        simp only [pow_add]; ring
    _ < 2 ^ (2 * J) := Nat.pow_lt_pow_right (by norm_num) h7
    _ = 4 ^ J := by rw [pow_mul]; norm_num

end BatchCount

theorem exists_batch_count {m L P₀ t r₀ : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hP : 1 ≤ P₀)
    (hr : r₀ ≤ m) :
    ∃ J : ℕ, 1 ≤ J ∧
      (J : ℝ) ≤ 10 ^ 4 * ((r₀ : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) * ((m : ℝ) + L + P₀) ^ 2 ∧
      (m : ℝ) * L * (P₀ : ℝ) ^ t * (1 + 2 * (L : ℝ) * J * P₀) ^ (3 * r₀) * (1 / 4 : ℝ) ^ J <
        1 / 4 := by
  refine ⟨(100 * (r₀ + 1) * (m + L + P₀)) ^ 2 * (t + 1), ?_, ?_, ?_⟩
  · have : 1 ≤ 100 * (r₀ + 1) * (m + L + P₀) := by nlinarith
    nlinarith
  · push_cast
    apply le_of_eq
    ring
  · have hk := BatchCount.key (t := t) hm hL hP hr
    generalize (100 * (r₀ + 1) * (m + L + P₀)) ^ 2 * (t + 1) = J at hk ⊢
    have hk' : (4 : ℝ) * ((m : ℝ) * L * (P₀ : ℝ) ^ t *
        (1 + 2 * (L : ℝ) * J * P₀) ^ (3 * r₀)) < 4 ^ J := by exact_mod_cast hk
    have h4 : (0 : ℝ) < 4 ^ J := by positivity
    rw [one_div_pow, mul_one_div, div_lt_iff₀ h4]
    linarith

end MultilinearJumps

end
