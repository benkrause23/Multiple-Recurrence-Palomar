module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # The tolerances of Step 1 of the proof of Lemma 4.1 (`oneincrease`)
The tolerances `a_i`, step sizes `λ_i`, update limits `T_i` and size bounds `B_i`, their
positivity, the polynomial bound on the prefix products, and the three identities used by the
proof. Graph node `oneincrease#tolerances`. -/

@[expose] public section

namespace MultilinearJumps

/-- Prefix products `∏_{j<i} B_j` of the size bounds of Step 1 (`tolPB m C₀ a₀ i`), defined by the
source recursion: with `P = ∏_{j<i} B_j`, slot `i+1` (1-indexed) has `a = a₀/(m P)`, `λ = a/C₀²`,
`T = ⌈m C₀²/(a₀ a²)⌉` and `B = 1 + T λ C₀`. -/
noncomputable def tolPB (m : ℕ) (C₀ a₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 =>
    tolPB m C₀ a₀ i *
      (1 + (⌈m * C₀ ^ 2 / (a₀ * (a₀ / (m * tolPB m C₀ a₀ i)) ^ 2)⌉₊ : ℝ) *
        ((a₀ / (m * tolPB m C₀ a₀ i)) / C₀ ^ 2) * C₀)

/-- The tolerance `a_i` of slot `i` (1-indexed), `a_i = a₀/(m ∏_{j<i} B_j)`. -/
noncomputable def tolA (m : ℕ) (C₀ a₀ : ℝ) (i : ℕ) : ℝ := a₀ / (m * tolPB m C₀ a₀ (i - 1))

/-- The step size `λ_i = a_i/C₀²`. -/
noncomputable def tolLam (m : ℕ) (C₀ a₀ : ℝ) (i : ℕ) : ℝ := tolA m C₀ a₀ i / C₀ ^ 2

/-- The update limit `T_i = ⌈m C₀²/(a₀ a_i²)⌉`. -/
noncomputable def tolT (m : ℕ) (C₀ a₀ : ℝ) (i : ℕ) : ℕ := ⌈m * C₀ ^ 2 / (a₀ * tolA m C₀ a₀ i ^ 2)⌉₊

/-- The size bound `B_i = 1 + T_i λ_i C₀`. -/
noncomputable def tolB (m : ℕ) (C₀ a₀ : ℝ) (i : ℕ) : ℝ := 1 + tolT m C₀ a₀ i * tolLam m C₀ a₀ i * C₀

theorem tolPB_succ (m : ℕ) (C₀ a₀ : ℝ) (i : ℕ) :
    tolPB m C₀ a₀ (i + 1) = tolPB m C₀ a₀ i * tolB m C₀ a₀ (i + 1) := by
  simp [tolPB, tolB, tolT, tolLam, tolA]

namespace Tolerances

/-- One step of the recursion: the size factor is at least one and at most `X * P`. -/
private lemma step_bound {m : ℕ} (hm : 1 ≤ m) {C₀ a₀ : ℝ} (hC₀ : 1 ≤ C₀) (ha₀ : 0 < a₀)
    (ha₀1 : a₀ ≤ 1) {P : ℝ} (hP : 1 ≤ P) :
    1 ≤ 1 + (⌈m * C₀ ^ 2 / (a₀ * (a₀ / (m * P)) ^ 2)⌉₊ : ℝ) * ((a₀ / (m * P)) / C₀ ^ 2) * C₀ ∧
    1 + (⌈m * C₀ ^ 2 / (a₀ * (a₀ / (m * P)) ^ 2)⌉₊ : ℝ) * ((a₀ / (m * P)) / C₀ ^ 2) * C₀ ≤
      3 * m ^ 2 * C₀ / a₀ ^ 2 * P := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC : 0 < C₀ := by linarith
  have hmP : 1 ≤ (m : ℝ) * P := by nlinarith
  have hmP0 : 0 < (m : ℝ) * P := by linarith
  set a : ℝ := a₀ / (m * P) with ha
  have ha0 : 0 < a := div_pos ha₀ hmP0
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hmP0]; linarith
  have hnn : 0 ≤ (⌈m * C₀ ^ 2 / (a₀ * a ^ 2)⌉₊ : ℝ) * (a / C₀ ^ 2) * C₀ := by positivity
  refine ⟨by linarith, ?_⟩
  have hT : (⌈m * C₀ ^ 2 / (a₀ * a ^ 2)⌉₊ : ℝ) ≤ m * C₀ ^ 2 / (a₀ * a ^ 2) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hfac : 0 ≤ a / C₀ ^ 2 * C₀ := by positivity
  have h1 : (⌈m * C₀ ^ 2 / (a₀ * a ^ 2)⌉₊ : ℝ) * (a / C₀ ^ 2) * C₀ ≤
      (m * C₀ ^ 2 / (a₀ * a ^ 2) + 1) * (a / C₀ ^ 2) * C₀ := by
    have := mul_le_mul_of_nonneg_right hT hfac
    calc _ = (⌈m * C₀ ^ 2 / (a₀ * a ^ 2)⌉₊ : ℝ) * (a / C₀ ^ 2 * C₀) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h2 : (m * C₀ ^ 2 / (a₀ * a ^ 2) + 1) * (a / C₀ ^ 2) * C₀ =
      m ^ 2 * C₀ * P / a₀ ^ 2 + a / C₀ := by
    rw [ha]
    have : (m : ℝ) ≠ 0 := by positivity
    have : P ≠ 0 := by positivity
    field_simp
  have h3 : a / C₀ ≤ 1 := by
    rw [div_le_one hC]; linarith
  have h4 : 1 ≤ m ^ 2 * C₀ * P / a₀ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (m : ℝ) ^ 2 * C₀ * P ≥ 1 := by nlinarith [mul_pos hC hmP0]
    nlinarith
  have h5 : 3 * (m : ℝ) ^ 2 * C₀ / a₀ ^ 2 * P = 3 * (m ^ 2 * C₀ * P / a₀ ^ 2) := by ring
  rw [h5]
  linarith

/-- The recursion for the prefix products, in terms of the step factor. -/
private lemma tolPB_bound {m : ℕ} (hm : 1 ≤ m) {C₀ a₀ : ℝ} (hC₀ : 1 ≤ C₀) (ha₀ : 0 < a₀)
    (ha₀1 : a₀ ≤ 1) (i : ℕ) :
    1 ≤ tolPB m C₀ a₀ i ∧ tolPB m C₀ a₀ i ≤ (3 * m ^ 2 * C₀ / a₀ ^ 2) ^ (2 ^ i - 1) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hX : 1 ≤ 3 * (m : ℝ) ^ 2 * C₀ / a₀ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ m ^ 2 := by nlinarith
    nlinarith [pow_le_one₀ ha₀.le ha₀1 (n := 2)]
  induction i with
  | zero => simp [tolPB]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨s1, s2⟩ := step_bound hm hC₀ ha₀ ha₀1 h1
    have hdef : tolPB m C₀ a₀ (i + 1) = tolPB m C₀ a₀ i *
        (1 + (⌈m * C₀ ^ 2 / (a₀ * (a₀ / (m * tolPB m C₀ a₀ i)) ^ 2)⌉₊ : ℝ) *
          ((a₀ / (m * tolPB m C₀ a₀ i)) / C₀ ^ 2) * C₀) := rfl
    rw [hdef]
    set X := 3 * (m : ℝ) ^ 2 * C₀ / a₀ ^ 2 with hXdef
    set P := tolPB m C₀ a₀ i
    set F := 1 + (⌈m * C₀ ^ 2 / (a₀ * (a₀ / (m * P)) ^ 2)⌉₊ : ℝ) *
          ((a₀ / (m * P)) / C₀ ^ 2) * C₀
    refine ⟨by nlinarith, ?_⟩
    have hk : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hexp : 2 ^ (i + 1) - 1 = 1 + 2 * (2 ^ i - 1) := by
      rw [pow_succ]; omega
    rw [hexp, pow_add, pow_mul', pow_one]
    have hP2 : P ^ 2 ≤ (X ^ (2 ^ i - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    calc P * F ≤ P * (X * P) := by gcongr
      _ = X * P ^ 2 := by ring
      _ ≤ X * (X ^ (2 ^ i - 1)) ^ 2 := by gcongr

end Tolerances

theorem tolerances_spec {m : ℕ} (hm : 1 ≤ m) {C₀ a₀ : ℝ} (hC₀ : 1 ≤ C₀) (ha₀ : 0 < a₀)
    (ha₀1 : a₀ ≤ 1) :
    (∀ i, 1 ≤ tolPB m C₀ a₀ i ∧
      tolPB m C₀ a₀ i ≤ (3 * m ^ 2 * C₀ / a₀ ^ 2) ^ (2 ^ i - 1)) ∧
    (∀ i, 1 ≤ i → 0 < tolA m C₀ a₀ i ∧ tolA m C₀ a₀ i ≤ a₀ / m ∧ 1 ≤ tolB m C₀ a₀ i) ∧
    (∀ i, 1 ≤ i → 2 * tolLam m C₀ a₀ i * tolA m C₀ a₀ i - tolLam m C₀ a₀ i ^ 2 * C₀ ^ 2 =
      tolA m C₀ a₀ i ^ 2 / C₀ ^ 2) ∧
    (∑ i ∈ Finset.Icc 1 m, C₀ ^ 2 / tolA m C₀ a₀ i ^ 2 / tolT m C₀ a₀ i ≤ a₀) ∧
    (∑ i ∈ Finset.Icc 1 m, tolA m C₀ a₀ i * tolPB m C₀ a₀ (i - 1) = a₀) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC : 0 < C₀ := by linarith
  have hPB := fun i => Tolerances.tolPB_bound hm hC₀ ha₀ ha₀1 i
  have hApos : ∀ i, 0 < tolA m C₀ a₀ i := fun i => by
    have := (hPB (i - 1)).1
    unfold tolA
    positivity
  have hAeq : ∀ i, tolA m C₀ a₀ i * tolPB m C₀ a₀ (i - 1) = a₀ / m := fun i => by
    have := (hPB (i - 1)).1
    unfold tolA
    have : (m : ℝ) ≠ 0 := by positivity
    have : tolPB m C₀ a₀ (i - 1) ≠ 0 := by positivity
    field_simp
  refine ⟨hPB, ?_, ?_, ?_, ?_⟩
  · intro i _
    refine ⟨hApos i, ?_, ?_⟩
    · unfold tolA
      have := (hPB (i - 1)).1
      apply div_le_div_of_nonneg_left ha₀.le (by positivity)
      nlinarith
    · unfold tolB
      have := hApos i
      unfold tolLam
      have : (0 : ℝ) ≤ (tolT m C₀ a₀ i : ℝ) * (tolA m C₀ a₀ i / C₀ ^ 2) * C₀ := by positivity
      linarith
  · intro i _
    unfold tolLam
    have := hApos i
    field_simp
    ring
  · have hterm : ∀ i ∈ Finset.Icc 1 m, C₀ ^ 2 / tolA m C₀ a₀ i ^ 2 / tolT m C₀ a₀ i ≤ a₀ / m := by
      intro i _
      have ha := hApos i
      have hT : m * C₀ ^ 2 / (a₀ * tolA m C₀ a₀ i ^ 2) ≤ (tolT m C₀ a₀ i : ℝ) :=
        Nat.le_ceil _
      have hTpos : (0 : ℝ) < tolT m C₀ a₀ i :=
        lt_of_lt_of_le (show (0:ℝ) < m * C₀ ^ 2 / (a₀ * tolA m C₀ a₀ i ^ 2) by positivity) hT
      rw [div_le_iff₀ hTpos]
      have e : C₀ ^ 2 / tolA m C₀ a₀ i ^ 2 = a₀ / m * (m * C₀ ^ 2 / (a₀ * tolA m C₀ a₀ i ^ 2)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        field_simp
      rw [e]
      gcongr
    calc _ ≤ ∑ i ∈ Finset.Icc 1 m, a₀ / (m : ℝ) := Finset.sum_le_sum hterm
      _ = a₀ := by
        simp
        field_simp
  · rw [Finset.sum_congr rfl (fun i _ => hAeq i)]
    simp
    field_simp

end MultilinearJumps

end
