module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1, Step 3: polynomial bounds for the tolerances
A function of `a₀` is polynomially bounded if it is nonnegative and at most `Y ^ N` whenever
`a₀⁻¹ ≤ Y ^ 7`, for some fixed `N`. The tolerances `T_i`, `B_i` of Step 1 are polynomially bounded
in `a₀⁻¹`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

/-- Polynomially bounded functions of `a₀`. -/
def PB (f : ℝ → ℝ) : Prop :=
  (∀ a₀ : ℝ, 0 < a₀ → a₀ ≤ 1 → 0 ≤ f a₀) ∧
    ∃ N : ℕ, ∀ Y a₀ : ℝ, 2 ≤ Y → 0 < a₀ → a₀ ≤ 1 → a₀⁻¹ ≤ Y ^ 7 → f a₀ ≤ Y ^ N

lemma pow_le_pow_of_le {Y : ℝ} (hY : 1 ≤ Y) {a b : ℕ} (h : a ≤ b) : Y ^ a ≤ Y ^ b :=
  pow_le_pow_right₀ hY h

lemma const_le_pow (c : ℝ) : ∃ k : ℕ, ∀ Y : ℝ, 2 ≤ Y → c ≤ Y ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  exact ⟨k, fun Y hY => hk.le.trans (pow_le_pow_left₀ (by norm_num) hY k)⟩

lemma PB.const {c : ℝ} (hc : 0 ≤ c) : PB (fun _ => c) := by
  obtain ⟨k, hk⟩ := const_le_pow c
  exact ⟨fun _ _ _ => hc, k, fun Y a₀ hY _ _ _ => hk Y hY⟩

lemma PB.add {f g : ℝ → ℝ} (hf : PB f) (hg : PB g) : PB (fun a => f a + g a) := by
  obtain ⟨hf0, N, hN⟩ := hf
  obtain ⟨hg0, M, hM⟩ := hg
  refine ⟨fun a h1 h2 => add_nonneg (hf0 a h1 h2) (hg0 a h1 h2), max N M + 1, ?_⟩
  intro Y a₀ hY h1 h2 h3
  have e1 : Y ^ N ≤ Y ^ max N M := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have e2 : Y ^ M ≤ Y ^ max N M := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  have : (0 : ℝ) ≤ Y ^ max N M := by positivity
  calc f a₀ + g a₀ ≤ Y ^ max N M + Y ^ max N M := add_le_add ((hN Y a₀ hY h1 h2 h3).trans e1)
        ((hM Y a₀ hY h1 h2 h3).trans e2)
    _ = 2 * Y ^ max N M := by ring
    _ ≤ Y * Y ^ max N M := by gcongr
    _ = Y ^ (max N M + 1) := by ring

lemma PB.mul {f g : ℝ → ℝ} (hf : PB f) (hg : PB g) : PB (fun a => f a * g a) := by
  obtain ⟨hf0, N, hN⟩ := hf
  obtain ⟨hg0, M, hM⟩ := hg
  refine ⟨fun a h1 h2 => mul_nonneg (hf0 a h1 h2) (hg0 a h1 h2), N + M, ?_⟩
  intro Y a₀ hY h1 h2 h3
  rw [pow_add]
  exact mul_le_mul (hN Y a₀ hY h1 h2 h3) (hM Y a₀ hY h1 h2 h3) (hg0 a₀ h1 h2) (by positivity)

lemma PB.pow {f : ℝ → ℝ} (hf : PB f) (n : ℕ) : PB (fun a => f a ^ n) := by
  induction n with
  | zero => simpa using PB.const (c := 1) zero_le_one
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma PB.mono {f g : ℝ → ℝ} (hg : PB g) (h : ∀ a, 0 < a → a ≤ 1 → 0 ≤ f a ∧ f a ≤ g a) : PB f := by
  obtain ⟨hg0, N, hN⟩ := hg
  exact ⟨fun a h1 h2 => (h a h1 h2).1, N, fun Y a₀ hY h1 h2 h3 =>
    (h a₀ h1 h2).2.trans (hN Y a₀ hY h1 h2 h3)⟩

lemma PB.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, PB (f i)) :
    PB (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PB.const (c := 0) le_rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma PB.prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, PB (f i)) :
    PB (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PB.const (c := 1) zero_le_one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma PB.inv : PB (fun a : ℝ => a⁻¹) :=
  ⟨fun _ h _ => inv_nonneg.2 h.le, 7, fun _ _ _ _ _ h => h⟩

lemma PB.id' : PB (fun a : ℝ => a) := by
  refine ⟨fun a h _ => h.le, 7, fun Y a₀ hY h1 h2 h3 => ?_⟩
  calc a₀ ≤ 1 := h2
    _ ≤ Y ^ 7 := one_le_pow₀ (by linarith)

lemma PB.natCast (n : ℕ) : PB (fun _ => (n : ℝ)) := PB.const (Nat.cast_nonneg _)

section tol

variable {C₀ : ℝ}

lemma pb_tolPB (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀) (i : ℕ) : PB (fun a₀ => tolPB m C₀ a₀ i) := by
  have hbase : PB (fun a₀ : ℝ => 3 * (m : ℝ) ^ 2 * C₀ / a₀ ^ 2) := by
    refine PB.mono ((PB.const (c := 3 * (m : ℝ) ^ 2 * C₀) (by positivity)).mul
      (PB.inv.pow 2)) fun a h1 h2 => ⟨by positivity, le_of_eq ?_⟩
    rw [inv_pow, div_eq_mul_inv]
  refine PB.mono (hbase.pow (2 ^ i - 1)) fun a h1 h2 => ?_
  obtain ⟨hPB, -⟩ := tolerances_spec hm hC₀ h1 h2
  exact ⟨(zero_le_one.trans (hPB i).1), (hPB i).2⟩

lemma pb_tolAinv (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀) (i : ℕ) :
    PB (fun a₀ => (tolA m C₀ a₀ i)⁻¹) := by
  have : PB (fun a₀ : ℝ => (m : ℝ) * tolPB m C₀ a₀ (i - 1) * a₀⁻¹) :=
    ((PB.natCast m).mul (pb_tolPB hm hC₀ (i - 1))).mul PB.inv
  refine PB.mono this fun a h1 h2 => ⟨?_, le_of_eq ?_⟩
  · obtain ⟨hPB, -⟩ := tolerances_spec hm hC₀ h1 h2
    have := (hPB (i - 1)).1
    unfold tolA
    positivity
  · unfold tolA
    rw [inv_div]; ring

lemma pb_tolT (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀) (i : ℕ) :
    PB (fun a₀ => (tolT m C₀ a₀ i : ℝ)) := by
  have : PB (fun a₀ : ℝ => (m : ℝ) * C₀ ^ 2 * a₀⁻¹ * (tolA m C₀ a₀ i)⁻¹ ^ 2 + 1) :=
    ((((PB.natCast m).mul (PB.const (c := C₀ ^ 2) (by positivity))).mul PB.inv).mul
      ((pb_tolAinv hm hC₀ i).pow 2)).add (PB.const zero_le_one)
  refine PB.mono this fun a h1 h2 => ⟨Nat.cast_nonneg _, ?_⟩
  unfold tolT
  have hT : (⌈(m : ℝ) * C₀ ^ 2 / (a * tolA m C₀ a i ^ 2)⌉₊ : ℝ) ≤
      (m : ℝ) * C₀ ^ 2 / (a * tolA m C₀ a i ^ 2) + 1 := by
    refine (Nat.ceil_lt_add_one ?_).le
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hC : 0 ≤ C₀ := by linarith
    positivity
  refine hT.trans (le_of_eq ?_)
  rw [inv_pow]
  ring

lemma pb_oiTstar (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀) :
    PB (fun a₀ => (oiTstar m C₀ a₀ : ℝ) + 1) := by
  have : PB (fun a₀ : ℝ => ∑ i ∈ Finset.range m, (tolT m C₀ a₀ (i + 1) : ℝ)) :=
    PB.sum _ fun i _ => pb_tolT hm hC₀ (i + 1)
  refine (this.add (PB.const zero_le_one)).mono fun a h1 h2 => ⟨by positivity, ?_⟩
  unfold oiTstar
  push_cast
  exact le_rfl

lemma pb_tolB (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀) (i : ℕ) :
    PB (fun a₀ => tolB m C₀ a₀ i) := by
  have : PB (fun a₀ : ℝ => 1 + (tolT m C₀ a₀ i : ℝ) * C₀) :=
    (PB.const zero_le_one).add ((pb_tolT hm hC₀ i).mul (PB.const (by linarith)))
  refine PB.mono this fun a h1 h2 => ⟨?_, ?_⟩
  · unfold tolB tolLam
    have : 0 ≤ tolA m C₀ a i := by
      unfold tolA
      obtain ⟨hPB, -⟩ := tolerances_spec hm hC₀ h1 h2
      have := (hPB (i - 1)).1
      positivity
    positivity
  · unfold tolB
    have hA1 : tolLam m C₀ a i ≤ 1 := by
      obtain ⟨hPB, -⟩ := tolerances_spec hm hC₀ h1 h2
      have hp := (hPB (i - 1)).1
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      unfold tolLam tolA
      rw [div_div, div_le_one (by positivity)]
      have h3 : 1 ≤ (m : ℝ) * tolPB m C₀ a (i - 1) := by nlinarith
      have h4 : (1 : ℝ) ≤ C₀ ^ 2 := by nlinarith
      nlinarith
    have hT0 : (0 : ℝ) ≤ tolT m C₀ a i := Nat.cast_nonneg _
    have hC : 0 ≤ C₀ := by linarith
    have : (tolT m C₀ a i : ℝ) * tolLam m C₀ a i * C₀ ≤ (tolT m C₀ a i : ℝ) * C₀ := by
      have : (tolT m C₀ a i : ℝ) * tolLam m C₀ a i ≤ (tolT m C₀ a i : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hA1 hT0
      nlinarith
    linarith

end tol

end OneIncModel

end MultilinearJumps

end
