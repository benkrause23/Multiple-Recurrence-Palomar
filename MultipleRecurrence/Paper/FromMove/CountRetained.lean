module

public import MultipleRecurrence.Paper.FromMove.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! # Counting retained pairs: assigned intervals and boundary sites
Block arithmetic for the assigned intervals of `MultipleRecurrence.Paper.FromMove.Defs`: they are
dyadic intervals of `[1, 2^K]`, at most `1/8` of the sites fail admissibility of a fixed endpoint,
and an admissible length is at most the size of its host. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps.FromMove

open MultilinearJumps.Paper

variable {m : ℕ}

lemma one_le_bStar (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) : 1 ≤ bStar b := by
  have h : (b ⟨0, hm⟩).natAbs ≤ bStar b :=
    Finset.le_sup (f := fun i ↦ (b i).natAbs) (Finset.mem_univ _)
  have := Int.natAbs_pos.mpr (hb0 ⟨0, hm⟩)
  omega

lemma abs_le_bStar (b : Fin m → ℤ) (i : Fin m) : |b i| ≤ (bStar b : ℤ) := by
  have : (b i).natAbs ≤ bStar b :=
    Finset.le_sup (f := fun i ↦ (b i).natAbs) (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

lemma le_two_pow_clog (bs N : ℕ) : 16 * bs * N ≤ 2 ^ Nat.clog 2 (16 * bs * N) :=
  Nat.le_pow_clog (by norm_num) _

lemma two_pow_clog_le {bs N : ℕ} (hbs : 1 ≤ bs) (hN : 1 ≤ N) :
    2 ^ Nat.clog 2 (16 * bs * N) ≤ 32 * bs * N := by
  have hn1 : 1 < 16 * bs * N := by nlinarith [Nat.mul_pos hbs hN]
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hn1
  have hc : 0 < Nat.clog 2 (16 * bs * N) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨c, hc'⟩ : ∃ c, Nat.clog 2 (16 * bs * N) = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
  rw [hc'] at h ⊢
  simp only [Nat.pred_succ] at h
  rw [pow_succ]
  have e : 32 * bs * N = 2 * (16 * bs * N) := by ring
  rw [e]
  generalize 16 * bs * N = n at *
  omega

lemma mem_assignedInterval {bs N : ℕ} {x y : ℤ} :
    y ∈ assignedInterval bs N x ↔
      1 + (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) * ((x - 1) / (2 : ℤ) ^ Nat.clog 2 (16 * bs * N)) ≤ y ∧
      y ≤ (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) * ((x - 1) / (2 : ℤ) ^ Nat.clog 2 (16 * bs * N)) +
        (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) := by
  simp [assignedInterval]

lemma card_assignedInterval (bs N : ℕ) (x : ℤ) :
    (assignedInterval bs N x).card = 2 ^ Nat.clog 2 (16 * bs * N) := by
  simp only [assignedInterval, Int.card_Icc]
  have : (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) * ((x - 1) / 2 ^ Nat.clog 2 (16 * bs * N)) +
      2 ^ Nat.clog 2 (16 * bs * N) + 1 -
      (1 + 2 ^ Nat.clog 2 (16 * bs * N) * ((x - 1) / 2 ^ Nat.clog 2 (16 * bs * N))) =
      ((2 ^ Nat.clog 2 (16 * bs * N) : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

lemma admissible_of_mod (b : Fin m → ℤ) {N : ℕ} (hN : 1 ≤ N) (hbs : 1 ≤ bStar b) (x : ℤ)
    (h1 : ((bStar b * N : ℕ) : ℤ) ≤ (x - 1) % (2 : ℤ) ^ Nat.clog 2 (16 * bStar b * N))
    (h2 : (x - 1) % (2 : ℤ) ^ Nat.clog 2 (16 * bStar b * N) + ((bStar b * N : ℕ) : ℤ) <
      (2 : ℤ) ^ Nat.clog 2 (16 * bStar b * N)) :
    Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) N x) x N := by
  set s : ℤ := (2 : ℤ) ^ Nat.clog 2 (16 * bStar b * N) with hs
  have hspos : 0 < s := by positivity
  have hdiv := Int.mul_ediv_add_emod (x - 1) s
  have hr0 : 0 ≤ (x - 1) % s := Int.emod_nonneg _ hspos.ne'
  have hr1 : (x - 1) % s < s := Int.emod_lt_of_pos _ hspos
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [mem_assignedInterval]; constructor <;> nlinarith
  · intro i
    rw [mem_assignedInterval]
    have hb := abs_le_bStar b i
    have hbN : |b i * (N : ℤ)| ≤ ((bStar b * N : ℕ) : ℤ) := by
      rw [abs_mul, Nat.abs_cast]; push_cast
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    have := abs_le.mp hbN
    constructor <;> nlinarith [this.1, this.2]
  · rw [card_assignedInterval]
    have := two_pow_clog_le hbs hN
    have h3 : ((2 ^ Nat.clog 2 (16 * bStar b * N) : ℕ) : ℝ) ≤ ((32 * bStar b * N : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h3 ⊢
    linarith

open Classical in
lemma card_fail_le (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) {K N : ℕ} (hN : 1 ≤ N)
    (hR : 16 * bStar b * N ≤ 2 ^ K) :
    8 * (((Finset.Icc 1 (2 ^ K : ℤ)).filter fun x ↦
      ¬ Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) N x) x N)).card ≤ 2 ^ K := by
  classical
  have hbs := one_le_bStar hm b hb0
  set c := Nat.clog 2 (16 * bStar b * N) with hc
  set s : ℤ := (2 : ℤ) ^ c with hs
  have hcK : c ≤ K := Nat.clog_le_of_le_pow hR
  have hge := le_two_pow_clog (bStar b) N
  rw [← hc] at hge
  have hspos : 0 < s := by positivity
  set B : ℤ := ((bStar b * N : ℕ) : ℤ) with hB
  set Q : ℤ := (2 : ℤ) ^ (K - c) with hQ
  have hsQ : s * Q = 2 ^ K := by
    rw [hs, hQ, ← pow_add]; congr 1; omega
  let R : Finset ℤ := Finset.Ico 0 B ∪ Finset.Ico (s - B) s
  have hsub : ((Finset.Icc 1 (2 ^ K : ℤ)).filter fun x ↦
      ¬ Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) N x) x N) ⊆
      ((Finset.Ico (0 : ℤ) Q) ×ˢ R).image (fun qr ↦ 1 + s * qr.1 + qr.2) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hx2⟩, hna⟩ := hx
    have hdiv := Int.mul_ediv_add_emod (x - 1) s
    have hr0 : 0 ≤ (x - 1) % s := Int.emod_nonneg _ hspos.ne'
    have hr1 : (x - 1) % s < s := Int.emod_lt_of_pos _ hspos
    have hq0 : 0 ≤ (x - 1) / s := Int.ediv_nonneg (by omega) hspos.le
    have hq1 : (x - 1) / s < Q := Int.ediv_lt_of_lt_mul hspos (by nlinarith)
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico, R, Finset.mem_union]
    refine ⟨((x - 1) / s, (x - 1) % s), ⟨⟨hq0, hq1⟩, ?_⟩, by linarith⟩
    by_contra hcon
    rw [not_or] at hcon
    apply hna
    have h1 : B ≤ (x - 1) % s := by
      by_contra h
      exact hcon.1 ⟨hr0, by omega⟩
    have h2 : (x - 1) % s + B < s := by
      by_contra h
      exact hcon.2 ⟨by omega, hr1⟩
    exact admissible_of_mod b hN hbs x h1 h2
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  rw [Finset.card_product] at hcard
  have hRc : R.card ≤ 2 * (bStar b * N) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Int.card_Ico, Int.card_Ico]
    have : B = ((bStar b * N : ℕ) : ℤ) := rfl
    omega
  have hQc : (Finset.Ico (0 : ℤ) Q).card = 2 ^ (K - c) := by
    have : Q = ((2 ^ (K - c) : ℕ) : ℤ) := by simp [hQ]
    rw [Int.card_Ico, this, sub_zero, Int.toNat_natCast]
  rw [hQc] at hcard
  have h1 : 8 * (2 ^ (K - c) * (2 * (bStar b * N))) ≤ 2 ^ K := by
    have : 2 ^ K = 2 ^ c * 2 ^ (K - c) := by rw [← pow_add]; congr 1; omega
    rw [this]
    have h16 : 16 * (bStar b * N) ≤ 2 ^ c := by nlinarith [hge]
    nlinarith [Nat.zero_le (2 ^ (K - c))]
  calc _ ≤ 8 * (2 ^ (K - c) * R.card) := by gcongr
    _ ≤ 8 * (2 ^ (K - c) * (2 * (bStar b * N))) := by gcongr
    _ ≤ 2 ^ K := h1

lemma quot_bounds {K N : ℕ} {bs : ℕ} (hR : 16 * bs * N ≤ 2 ^ K) {x : ℤ}
    (hx : x ∈ Finset.Icc 1 (2 ^ K : ℤ)) :
    Nat.clog 2 (16 * bs * N) ≤ K ∧ 0 ≤ (x - 1) / (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) ∧
      (x - 1) / (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) < (2 : ℤ) ^ (K - Nat.clog 2 (16 * bs * N)) := by
  have hcK : Nat.clog 2 (16 * bs * N) ≤ K := Nat.clog_le_of_le_pow hR
  rw [Finset.mem_Icc] at hx
  have hspos : (0 : ℤ) < (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) := by positivity
  refine ⟨hcK, Int.ediv_nonneg (by omega) hspos.le, Int.ediv_lt_of_lt_mul hspos ?_⟩
  have : (2 : ℤ) ^ K = (2 : ℤ) ^ (K - Nat.clog 2 (16 * bs * N)) * 2 ^ Nat.clog 2 (16 * bs * N) := by
    rw [← pow_add]; congr 1; omega
  rw [← this]; omega

lemma assigned_subset {K N : ℕ} {bs : ℕ} (hR : 16 * bs * N ≤ 2 ^ K) {x : ℤ}
    (hx : x ∈ Finset.Icc 1 (2 ^ K : ℤ)) :
    assignedInterval bs N x ⊆ Finset.Icc 1 (2 ^ K : ℤ) := by
  obtain ⟨hcK, hq0, hq1⟩ := quot_bounds hR hx
  intro y hy
  rw [mem_assignedInterval] at hy
  rw [Finset.mem_Icc]
  have hspos : (0 : ℤ) < (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) := by positivity
  have : (2 : ℤ) ^ K =
      (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) * (2 : ℤ) ^ (K - Nat.clog 2 (16 * bs * N)) := by
    rw [← pow_add]; congr 1; omega
  constructor
  · nlinarith [hy.1]
  · rw [this]; nlinarith [hy.2]

lemma mem_assigned_self (bs N : ℕ) (x : ℤ) : x ∈ assignedInterval bs N x := by
  rw [mem_assignedInterval]
  have hspos : (0 : ℤ) < (2 : ℤ) ^ Nat.clog 2 (16 * bs * N) := by positivity
  have hdiv := Int.mul_ediv_add_emod (x - 1) ((2 : ℤ) ^ Nat.clog 2 (16 * bs * N))
  have hr0 := Int.emod_nonneg (x - 1) hspos.ne'
  have hr1 := Int.emod_lt_of_pos (x - 1) hspos
  constructor <;> linarith

lemma isDyadicIn_assigned {K N : ℕ} {bs : ℕ} (hR : 16 * bs * N ≤ 2 ^ K) {x : ℤ}
    (hx : x ∈ Finset.Icc 1 (2 ^ K : ℤ)) :
    IsDyadicIn (Finset.Icc 1 (2 ^ K : ℤ)) (assignedInterval bs N x) := by
  obtain ⟨hcK, hq0, hq1⟩ := quot_bounds hR hx
  refine ⟨1, K, Nat.clog 2 (16 * bs * N), ((x - 1) / (2 : ℤ) ^ Nat.clog 2 (16 * bs * N)).toNat,
    by simp, hcK, ?_, ?_⟩
  · have : (((x - 1) / (2 : ℤ) ^ Nat.clog 2 (16 * bs * N)).toNat : ℤ) <
        ((2 ^ (K - Nat.clog 2 (16 * bs * N)) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hq0]; push_cast; exact hq1
    exact_mod_cast this
  · rw [assignedInterval]
    rw [Int.toNat_of_nonneg hq0]
    congr 1 <;> ring

lemma len_le_card_of_admissible (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) {N : ℕ} {x : ℤ}
    (h : Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) N x) x N) :
    N ≤ (assignedInterval (bStar b) N x).card := by
  rw [card_assignedInterval]
  have h1 := h.2.2.1 ⟨0, hm⟩
  have h0 := h.2.1
  rw [mem_assignedInterval] at h1 h0
  have hb := Int.one_le_abs (hb0 ⟨0, hm⟩)
  have hN : (N : ℤ) ≤ |b ⟨0, hm⟩ * N| := by
    rw [abs_mul, Nat.abs_cast]; nlinarith [Nat.cast_nonneg (α := ℤ) N]
  have hle : |b ⟨0, hm⟩ * (N : ℤ)| <
      (2 : ℤ) ^ Nat.clog 2 (16 * bStar b * N) := by
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]
  have : (N : ℤ) < (2 : ℤ) ^ Nat.clog 2 (16 * bStar b * N) := lt_of_le_of_lt hN hle
  have : N < 2 ^ Nat.clog 2 (16 * bStar b * N) := by exact_mod_cast this
  omega

open Classical in
theorem card_retained_ge_aux (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) {K R u v : ℕ}
    (hR : 16 * Paper.bStar b * R ≤ 2 ^ K) (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ R) :
    (3 / 4 : ℝ) * 2 ^ K ≤
      (((Finset.Icc 1 (2 ^ K : ℤ)).filter fun x ↦ Paper.Retained b x (u, v)).card : ℝ) := by
  have hfu := card_fail_le hm b hb0 (K := K) (N := u) hu
    (le_trans (by gcongr; omega) hR)
  have hfv := card_fail_le hm b hb0 (K := K) (N := v) (by omega)
    (le_trans (by gcongr) hR)
  set Fu := (Finset.Icc 1 (2 ^ K : ℤ)).filter fun x ↦
      ¬ Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) u x) x u
  set Fv := (Finset.Icc 1 (2 ^ K : ℤ)).filter fun x ↦
      ¬ Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) v x) x v
  set Rt := (Finset.Icc 1 (2 ^ K : ℤ)).filter fun x ↦ Retained b x (u, v)
  have hsub : Finset.Icc 1 (2 ^ K : ℤ) ⊆ Rt ∪ Fu ∪ Fv := by
    intro x hx
    by_cases h1 : Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) u x) x u
    · by_cases h2 : Admissible b (32 * (bStar b : ℝ)) (assignedInterval (bStar b) v x) x v
      · have : x ∈ Rt := Finset.mem_filter.2 ⟨hx, h1, h2⟩
        simp [this]
      · have : x ∈ Fv := Finset.mem_filter.2 ⟨hx, h2⟩
        simp [this]
    · have : x ∈ Fu := Finset.mem_filter.2 ⟨hx, h1⟩
      simp [this]
  have hc := Finset.card_le_card hsub
  have hcard : (Finset.Icc 1 (2 ^ K : ℤ)).card = 2 ^ K := by
    have : ((2 : ℤ) ^ K + 1 - 1) = ((2 ^ K : ℕ) : ℤ) := by push_cast; ring
    rw [Int.card_Icc, this, Int.toNat_natCast]
  have h3 : 2 ^ K ≤ Rt.card + Fu.card + Fv.card := by
    have := Finset.card_union_le (Rt ∪ Fu) Fv
    have := Finset.card_union_le Rt Fu
    omega
  have h4 : (2 : ℝ) ^ K ≤ Rt.card + Fu.card + Fv.card := by exact_mod_cast h3
  have h5 : (8 : ℝ) * Fu.card ≤ 2 ^ K := by exact_mod_cast hfu
  have h6 : (8 : ℝ) * Fv.card ≤ 2 ^ K := by exact_mod_cast hfv
  linarith

end MultilinearJumps.FromMove

end
