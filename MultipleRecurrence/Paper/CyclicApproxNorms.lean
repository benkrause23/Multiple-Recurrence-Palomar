module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.BigOperators.Expect
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Analysis.Elementary

/-! # Probability norms on `ZMod n`: auxiliary estimates for Lemma `cyclicapprox`
Monotonicity in the function and in the exponent, the `L²`-to-`L^r` interpolation for bounded
functions, the Hölder extremizer, and continuity of the norms. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace CyclicApprox

variable {n : ℕ} [NeZero n]

lemma n_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

/-- The mean `n⁻¹ ∑ f`. -/
noncomputable def ex (f : ZMod n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ y, f y

lemma ex_eq_expect (f : ZMod n → ℝ) : (𝔼 y, f y) = ex f := by
  rw [Finset.expect_eq_sum_div_card]
  simp [ex, Finset.card_univ, ZMod.card, div_eq_inv_mul]

lemma ex_add (f g : ZMod n → ℝ) : ex (fun y => f y + g y) = ex f + ex g := by
  simp [ex, Finset.sum_add_distrib, mul_add]

lemma ex_sub (f g : ZMod n → ℝ) : ex (fun y => f y - g y) = ex f - ex g := by
  simp [ex, Finset.sum_sub_distrib, mul_sub]

lemma ex_smul (c : ℝ) (f : ZMod n → ℝ) : ex (fun y => c * f y) = c * ex f := by
  simp [ex, ← Finset.mul_sum]; ring

lemma ex_nonneg {f : ZMod n → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ ex f :=
  mul_nonneg (inv_nonneg.2 n_pos.le) (Finset.sum_nonneg fun y _ => h y)

lemma ex_mono {f g : ZMod n → ℝ} (h : ∀ y, f y ≤ g y) : ex f ≤ ex g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) (inv_nonneg.2 n_pos.le)

lemma ex_const (c : ℝ) : ex (fun _ : ZMod n => c) = c := by
  simp [ex, Finset.card_univ, ZMod.card, n_pos.ne']

lemma abs_ex_le (f : ZMod n → ℝ) : |ex f| ≤ ex (fun y => |f y|) := by
  unfold ex
  rw [abs_mul, abs_of_pos (inv_pos.2 n_pos)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 n_pos.le)

lemma avgNorm_def (s : ℝ) (f : ZMod n → ℝ) :
    avgNorm Finset.univ s f = (ex (fun y => |f y| ^ s)) ^ (1 / s) := by
  simp [avgNorm, ex, Finset.card_univ, ZMod.card]

lemma ex_rpow_nonneg (s : ℝ) (f : ZMod n → ℝ) : 0 ≤ ex (fun y => |f y| ^ s) :=
  ex_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

lemma avgNorm_nonneg (s : ℝ) (f : ZMod n → ℝ) : 0 ≤ avgNorm Finset.univ s f := by
  rw [avgNorm_def]; exact Real.rpow_nonneg (ex_rpow_nonneg s f) _

lemma avgNorm_rpow {s : ℝ} (hs : 0 < s) (f : ZMod n → ℝ) :
    (avgNorm Finset.univ s f) ^ s = ex (fun y => |f y| ^ s) := by
  rw [avgNorm_def, ← Real.rpow_mul (ex_rpow_nonneg s f), one_div_mul_cancel hs.ne', Real.rpow_one]

lemma avgNorm_le_iff {s : ℝ} (hs : 0 < s) {B : ℝ} (hB : 0 ≤ B) (f : ZMod n → ℝ) :
    avgNorm Finset.univ s f ≤ B ↔ ex (fun y => |f y| ^ s) ≤ B ^ s := by
  rw [← avgNorm_rpow hs f]
  exact (Real.rpow_le_rpow_iff (avgNorm_nonneg s f) hB hs).symm

lemma avgNorm_mono {s : ℝ} (hs : 0 < s) {f g : ZMod n → ℝ} (h : ∀ y, |f y| ≤ |g y|) :
    avgNorm Finset.univ s f ≤ avgNorm Finset.univ s g := by
  rw [avgNorm_le_iff hs (avgNorm_nonneg s g), avgNorm_rpow hs]
  exact ex_mono fun y => Real.rpow_le_rpow (abs_nonneg _) (h y) hs.le

lemma avgNorm_le_const {s : ℝ} (hs : 0 < s) {η : ℝ} (hη : 0 ≤ η) {f : ZMod n → ℝ}
    (h : ∀ y, |f y| ≤ η) : avgNorm Finset.univ s f ≤ η := by
  rw [avgNorm_le_iff hs hη]
  calc ex (fun y => |f y| ^ s) ≤ ex (fun _ => η ^ s) :=
        ex_mono fun y => Real.rpow_le_rpow (abs_nonneg _) (h y) hs.le
    _ = η ^ s := ex_const _

lemma avgNorm_neg (s : ℝ) (f : ZMod n → ℝ) :
    avgNorm Finset.univ s (fun y => - f y) = avgNorm Finset.univ s f := by
  simp [avgNorm]

lemma avgNorm_sub_comm (s : ℝ) (f g : ZMod n → ℝ) :
    avgNorm Finset.univ s (fun y => f y - g y) = avgNorm Finset.univ s (fun y => g y - f y) := by
  rw [← avgNorm_neg]; congr 1; funext y; ring

lemma avgNorm_add_le' {s : ℝ} (hs : 1 ≤ s) (f g : ZMod n → ℝ) :
    avgNorm Finset.univ s (fun y => f y + g y) ≤
      avgNorm Finset.univ s f + avgNorm Finset.univ s g :=
  Elementary.avgNorm_add_le _ hs f g

lemma avgNorm_smul' {s : ℝ} (hs : 0 < s) (c : ℝ) (f : ZMod n → ℝ) :
    avgNorm Finset.univ s (fun y => c * f y) = |c| * avgNorm Finset.univ s f :=
  Elementary.avgNorm_smul _ hs c f

lemma avgNorm_zero {s : ℝ} (hs : 0 < s) :
    avgNorm Finset.univ s (fun _ : ZMod n => (0 : ℝ)) = 0 := by
  have := avgNorm_le_const (n := n) hs (le_refl 0) (f := fun _ => (0 : ℝ)) (by simp)
  exact le_antisymm this (avgNorm_nonneg _ _)

/-- Probability norms increase with the exponent. -/
lemma avgNorm_mono_exp {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (f : ZMod n → ℝ) :
    avgNorm Finset.univ s f ≤ avgNorm Finset.univ t f := by
  have ht : 0 < t := hs.trans_le hst
  rw [← Real.rpow_le_rpow_iff (avgNorm_nonneg s f) (avgNorm_nonneg t f) ht, avgNorm_rpow ht]
  have hp : 1 ≤ t / s := by rw [le_div_iff₀ hs]; linarith
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (ZMod n))
    (fun _ => (n : ℝ)⁻¹) (fun y => |f y| ^ s) (fun _ _ => (inv_pos.2 n_pos).le)
    (by simp [Finset.card_univ, ZMod.card, n_pos.ne'])
    (fun y _ => Real.rpow_nonneg (abs_nonneg _) _)
    hp
  simp only [← Finset.mul_sum] at hJ
  have h1 : ∀ y, (|f y| ^ s) ^ (t / s) = |f y| ^ t := fun y => by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs.ne']
  simp only [h1] at hJ
  have h2 : (avgNorm Finset.univ s f) ^ t = (ex (fun y => |f y| ^ s)) ^ (t / s) := by
    rw [avgNorm_def, ← Real.rpow_mul (ex_rpow_nonneg s f)]; congr 1; field_simp
  rw [h2]
  exact hJ

/-- A mean square bound controls every `L^s` norm with `s ≤ 2`. -/
lemma avgNorm_le_of_sq {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) {ε : ℝ} (hε : 0 ≤ ε)
    {f : ZMod n → ℝ} (h : ex (fun y => f y ^ 2) ≤ ε ^ 2) : avgNorm Finset.univ s f ≤ ε := by
  refine (avgNorm_mono_exp hs hs2 f).trans ?_
  rw [avgNorm_le_iff (by norm_num) hε]
  have : ∀ y, |f y| ^ (2 : ℝ) = f y ^ 2 := fun y => by
    rw [Real.rpow_two, sq_abs]
  simp only [this]
  simpa using h

/-- Interpolation: bounded functions with small mean square are small in `L^r`, `r ≥ 2`. -/
lemma avgNorm_le_of_sq_of_bdd {r : ℝ} (hr : 2 ≤ r) {B ε : ℝ} (hε : 0 ≤ ε)
    {f : ZMod n → ℝ} (hf : ∀ y, |f y| ≤ B)
    (h : ex (fun y => f y ^ 2) * B ^ (r - 2) ≤ ε ^ r) : avgNorm Finset.univ r f ≤ ε := by
  have hr0 : 0 < r := by linarith
  rw [avgNorm_le_iff hr0 hε]
  refine le_trans ?_ h
  rw [mul_comm, ← ex_smul]
  refine ex_mono fun y => ?_
  have h1 : |f y| ^ r = |f y| ^ (r - 2) * |f y| ^ (2 : ℝ) := by
    rw [← Real.rpow_add' (abs_nonneg _) (by linarith)]; congr 1; ring
  rw [h1, Real.rpow_two, sq_abs]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hf y) (by linarith))
    (sq_nonneg _)

lemma conj_pos {p : ℝ} (hp : 1 < p) : 0 < Real.conjExponent p := by
  unfold Real.conjExponent
  exact div_pos (by linarith) (by linarith)

lemma conj_sub_one_mul {p : ℝ} (hp : 1 < p) :
    (Real.conjExponent p - 1) * p = Real.conjExponent p := by
  unfold Real.conjExponent
  have : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Hölder extremizer: the `L^{p'}` norm of `f` is attained by pairing with a unit `L^p` vector. -/
lemma exists_extremizer {p : ℝ} (hp : 1 < p) (f : ZMod n → ℝ) :
    ∃ v : ZMod n → ℝ, avgNorm Finset.univ p v ≤ 1 ∧
      ex (fun y => f y * v y) = avgNorm Finset.univ (Real.conjExponent p) f ∧
      (∀ y, 0 ≤ f y → 0 ≤ v y) := by
  have hp0 : 0 < p := by linarith
  have hq := conj_pos hp
  set q := Real.conjExponent p with hqdef
  set N := avgNorm Finset.univ q f with hN
  by_cases hN0 : N = 0
  · refine ⟨fun _ => 0, ?_, ?_, fun _ _ => le_refl _⟩
    · rw [avgNorm_zero hp0]; norm_num
    · rw [hN0]; simp [ex]
  have hNpos : 0 < N := lt_of_le_of_ne (avgNorm_nonneg _ _) (Ne.symm hN0)
  have hq1 : 1 < q := by
    have : 1 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.lt
    exact this
  have hexq : ex (fun y => |f y| ^ q) = N ^ q := (avgNorm_rpow hq f).symm
  refine ⟨fun y => N ^ (-(q - 1)) * ((if 0 ≤ f y then 1 else -1) * |f y| ^ (q - 1)), ?_, ?_, ?_⟩
  · rw [avgNorm_le_iff hp0 zero_le_one]
    have h1 : ∀ y, |N ^ (-(q - 1)) * ((if 0 ≤ f y then (1 : ℝ) else -1) * |f y| ^ (q - 1))| ^ p =
        (N ^ (-(q - 1))) ^ p * |f y| ^ q := by
      intro y
      have hs : |(if 0 ≤ f y then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg hNpos.le _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.mul_rpow (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), conj_sub_one_mul hp]
    simp only [h1]
    rw [ex_smul, hexq, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    have : -(q - 1) * p + q = 0 := by rw [neg_mul, conj_sub_one_mul hp]; ring
    rw [this, Real.rpow_zero]; simp
  · have h1 : ∀ y, f y * (N ^ (-(q - 1)) * ((if 0 ≤ f y then (1 : ℝ) else -1) * |f y| ^ (q - 1))) =
        N ^ (-(q - 1)) * |f y| ^ q := by
      intro y
      have hs : f y * (if 0 ≤ f y then (1 : ℝ) else -1) = |f y| := by
        split_ifs with h
        · rw [mul_one, abs_of_nonneg h]
        · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
      calc _ = N ^ (-(q - 1)) * ((f y * (if 0 ≤ f y then (1 : ℝ) else -1)) * |f y| ^ (q - 1)) := by
            ring
        _ = _ := by
            have e : |f y| ^ q = |f y| ^ ((1 : ℝ) + (q - 1)) := by congr 1; ring
            rw [hs, e, Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
    simp only [h1]
    rw [ex_smul, hexq, ← Real.rpow_add hNpos]
    have : -(q - 1) + q = 1 := by ring
    rw [this, Real.rpow_one]
  · intro y hy
    simp only [hy, ite_true, one_mul]
    exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg (abs_nonneg _) _)

end CyclicApprox

end MultilinearJumps

end
