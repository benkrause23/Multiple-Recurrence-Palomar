module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-! # Polynomially bounded functions of `U`

A toolkit for the parameter choices of Theorem 8.1 (source line 776, "We call a bound polynomial if
it is at most a fixed power of `U`"): a nonnegative function of `U ≥ 4` is `PolyB` if it is at most
`U ^ K` for a fixed exponent `K`.  We also prove the choice of the number `J` of batches. -/

@[expose] public section

namespace MultilinearJumps.Progression.Params

/-- A function of `U ≥ 4` is polynomially bounded: nonnegative and at most `U ^ K`. -/
def PolyB (f : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ U : ℝ, 4 ≤ U → 0 ≤ f U ∧ f U ≤ U ^ K

theorem one_le_log_four : 1 ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem le_rpow_self {c U : ℝ} (hc : 0 ≤ c) (hU : 4 ≤ U) : c ≤ U ^ c := by
  have h1 : (4 : ℝ) ^ c ≤ U ^ c := Real.rpow_le_rpow (by norm_num) hU hc
  have h2 : (4 : ℝ) ^ c = Real.exp (Real.log 4 * c) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
  have h3 := Real.add_one_le_exp (Real.log 4 * c)
  have h4 := one_le_log_four
  nlinarith

theorem PolyB.mono {f g : ℝ → ℝ} (hg : PolyB g) (h0 : ∀ U, 4 ≤ U → 0 ≤ f U)
    (h : ∀ U, 4 ≤ U → f U ≤ g U) : PolyB f := by
  obtain ⟨K, hK, hg⟩ := hg
  exact ⟨K, hK, fun U hU => ⟨h0 U hU, (h U hU).trans (hg U hU).2⟩⟩

theorem PolyB.const {c : ℝ} (hc : 0 ≤ c) : PolyB (fun _ => c) :=
  ⟨c, hc, fun _ hU => ⟨hc, le_rpow_self hc hU⟩⟩

theorem PolyB.id : PolyB (fun U => U) :=
  ⟨1, by norm_num, fun U hU => ⟨by linarith, by simp⟩⟩

theorem PolyB.mul {f g : ℝ → ℝ} (hf : PolyB f) (hg : PolyB g) : PolyB (fun U => f U * g U) := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨L, hL, hg⟩ := hg
  refine ⟨K + L, add_nonneg hK hL, fun U hU => ?_⟩
  have hU0 : (0 : ℝ) ≤ U := by linarith
  refine ⟨mul_nonneg (hf U hU).1 (hg U hU).1, ?_⟩
  rw [Real.rpow_add (by linarith)]
  exact mul_le_mul (hf U hU).2 (hg U hU).2 (hg U hU).1 (Real.rpow_nonneg hU0 _)

theorem PolyB.add {f g : ℝ → ℝ} (hf : PolyB f) (hg : PolyB g) : PolyB (fun U => f U + g U) := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨L, hL, hg⟩ := hg
  refine ⟨max K L + 1, by positivity, fun U hU => ?_⟩
  have hU1 : (1 : ℝ) ≤ U := by linarith
  refine ⟨add_nonneg (hf U hU).1 (hg U hU).1, ?_⟩
  have h1 : U ^ K ≤ U ^ max K L := Real.rpow_le_rpow_of_exponent_le hU1 (le_max_left _ _)
  have h2 : U ^ L ≤ U ^ max K L := Real.rpow_le_rpow_of_exponent_le hU1 (le_max_right _ _)
  have h3 : 0 ≤ U ^ max K L := Real.rpow_nonneg (by linarith) _
  rw [Real.rpow_add_one (by linarith)]
  nlinarith [(hf U hU).2, (hg U hU).2]

theorem PolyB.pow {f : ℝ → ℝ} (hf : PolyB f) (n : ℕ) : PolyB (fun U => f U ^ n) := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨K * n, by positivity, fun U hU => ⟨pow_nonneg (hf U hU).1 _, ?_⟩⟩
  rw [Real.rpow_mul_natCast (by linarith)]
  exact pow_le_pow_left₀ (hf U hU).1 (hf U hU).2 n

theorem PolyB.rpow {f : ℝ → ℝ} (hf : PolyB f) {e : ℝ} (he : 0 ≤ e) :
    PolyB (fun U => f U ^ e) := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨K * e, by positivity, fun U hU => ⟨Real.rpow_nonneg (hf U hU).1 _, ?_⟩⟩
  rw [Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow (hf U hU).1 (hf U hU).2 he

theorem PolyB.ceil {f : ℝ → ℝ} (hf : PolyB f) : PolyB (fun U => (⌈f U⌉₊ : ℝ)) := by
  have h1 : PolyB (fun U => f U + 1) := hf.add (PolyB.const zero_le_one)
  refine h1.mono (fun U _ => by positivity) (fun U hU => ?_)
  obtain ⟨K, hK, hf⟩ := hf
  exact (Nat.ceil_lt_add_one (hf U hU).1).le

theorem PolyB.natCast_mul {f : ℝ → ℝ} (hf : PolyB f) (c : ℝ) (hc : 0 ≤ c) :
    PolyB (fun U => c * f U) :=
  (PolyB.const hc).mul hf

theorem PolyB.log {f : ℝ → ℝ} (hf : PolyB f) (h1 : ∀ U, 4 ≤ U → 1 ≤ f U) :
    PolyB (fun U => Real.log (f U)) := by
  obtain ⟨K, hK, hf'⟩ := hf
  have h : PolyB (fun U => K * U) := (PolyB.const hK).mul PolyB.id
  refine h.mono (fun U hU => Real.log_nonneg (h1 U hU)) (fun U hU => ?_)
  have hU0 : (0 : ℝ) < U := by linarith
  have h2 : Real.log (f U) ≤ Real.log (U ^ K) :=
    Real.log_le_log (by linarith [h1 U hU]) (hf' U hU).2
  rw [Real.log_rpow hU0] at h2
  have h3 : Real.log U ≤ U := by
    have := Real.log_le_sub_one_of_pos hU0
    linarith
  nlinarith

theorem PolyB.sub_one_le {f : ℝ → ℝ} (hf : PolyB f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U : ℝ, 4 ≤ U → f U ≤ U ^ K := by
  obtain ⟨K, hK, h⟩ := hf
  exact ⟨K, hK, fun U hU => (h U hU).2⟩

theorem rpow_mono_exp {U a b : ℝ} (hU : 1 ≤ U) (h : a ≤ b) : U ^ a ≤ U ^ b :=
  Real.rpow_le_rpow_of_exponent_le hU h

/-- Choice of the number of batches `J` (source lines 822–824). -/
theorem exists_J_aux (Z : ℝ) (hZ : 1 ≤ Z) (k : ℕ) :
    Z * ((⌈3 * Real.log (Z * k.factorial)⌉₊ + 1 : ℕ) : ℝ) ^ k *
      (1 / 4 : ℝ) ^ (⌈3 * Real.log (Z * k.factorial)⌉₊ + 1) < 1 := by
  set J : ℕ := ⌈3 * Real.log (Z * k.factorial)⌉₊ + 1 with hJdef
  have hk : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  have hZk : 1 ≤ Z * k.factorial := by nlinarith
  set L := Real.log (Z * k.factorial) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hZk
  have hJ : 3 * L < (J : ℝ) := by
    have := Nat.le_ceil (3 * L)
    rw [hJdef]; push_cast; linarith
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  have h1 : (J : ℝ) ^ k ≤ k.factorial * Real.exp J := by
    have := Real.pow_div_factorial_le_exp (J : ℝ) hJ0 k
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hlog4 : (4 : ℝ) / 3 ≤ Real.log 4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    rw [h4]; linarith
  have h2 : (1 / 4 : ℝ) ^ J = Real.exp (J * (-Real.log 4)) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have h3 : Z * k.factorial = Real.exp L := (Real.exp_log (by linarith)).symm
  have hZ0 : 0 < Z := by linarith
  calc Z * (J : ℝ) ^ k * (1 / 4 : ℝ) ^ J
      ≤ Z * (k.factorial * Real.exp J) * Real.exp (J * (-Real.log 4)) := by
        rw [h2]; gcongr
    _ = Real.exp (L + (J + J * (-Real.log 4))) := by
        rw [Real.exp_add, Real.exp_add, ← h3]; ring
    _ < 1 := by
        rw [← Real.exp_zero]; apply Real.exp_lt_exp.mpr; nlinarith

end MultilinearJumps.Progression.Params

end
