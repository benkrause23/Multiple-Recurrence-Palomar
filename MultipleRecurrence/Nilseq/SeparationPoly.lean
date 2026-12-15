module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import MultipleRecurrence.Nilseq.LabelExt

/-! # Property N4 layer: Step 3, the polynomial bookkeeping of the constants

A function `f : ℝ → ℝ` is `Poly` if `0 ≤ f X ≤ X ^ a` for `X ≥ 2` and some `a`.  The constants of
the separation argument are all polynomials in `X = 2 + t + M` with exponents depending only on `s, m`
and the constants of `compat_*`; `exists_const` packages this. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace W72A

/-- polynomial growth in `X ≥ 2` -/
def Poly (f : ℝ → ℝ) : Prop := ∃ a : ℕ, ∀ X : ℝ, 2 ≤ X → 0 ≤ f X ∧ f X ≤ X ^ a

theorem Poly.id : Poly (fun X => X) :=
  ⟨1, fun X hX => ⟨by linarith, by simp⟩⟩

theorem Poly.const (n : ℕ) : Poly (fun _ => (n : ℝ)) := by
  refine ⟨n, fun X hX => ⟨Nat.cast_nonneg _, ?_⟩⟩
  have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact h1.trans (pow_le_pow_left₀ (by norm_num) hX n)

theorem Poly.add {f g : ℝ → ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun X => f X + g X) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun X hX => ?_⟩
  obtain ⟨hf0, hf1⟩ := ha X hX
  obtain ⟨hg0, hg1⟩ := hb X hX
  have h1 : (1 : ℝ) ≤ X := by linarith
  have e1 : X ^ a ≤ X ^ (a + b) := pow_le_pow_right₀ h1 (by omega)
  have e2 : X ^ b ≤ X ^ (a + b) := pow_le_pow_right₀ h1 (by omega)
  refine ⟨by positivity, ?_⟩
  calc f X + g X ≤ 2 * X ^ (a + b) := by linarith
    _ ≤ X * X ^ (a + b) := mul_le_mul_of_nonneg_right hX (by positivity)
    _ = X ^ (a + b + 1) := by ring

theorem Poly.mul {f g : ℝ → ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun X => f X * g X) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun X hX => ?_⟩
  obtain ⟨hf0, hf1⟩ := ha X hX
  obtain ⟨hg0, hg1⟩ := hb X hX
  refine ⟨mul_nonneg hf0 hg0, ?_⟩
  rw [pow_add]
  exact mul_le_mul hf1 hg1 hg0 (by positivity)

theorem Poly.pow {f : ℝ → ℝ} (hf : Poly f) (k : ℕ) : Poly (fun X => f X ^ k) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * k, fun X hX => ?_⟩
  obtain ⟨hf0, hf1⟩ := ha X hX
  refine ⟨pow_nonneg hf0 _, ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ hf0 hf1 k

theorem Poly.le_pow {f : ℝ → ℝ} (hf : Poly f) : ∃ C : ℕ, 2 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → f X ≤ X ^ C := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a + 2, by omega, fun X hX => ?_⟩
  exact (ha X hX).2.trans (pow_le_pow_right₀ (by linarith) (by omega))

theorem exp_le_two_pow {x : ℝ} {k : ℕ} (h : 2 * x ≤ k) : Real.exp x ≤ 2 ^ k := by
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h1 : x ≤ k * Real.log 2 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  calc Real.exp x ≤ Real.exp (k * Real.log 2) := Real.exp_le_exp.mpr h1
    _ = 2 ^ k := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- `p = (m + 1) X²` -/
def pA (m : ℕ) (X : ℝ) : ℝ := ((m : ℝ) + 1) * X * X

/-- `p₁ = (p + 2)²` -/
def pB (m : ℕ) (X : ℝ) : ℝ := (pA m X + 2) ^ 2

/-- `P = (p₁ + C_s)^{C_s}` -/
def pP (m Cs : ℕ) (X : ℝ) : ℝ := (pB m X + Cs) ^ Cs

/-- `W = (p₁ + P + C_c)^{C_c}` -/
def pW (m Cs Cc : ℕ) (X : ℝ) : ℝ := (pB m X + pP m Cs X + Cc) ^ Cc

theorem poly_pA (m : ℕ) : Poly (pA m) := by
  have h : Poly (fun X : ℝ => ((m + 1 : ℕ) : ℝ) * X * X) :=
    ((Poly.const (m + 1)).mul Poly.id).mul Poly.id
  have : pA m = fun X : ℝ => ((m + 1 : ℕ) : ℝ) * X * X := by
    funext X; simp [pA]
  rw [this]; exact h

theorem poly_pB (m : ℕ) : Poly (pB m) := by
  have h : Poly (fun X : ℝ => (pA m X + ((2 : ℕ) : ℝ)) ^ 2) := ((poly_pA m).add (Poly.const 2)).pow 2
  have : pB m = fun X : ℝ => (pA m X + ((2 : ℕ) : ℝ)) ^ 2 := by
    funext X; simp [pB]
  rw [this]; exact h

theorem poly_pP (m Cs : ℕ) : Poly (pP m Cs) := by
  have h : Poly (fun X : ℝ => (pB m X + (Cs : ℝ)) ^ Cs) := ((poly_pB m).add (Poly.const Cs)).pow Cs
  exact h

theorem poly_pW (m Cs Cc : ℕ) : Poly (pW m Cs Cc) := by
  have h : Poly (fun X : ℝ => (pB m X + pP m Cs X + (Cc : ℝ)) ^ Cc) :=
    (((poly_pB m).add (poly_pP m Cs)).add (Poly.const Cc)).pow Cc
  exact h

theorem exists_const (m Cs Cc : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ X : ℝ, 2 ≤ X → 2 * X + 6 * pW m Cs Cc X + 3 ≤ X ^ C := by
  have h : Poly (fun X : ℝ => ((2 : ℕ) : ℝ) * X + ((6 : ℕ) : ℝ) * pW m Cs Cc X + ((3 : ℕ) : ℝ)) :=
    (((Poly.const 2).mul Poly.id).add ((Poly.const 6).mul (poly_pW m Cs Cc))).add (Poly.const 3)
  obtain ⟨C, hC, hX⟩ := h.le_pow
  refine ⟨C, hC, fun X hX2 => ?_⟩
  have := hX X hX2
  simpa using this

end W72A

end MultilinearJumps.Nilseq

end
