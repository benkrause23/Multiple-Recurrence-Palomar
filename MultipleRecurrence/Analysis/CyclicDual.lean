module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The cyclic dual function and the Cauchy–Schwarz step
The dual function `cycD` on `ZMod n`, its trivial bound, and one Cauchy–Schwarz step removing
the last slot (Section 7, `eq:cycD` and `signlem#cauchy-schwarz-expansion`). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

/-- The dual function `D(y) = 𝔼ₓ μ(x) χ(x) ∏ⱼ uⱼ(y + cⱼ x)` on `ZMod n`. -/
noncomputable def cycD {n : ℕ} [NeZero n] {d : ℕ} (c : Fin d → ℤ) (μ χ : ZMod n → ℝ)
    (u : Fin d → ZMod n → ℝ) (y : ZMod n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ x : ZMod n, μ x * χ x * ∏ j, u j (y + c j • x)

theorem abs_cycD_le {n : ℕ} [NeZero n] {d : ℕ} (c : Fin d → ℤ) (μ χ : ZMod n → ℝ)
    (u : Fin d → ZMod n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hEμ : (n : ℝ)⁻¹ * ∑ x, μ x = 1)
    (hχ : ∀ x, |χ x| ≤ 1) (hu : ∀ j x, |u j x| ≤ 1) (y : ZMod n) :
    |cycD c μ χ u y| ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold cycD
  rw [abs_mul, abs_of_pos (inv_pos.2 hn)]
  calc (n : ℝ)⁻¹ * |∑ x, μ x * χ x * ∏ j, u j (y + c j • x)|
      ≤ (n : ℝ)⁻¹ * ∑ x, μ x := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.2 hn).le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hμ x), Finset.abs_prod]
        have h1 : ∏ j, |u j (y + c j • x)| ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hu _ _)
        have h0 : 0 ≤ ∏ j, |u j (y + c j • x)| := Finset.prod_nonneg fun _ _ => abs_nonneg _
        have := hμ x
        calc μ x * |χ x| * ∏ j, |u j (y + c j • x)| ≤ μ x * 1 * 1 := by gcongr; exact hχ x
          _ = μ x := by ring
    _ = 1 := hEμ

namespace CyclicDual

variable {n : ℕ} [NeZero n]

lemma n_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

lemma sum_sum_shift (G : ZMod n → ZMod n → ℝ) (s : ZMod n → ZMod n) :
    ∑ y, ∑ x, G y x = ∑ x, ∑ z, G (z - s x) x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact ((Equiv.subRight (s x)).sum_comp (fun y => G y x)).symm

/-- The function `Φ` appearing after the change of variables `z = y + c_d x`. -/
noncomputable def Phi {d : ℕ} (c : Fin (d + 1) → ℤ) (μ χ : ZMod n → ℝ)
    (u : Fin (d + 1) → ZMod n → ℝ) (F : ZMod n → ℝ) (z : ZMod n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ x, μ x * χ x * F (z - c (Fin.last d) • x) *
    ∏ j : Fin d, u j.castSucc (z + (c j.castSucc - c (Fin.last d)) • x)

lemma claim1 {d : ℕ} (c : Fin (d + 1) → ℤ) (μ χ : ZMod n → ℝ)
    (u : Fin (d + 1) → ZMod n → ℝ) (F : ZMod n → ℝ) :
    (n : ℝ)⁻¹ * ∑ y, F y * cycD c μ χ u y =
      (n : ℝ)⁻¹ * ∑ z, u (Fin.last d) z * Phi c μ χ u F z := by
  congr 1
  have h1 : ∀ y, F y * cycD c μ χ u y =
      (n : ℝ)⁻¹ * ∑ x, F y * (μ x * χ x * ∏ j, u j (y + c j • x)) := by
    intro y; unfold cycD; rw [mul_left_comm, Finset.mul_sum]
  have h2 : ∀ z, u (Fin.last d) z * Phi c μ χ u F z =
      (n : ℝ)⁻¹ * ∑ x, u (Fin.last d) z *
        (μ x * χ x * F (z - c (Fin.last d) • x) *
          ∏ j : Fin d, u j.castSucc (z + (c j.castSucc - c (Fin.last d)) • x)) := by
    intro z; unfold Phi; rw [mul_left_comm, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun y _ => h1 y), ← Finset.mul_sum,
    Finset.sum_congr rfl (fun z _ => h2 z), ← Finset.mul_sum]
  congr 1
  rw [sum_sum_shift (fun y x => F y * (μ x * χ x * ∏ j, u j (y + c j • x)))
    (fun x => c (Fin.last d) • x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_castSucc]
  have e1 : z - c (Fin.last d) • x + c (Fin.last d) • x = z := by abel
  have e2 : ∀ j : Fin d, z - c (Fin.last d) • x + c j.castSucc • x =
      z + (c j.castSucc - c (Fin.last d)) • x := by
    intro j; rw [sub_smul]; abel
  simp only [e1, e2]
  ring

lemma claim2 {d : ℕ} (c : Fin (d + 1) → ℤ) (μ χ : ZMod n → ℝ)
    (u : Fin (d + 1) → ZMod n → ℝ) (F : ZMod n → ℝ) (hu : ∀ j x, |u j x| ≤ 1) :
    ((n : ℝ)⁻¹ * ∑ z, u (Fin.last d) z * Phi c μ χ u F z) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ z, Phi c μ χ u F z ^ 2 := by
  have hn := n_pos (n := n)
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod n)))
    (f := fun z => u (Fin.last d) z * Phi c μ χ u F z)
  simp only [Finset.card_univ, ZMod.card] at h
  have h2 : ∑ z, (u (Fin.last d) z * Phi c μ χ u F z) ^ 2 ≤ ∑ z, Phi c μ χ u F z ^ 2 := by
    refine Finset.sum_le_sum fun z _ => ?_
    rw [mul_pow]
    have : u (Fin.last d) z ^ 2 ≤ 1 := by
      have := hu (Fin.last d) z
      rw [← sq_abs]; nlinarith [abs_nonneg (u (Fin.last d) z)]
    nlinarith [sq_nonneg (Phi c μ χ u F z)]
  rw [mul_pow]
  calc (n : ℝ)⁻¹ ^ 2 * (∑ z, u (Fin.last d) z * Phi c μ χ u F z) ^ 2
      ≤ (n : ℝ)⁻¹ ^ 2 * (n * ∑ z, (u (Fin.last d) z * Phi c μ χ u F z) ^ 2) := by gcongr
    _ = (n : ℝ)⁻¹ * ∑ z, (u (Fin.last d) z * Phi c μ χ u F z) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- The expanded summand `Q t y x` in the Cauchy–Schwarz step. -/
noncomputable def Q {d : ℕ} (c : Fin (d + 1) → ℤ) (μ χ : ZMod n → ℝ)
    (u : Fin (d + 1) → ZMod n → ℝ) (t y x : ZMod n) : ℝ :=
  μ x * μ (x + t) * (χ x * χ (x + t)) *
    ∏ j : Fin d, (u j.castSucc (y + c j.castSucc • x) *
      u j.castSucc (y + c j.castSucc • x + (c j.castSucc - c (Fin.last d)) • t))

lemma claim3 {d : ℕ} (c : Fin (d + 1) → ℤ) (μ χ : ZMod n → ℝ)
    (u : Fin (d + 1) → ZMod n → ℝ) (F : ZMod n → ℝ) :
    (n : ℝ)⁻¹ * ∑ z, Phi c μ χ u F z ^ 2 =
      (n : ℝ)⁻¹ * ∑ t, (n : ℝ)⁻¹ * ∑ y,
        F y * F (y - c (Fin.last d) • t) * ((n : ℝ)⁻¹ * ∑ x, Q c μ χ u t y x) := by
  set a := c (Fin.last d) with ha
  let P : ZMod n → ZMod n → ℝ := fun z x => μ x * χ x * F (z - a • x) *
    ∏ j : Fin d, u j.castSucc (z + (c j.castSucc - a) • x)
  have hPhi : ∀ z, Phi c μ χ u F z ^ 2 = ((n : ℝ)⁻¹) ^ 2 * ∑ x, ∑ t, P z x * P z (x + t) := by
    intro z
    have e : Phi c μ χ u F z = (n : ℝ)⁻¹ * ∑ x, P z x := rfl
    rw [e, mul_pow, sq (∑ x, P z x), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Equiv.sum_comp (Equiv.addLeft x) (fun x' => P z x * P z x')).symm
  have key : ∑ z, ∑ x, ∑ t, P z x * P z (x + t) =
      ∑ x, ∑ t, ∑ y, F y * F (y - a • t) * Q c μ χ u t y x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (a • x))]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : y + a • x - a • x = y := by abel
    have e2 : y + a • x - a • (x + t) = y - a • t := by rw [smul_add]; abel
    have e3 : ∀ j : Fin d, y + a • x + (c j.castSucc - a) • x = y + c j.castSucc • x := by
      intro j; rw [sub_smul]; abel
    have e4 : ∀ j : Fin d, y + a • x + (c j.castSucc - a) • (x + t) =
        y + c j.castSucc • x + (c j.castSucc - a) • t := by
      intro j; rw [smul_add, sub_smul]; abel
    simp only [P, Q, Equiv.coe_addRight, e1, e2, e3, e4, Finset.prod_mul_distrib]
    ring
  have R1 : ∀ t y, F y * F (y - a • t) * ((n : ℝ)⁻¹ * ∑ x, Q c μ χ u t y x) =
      (n : ℝ)⁻¹ * ∑ x, F y * F (y - a • t) * Q c μ χ u t y x := by
    intro t y; rw [mul_left_comm, Finset.mul_sum]
  have R2 : ∀ t, (n : ℝ)⁻¹ * ∑ y, F y * F (y - a • t) * ((n : ℝ)⁻¹ * ∑ x, Q c μ χ u t y x) =
      ((n : ℝ)⁻¹) ^ 2 * ∑ y, ∑ x, F y * F (y - a • t) * Q c μ χ u t y x := by
    intro t
    rw [Finset.sum_congr rfl (fun y _ => R1 t y), ← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl (fun t _ => R2 t), ← Finset.mul_sum,
    Finset.sum_congr rfl (fun z _ => hPhi z), ← Finset.mul_sum, key]
  have : ∑ t, ∑ y, ∑ x, F y * F (y - a • t) * Q c μ χ u t y x =
      ∑ x, ∑ t, ∑ y, F y * F (y - a • t) * Q c μ χ u t y x := by
    rw [Finset.sum_congr rfl (fun t _ => Finset.sum_comm)]
    exact Finset.sum_comm
  rw [this]

end CyclicDual

theorem cycD_cauchy_schwarz {n : ℕ} [NeZero n] {d : ℕ} (c : Fin (d + 1) → ℤ) (μ χ : ZMod n → ℝ)
    (u : Fin (d + 1) → ZMod n → ℝ) (F : ZMod n → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hχ : ∀ x, |χ x| ≤ 1) (hu : ∀ j x, |u j x| ≤ 1) :
    let m : ZMod n → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ x, μ x * μ (x + t)
    let Dt : ZMod n → ZMod n → ℝ := fun t ↦
      cycD (fun j : Fin d ↦ c j.castSucc) (fun x ↦ μ x * μ (x + t) / m t)
        (fun x ↦ χ x * χ (x + t))
        (fun j z ↦ u j.castSucc z * u j.castSucc (z + (c j.castSucc - c (Fin.last d)) • t))
    ((n : ℝ)⁻¹ * ∑ y, F y * cycD c μ χ u y) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ t, (if m t = 0 then 0 else
        m t * |(n : ℝ)⁻¹ * ∑ y, F y * F (y - c (Fin.last d) • t) * Dt t y|) := by
  intro m Dt
  have _ := hχ
  have hn := CyclicDual.n_pos (n := n)
  rw [CyclicDual.claim1]
  refine (CyclicDual.claim2 c μ χ u F hu).trans ?_
  rw [CyclicDual.claim3]
  gcongr with t
  have hm0 : 0 ≤ m t := mul_nonneg (inv_pos.2 hn).le
    (Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hμ (x + t)))
  by_cases hm : m t = 0
  · simp only [hm, ↓reduceIte]
    have hs : ∑ x, μ x * μ (x + t) = 0 :=
      (mul_eq_zero.1 hm).resolve_left (inv_ne_zero hn.ne')
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_nonneg (hμ x) (hμ (x + t)))).1 hs
    have hQ : ∀ y x, CyclicDual.Q c μ χ u t y x = 0 := by
      intro y x
      have := hz x (Finset.mem_univ x)
      simp [CyclicDual.Q, this]
    simp [hQ]
  · simp only [hm, ↓reduceIte]
    have hD : ∀ y, (n : ℝ)⁻¹ * ∑ x, CyclicDual.Q c μ χ u t y x = m t * Dt t y := by
      intro y
      simp only [Dt, cycD]
      rw [mul_left_comm (m t)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [CyclicDual.Q]
      field_simp
    calc (n : ℝ)⁻¹ * ∑ y, F y * F (y - c (Fin.last d) • t) *
          ((n : ℝ)⁻¹ * ∑ x, CyclicDual.Q c μ χ u t y x)
        = m t * ((n : ℝ)⁻¹ * ∑ y, F y * F (y - c (Fin.last d) • t) * Dt t y) := by
          simp only [hD]
          have : ∑ y, F y * F (y - c (Fin.last d) • t) * (m t * Dt t y) =
              m t * ∑ y, F y * F (y - c (Fin.last d) • t) * Dt t y := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
          rw [this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hm0

end MultilinearJumps

end
