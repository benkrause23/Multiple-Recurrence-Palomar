module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Basic.Norms

/-! # Lemma 4.1, Step 3: elementary estimates for display (nu)
Power-sum inequality for lists, extraction of the `w`-th moment from a normalized norm bound, and
the exponent arithmetic. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

namespace OneIncModel

lemma sum_get' {α : Type*} (l : List α) (f : α → ℝ) :
    ∑ k : Fin l.length, f (l.get k) = (l.map f).sum := by
  have := Fin.sum_univ_getElem (l.map f)
  simp

/-- `|∑ f|^p ≤ n^{p-1} ∑ |f|^p` for a list of length `n`. -/
lemma list_rpow_le {α : Type*} (l : List α) (f : α → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |(l.map f).sum| ^ p ≤ (l.length : ℝ) ^ (p - 1) * (l.map fun x => |f x| ^ p).sum := by
  have h0 : (0 : ℝ) ≤ p := by linarith
  have h1 : |(l.map f).sum| ≤ ∑ k : Fin l.length, |f (l.get k)| := by
    rw [← sum_get' l f]
    exact Finset.abs_sum_le_sum_abs _ _
  calc |(l.map f).sum| ^ p ≤ (∑ k : Fin l.length, |f (l.get k)|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h1 h0
    _ ≤ ((Finset.univ : Finset (Fin l.length)).card : ℝ) ^ (p - 1) *
        ∑ k : Fin l.length, |f (l.get k)| ^ p :=
        Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun k => f (l.get k)) hp
    _ = _ := by
        rw [Finset.card_univ, Fintype.card_fin, sum_get' l (fun x => |f x| ^ p)]

/-- Exchange of a finite sum and a list sum. -/
lemma sum_list_comm {α : Type*} (s : Finset ℤ) (l : List α) (f : α → ℤ → ℝ) :
    ∑ y ∈ s, (l.map fun x => f x y).sum = (l.map fun x => ∑ y ∈ s, f x y).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

/-- The difference of two list sums. -/
lemma list_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; linarith

/-- A normalized norm bound gives a bound on the `s`-th moment. -/
lemma sum_le_of_avgNorm_le {E : Finset ℤ} {F : ℤ → ℝ} {s c : ℝ} (hs : 0 < s)
    (h : avgNorm E s F ≤ c) : ∑ y ∈ E, |F y| ^ s ≤ c ^ s * E.card := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  have hcard : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  unfold avgNorm at h
  have h0 : 0 ≤ (E.card : ℝ)⁻¹ * ∑ x ∈ E, |F x| ^ s :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h hs.le
  rw [← Real.rpow_mul h0, one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one] at h1
  rw [inv_mul_le_iff₀ hcard] at h1
  linarith

/-- `lam^w C₀² ≤ a^w` for `lam = a / C₀²`. -/
lemma lam_rpow_le {a C₀ w : ℝ} (ha : 0 < a) (hC : 1 ≤ C₀) (hw : 1 ≤ w) :
    (a / C₀ ^ 2) ^ w * C₀ ^ 2 ≤ a ^ w := by
  have hC0 : 0 < C₀ ^ 2 := by positivity
  have h1 : C₀ ^ 2 ≤ (C₀ ^ 2) ^ w := by
    calc C₀ ^ 2 = (C₀ ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (C₀ ^ 2) ^ w := Real.rpow_le_rpow_of_exponent_le (by nlinarith) hw
  rw [Real.div_rpow ha.le hC0.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : 0 < a ^ w := Real.rpow_pos_of_pos ha w
  nlinarith

/-- The exponent arithmetic of the `w`-estimate of display (nu). -/
lemma nu1_arith {t T a C₀ w ρ N : ℝ} (ht : 1 ≤ t) (hT : T ≤ t) (hTa : a⁻¹ ^ 2 ≤ T)
    (ha : 0 < a) (ha1 : a ≤ 1) (hC : 1 ≤ C₀) (hw1 : 1 < w) (hw2 : w < 2) (hρ : 0 ≤ ρ)
    (hN : 0 ≤ N) :
    t ^ (w - 1) * (T * t) * ((a / C₀ ^ 2) ^ w * (ρ ^ w * (C₀ ^ 2 / a ^ 2 * N))) ≤
      (t ^ 4 * ρ) ^ w * N := by
  have hlam := lam_rpow_le ha hC hw1.le
  have hρw : 0 ≤ ρ ^ w := Real.rpow_nonneg hρ _
  have hT0 : 0 ≤ T := le_trans (by positivity) hTa
  have haw : a ^ w ≤ 1 := Real.rpow_le_one ha.le ha1 (by linarith)
  have hinv : a⁻¹ ^ 2 = 1 / a ^ 2 := by rw [inv_pow, one_div]
  -- the inner factor
  have h1 : (a / C₀ ^ 2) ^ w * (C₀ ^ 2 / a ^ 2) ≤ T := by
    calc (a / C₀ ^ 2) ^ w * (C₀ ^ 2 / a ^ 2) = ((a / C₀ ^ 2) ^ w * C₀ ^ 2) / a ^ 2 := by ring
      _ ≤ a ^ w / a ^ 2 := by gcongr
      _ ≤ 1 / a ^ 2 := by gcongr
      _ ≤ T := by rw [← hinv]; exact hTa
  have h2 : (a / C₀ ^ 2) ^ w * (ρ ^ w * (C₀ ^ 2 / a ^ 2 * N)) ≤ T * (ρ ^ w * N) := by
    calc (a / C₀ ^ 2) ^ w * (ρ ^ w * (C₀ ^ 2 / a ^ 2 * N))
        = ((a / C₀ ^ 2) ^ w * (C₀ ^ 2 / a ^ 2)) * (ρ ^ w * N) := by ring
      _ ≤ T * (ρ ^ w * N) := by gcongr
  have ht0 : 0 < t := by linarith
  have h3 : t ^ (w - 1) * (T * t) * (T * (ρ ^ w * N)) ≤ t ^ (w + 2) * (ρ ^ w * N) := by
    have e1 : t ^ (w + 2) = t ^ (w - 1) * t * t * t := by
      rw [show w + 2 = (w - 1) + 1 + 1 + 1 by ring, Real.rpow_add ht0, Real.rpow_add ht0,
        Real.rpow_add ht0, Real.rpow_one]
    rw [e1]
    have : 0 ≤ ρ ^ w * N := mul_nonneg hρw hN
    have h4 : T * T ≤ t * t := mul_le_mul hT hT hT0 ht0.le
    have h5 : 0 ≤ t ^ (w - 1) * t := by positivity
    calc t ^ (w - 1) * (T * t) * (T * (ρ ^ w * N))
        = (t ^ (w - 1) * t) * ((T * T) * (ρ ^ w * N)) := by ring
      _ ≤ (t ^ (w - 1) * t) * ((t * t) * (ρ ^ w * N)) := by gcongr
      _ = _ := by ring
  have h6 : t ^ (w + 2) ≤ (t ^ 4) ^ w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith)
  calc t ^ (w - 1) * (T * t) * ((a / C₀ ^ 2) ^ w * (ρ ^ w * (C₀ ^ 2 / a ^ 2 * N)))
      ≤ t ^ (w - 1) * (T * t) * (T * (ρ ^ w * N)) := by
        gcongr
    _ ≤ t ^ (w + 2) * (ρ ^ w * N) := h3
    _ ≤ (t ^ 4) ^ w * (ρ ^ w * N) := by gcongr
    _ = (t ^ 4 * ρ) ^ w * N := by
        rw [Real.mul_rpow (by positivity) hρ]; ring

/-- The exponent arithmetic of the `r`-estimate of display (nu). -/
lemma nu2_arith {t T a C₀ r Z N : ℝ} (ht : 1 ≤ t) (hT : T ≤ t)
    (ha : 0 < a) (ha1 : a ≤ 1) (hC : 1 ≤ C₀) (hr : 2 ≤ r) (hZ : 0 ≤ Z)
    (hN : 0 ≤ N) (hT0 : 0 ≤ T) :
    t ^ (r - 1) * (T * t) * ((a / C₀ ^ 2) ^ r * (Z ^ r * (C₀ ^ 2 / a ^ 2 * N))) ≤
      (t ^ 2 * Z) ^ r * N := by
  have hlam := lam_rpow_le ha hC (by linarith : 1 ≤ r)
  have ht0 : 0 < t := by linarith
  have hZr : 0 ≤ Z ^ r := Real.rpow_nonneg hZ _
  have har : a ^ r ≤ a ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha ha1 hr
  have h1 : (a / C₀ ^ 2) ^ r * (C₀ ^ 2 / a ^ 2) ≤ 1 := by
    calc (a / C₀ ^ 2) ^ r * (C₀ ^ 2 / a ^ 2) = ((a / C₀ ^ 2) ^ r * C₀ ^ 2) / a ^ 2 := by ring
      _ ≤ a ^ r / a ^ 2 := by gcongr
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        simpa using har
  have h2 : (a / C₀ ^ 2) ^ r * (Z ^ r * (C₀ ^ 2 / a ^ 2 * N)) ≤ Z ^ r * N := by
    calc (a / C₀ ^ 2) ^ r * (Z ^ r * (C₀ ^ 2 / a ^ 2 * N))
        = ((a / C₀ ^ 2) ^ r * (C₀ ^ 2 / a ^ 2)) * (Z ^ r * N) := by ring
      _ ≤ 1 * (Z ^ r * N) := by gcongr
      _ = _ := one_mul _
  have h3 : t ^ (r - 1) * (T * t) * (Z ^ r * N) ≤ t ^ (r + 1) * (Z ^ r * N) := by
    have e1 : t ^ (r + 1) = t ^ (r - 1) * t * t := by
      rw [show r + 1 = (r - 1) + 1 + 1 by ring, Real.rpow_add ht0, Real.rpow_add ht0,
        Real.rpow_one]
    rw [e1]
    have : 0 ≤ Z ^ r * N := mul_nonneg hZr hN
    have h5 : 0 ≤ t ^ (r - 1) * t := by positivity
    calc t ^ (r - 1) * (T * t) * (Z ^ r * N) = (t ^ (r - 1) * t) * (T * (Z ^ r * N)) := by ring
      _ ≤ (t ^ (r - 1) * t) * (t * (Z ^ r * N)) := by gcongr
      _ = _ := by ring
  have h6 : t ^ (r + 1) ≤ (t ^ 2) ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith)
  calc t ^ (r - 1) * (T * t) * ((a / C₀ ^ 2) ^ r * (Z ^ r * (C₀ ^ 2 / a ^ 2 * N)))
      ≤ t ^ (r - 1) * (T * t) * (Z ^ r * N) := by gcongr
    _ ≤ t ^ (r + 1) * (Z ^ r * N) := h3
    _ ≤ (t ^ 2) ^ r * (Z ^ r * N) := by gcongr
    _ = (t ^ 2 * Z) ^ r * N := by rw [Real.mul_rpow (by positivity) hZ]; ring

end OneIncModel

end MultilinearJumps

end
