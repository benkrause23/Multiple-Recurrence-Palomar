module

public import MultipleRecurrence.Analysis.Bohr
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.RCLike.Basic

/-! # The smoothed-average bound

Counting Fourier transform on `ZMod N`, counting convolution, the smoothing kernel
`(m_X * m_{-X})^{*l}` and the bound on the change of the smoothed average under translation
(Appendix A, last step of Lemma `localap`). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

/-- Counting Fourier transform `û(k) = Σ_x u(x) conj(e(kx/N))` (source line 1139). -/
noncomputable def cfourier (N : ℕ) [NeZero N] (u : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ x, u x * (starRingEnd ℂ) (zchar N k x)

/-- Counting convolution `(u * v)(x) = Σ_y u(y) v(x − y)` (source line 1113). -/
noncomputable def cconv (N : ℕ) [NeZero N] (u v : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ y, u y * v (x - y)

/-- The uniform probability `m_S = 1_S/|S|` on a nonempty set (source line 1113). -/
noncomputable def unifProb (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (x : ZMod N) : ℂ :=
  if x ∈ S then ((S.card : ℂ))⁻¹ else 0

/-- The `l`-fold convolution power `(m_X * m_{−X})^{*l}`, with the 0-fold power the point mass
at 0. -/
noncomputable def smoothingKernel (N : ℕ) [NeZero N] (X : Finset (ZMod N)) : ℕ → ZMod N → ℂ
  | 0 => fun x ↦ if x = 0 then 1 else 0
  | l + 1 => cconv N (cconv N (unifProb N X) (unifProb N (X.image Neg.neg)))
      (smoothingKernel N X l)

namespace Smoothing

variable {N : ℕ} [NeZero N]

lemma zchar_eq_std (k x : ZMod N) : zchar N k x = ZMod.stdAddChar (k * x) := by
  rw [Bohr.zchar_eq, Bohr.psi, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma norm_zchar (k x : ZMod N) : ‖zchar N k x‖ = 1 := by
  rw [Bohr.zchar_eq]; exact Bohr.norm_psi _

lemma zchar_add (k x y : ZMod N) : zchar N k (x + y) = zchar N k x * zchar N k y := by
  simp only [zchar_eq_std, mul_add, AddChar.map_add_eq_mul]

lemma zchar_zero_right (k : ZMod N) : zchar N k 0 = 1 := by
  simp [zchar_eq_std]

lemma zchar_neg_right (k x : ZMod N) : zchar N k (-x) = (starRingEnd ℂ) (zchar N k x) := by
  simp only [zchar_eq_std, mul_neg]
  exact AddChar.map_neg_eq_conj _ _

lemma sum_zchar_right (k : ZMod N) :
    ∑ x, zchar N k x = if k = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod N) ℂ)) k
    (ZMod.isPrimitive_stdAddChar N)
  simp_rw [zchar_eq_std, mul_comm k]
  rw [h, ZMod.card]
  split_ifs <;> simp

lemma sum_zchar_left (x : ZMod N) :
    ∑ k, zchar N k x = if x = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod N) ℂ)) x
    (ZMod.isPrimitive_stdAddChar N)
  simp_rw [zchar_eq_std]
  rw [h, ZMod.card]
  split_ifs <;> simp

lemma cfourier_inversion (u : ZMod N → ℂ) (x : ZMod N) :
    u x = (N : ℂ)⁻¹ * ∑ k, cfourier N u k * zchar N k x := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h : ∑ k, cfourier N u k * zchar N k x = N * u x := by
    simp only [cfourier, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ y, ∑ k, u y * (starRingEnd ℂ) (zchar N k y) * zchar N k x =
        u y * (if x - y = 0 then (N : ℂ) else 0) := by
      intro y
      rw [← sum_zchar_left (x - y), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_eq_add_neg, zchar_add, zchar_neg_right]
      ring
    simp_rw [this]
    simp [sub_eq_zero, mul_comm]
  rw [h]
  field_simp

lemma sum_cfourier_mul (u : ZMod N → ℂ) (x : ZMod N) :
    ∑ k, cfourier N u k * zchar N k x = N * u x := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have := cfourier_inversion u x
  field_simp at this
  rw [← this, mul_comm]

lemma parseval_aux (u : ZMod N → ℂ) :
    ∑ k, cfourier N u k * (starRingEnd ℂ) (cfourier N u k) =
      N * ∑ x, u x * (starRingEnd ℂ) (u x) := by
  have hc : ∀ k, (starRingEnd ℂ) (cfourier N u k) =
      ∑ x, (starRingEnd ℂ) (u x) * zchar N k x := by
    intro k
    simp [cfourier, map_sum, map_mul]
  have h1 : ∀ k, cfourier N u k * (starRingEnd ℂ) (cfourier N u k) =
      ∑ x, (starRingEnd ℂ) (u x) * (cfourier N u k * zchar N k x) := by
    intro k
    rw [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, sum_cfourier_mul]
  ring

lemma parseval (u : ZMod N → ℂ) :
    ∑ k, ‖cfourier N u k‖ ^ 2 = N * ∑ x, ‖u x‖ ^ 2 := by
  have h := parseval_aux u
  apply Complex.ofReal_injective
  push_cast
  simpa [Complex.mul_conj'] using h

lemma cfourier_cconv (u v : ZMod N → ℂ) (k : ZMod N) :
    cfourier N (cconv N u v) k = cfourier N u k * cfourier N v k := by
  simp only [cfourier, cconv, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => ?_)
  have : zchar N k x = zchar N k y * zchar N k (x - y) := by
    rw [← zchar_add]; congr 1; ring
  simp only [Equiv.subRight_apply]
  rw [this, map_mul]
  ring

lemma cfourier_unifProb (S : Finset (ZMod N)) (k : ZMod N) :
    cfourier N (unifProb N S) k = (starRingEnd ℂ) ((S.card : ℂ)⁻¹ * ∑ x ∈ S, zchar N k x) := by
  rw [map_mul, map_sum, map_inv₀, Complex.conj_natCast]
  simp [cfourier, unifProb, ite_mul, Finset.mul_sum]

lemma norm_cfourier_unifProb (S : Finset (ZMod N)) (k : ZMod N) :
    ‖cfourier N (unifProb N S) k‖ = (S.card : ℝ)⁻¹ * ‖∑ x ∈ S, zchar N k x‖ := by
  rw [cfourier_unifProb, RCLike.norm_conj, norm_mul]
  simp

lemma norm_cfourier_unifProb_le (S : Finset (ZMod N)) (k : ZMod N) :
    ‖cfourier N (unifProb N S) k‖ ≤ 1 := by
  rw [norm_cfourier_unifProb]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have : ‖∑ x ∈ S, zchar N k x‖ ≤ S.card := by
      calc ‖∑ x ∈ S, zchar N k x‖ ≤ ∑ x ∈ S, ‖zchar N k x‖ := norm_sum_le _ _
        _ = S.card := by simp [norm_zchar]
    calc (S.card : ℝ)⁻¹ * ‖∑ x ∈ S, zchar N k x‖ ≤ (S.card : ℝ)⁻¹ * S.card :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := inv_mul_cancel₀ hc.ne'

lemma cfourier_unifProb_neg (X : Finset (ZMod N)) (k : ZMod N) :
    cfourier N (unifProb N (X.image Neg.neg)) k =
      (starRingEnd ℂ) (cfourier N (unifProb N X) k) := by
  rw [cfourier_unifProb, cfourier_unifProb, Complex.conj_conj,
    Finset.card_image_of_injective _ neg_injective,
    Finset.sum_image (fun a _ b _ h => neg_injective h)]
  simp [zchar_neg_right, map_sum, map_mul]

lemma cfourier_delta (k : ZMod N) :
    cfourier N (fun x : ZMod N ↦ if x = 0 then (1 : ℂ) else 0) k = 1 := by
  simp [cfourier, zchar_zero_right]

lemma cfourier_smoothingKernel (X : Finset (ZMod N)) (l : ℕ) (k : ZMod N) :
    cfourier N (smoothingKernel N X l) k =
      ((‖cfourier N (unifProb N X) k‖ ^ 2 : ℝ) : ℂ) ^ l := by
  induction l with
  | zero => simpa [smoothingKernel] using cfourier_delta k
  | succ l ih =>
    simp only [smoothingKernel]
    rw [cfourier_cconv, cfourier_cconv, ih, cfourier_unifProb_neg, pow_succ, mul_comm _ (_ ^ l)]
    congr 1
    rw [Complex.mul_conj']
    push_cast
    ring

lemma cfourier_G (A₂ K X : Finset (ZMod N)) (l : ℕ) (k : ZMod N) :
    cfourier N (cconv N (cconv N (unifProb N A₂) (fun x ↦ if x ∈ K then 1 else 0))
      (smoothingKernel N X l)) k =
      cfourier N (unifProb N A₂) k * cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k *
        ((‖cfourier N (unifProb N X) k‖ ^ 2 : ℝ) : ℂ) ^ l := by
  rw [cfourier_cconv, cfourier_cconv, cfourier_smoothingKernel]

lemma diff_formula (u : ZMod N → ℂ) (A : Finset (ZMod N)) (s t : ZMod N) :
    ∑ a ∈ A, u (s + a + t) - ∑ a ∈ A, u (s + a) =
      (N : ℂ)⁻¹ * ∑ k, cfourier N u k *
        (zchar N k s * (zchar N k t - 1) * ∑ a ∈ A, zchar N k a) := by
  rw [← Finset.sum_sub_distrib]
  have : ∀ a ∈ A, u (s + a + t) - u (s + a) =
      (N : ℂ)⁻¹ * ∑ k, cfourier N u k * (zchar N k s * (zchar N k t - 1) * zchar N k a) := by
    intro a _
    rw [cfourier_inversion u (s + a + t), cfourier_inversion u (s + a), ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zchar_add, zchar_add]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

lemma sq_sum_unifProb (S : Finset (ZMod N)) :
    ∑ x, ‖unifProb N S x‖ ^ 2 = S.card * (S.card : ℝ)⁻¹ ^ 2 := by
  have : ∀ x, ‖unifProb N S x‖ ^ 2 = if x ∈ S then (S.card : ℝ)⁻¹ ^ 2 else 0 := by
    intro x
    unfold unifProb
    split_ifs <;> simp
  simp_rw [this]
  simp [Finset.sum_ite_mem]

lemma sq_sum_indicator (K : Finset (ZMod N)) :
    ∑ x, ‖(if x ∈ K then (1 : ℂ) else 0)‖ ^ 2 = K.card := by
  have : ∀ x : ZMod N, ‖(if x ∈ K then (1 : ℂ) else 0)‖ ^ 2 = if x ∈ K then 1 else 0 := by
    intro x
    split_ifs <;> simp
  simp_rw [this]
  simp [Finset.sum_ite_mem]

lemma cs_bound (A K : Finset (ZMod N)) (hA : A.Nonempty) :
    ∑ k, ‖cfourier N (unifProb N A) k‖ *
        ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ ≤
      N * Real.sqrt (K.card / A.card) := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := parseval (unifProb N A)
  have h2 := parseval (fun x : ZMod N ↦ if x ∈ K then (1 : ℂ) else 0)
  rw [sq_sum_unifProb] at h1
  rw [sq_sum_indicator] at h2
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k ↦ ‖cfourier N (unifProb N A) k‖)
    (fun k ↦ ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖)
  simp only [h1, h2] at cs
  have hq : 0 ≤ (K.card : ℝ) / A.card := by positivity
  have hS : 0 ≤ ∑ k, ‖cfourier N (unifProb N A) k‖ *
        ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hR : (N : ℝ) * Real.sqrt (K.card / A.card) ≥ 0 := by positivity
  refine le_of_sq_le_sq ?_ hR
  rw [mul_pow, Real.sq_sqrt hq]
  refine cs.trans (le_of_eq ?_)
  field_simp

end Smoothing

open Smoothing in
theorem smoothed_average_change (N : ℕ) [NeZero N] (A₁ A₂ K X : Finset (ZMod N))
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hX : X.Nonempty) (l : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (t : ZMod N) (ht : ∀ k, (1 : ℝ) / 2 ≤ ‖cfourier N (unifProb N X) k‖ → ‖1 - zchar N k t‖ ≤ δ)
    (s : ZMod N) :
    let G := cconv N (cconv N (unifProb N A₂) (fun x ↦ if x ∈ K then 1 else 0))
      (smoothingKernel N X l)
    ‖(A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, G (s + a + t) - (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, G (s + a)‖ ≤
      (δ + 2 * (4 : ℝ)⁻¹ ^ l) * Real.sqrt (K.card / A₁.card) := by
  intro G
  have _ := hA₂
  have _ := hX
  have hc : (0 : ℝ) < A₁.card := by exact_mod_cast hA₁.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set C : ℝ := δ + 2 * (4 : ℝ)⁻¹ ^ l with hC
  have hC0 : 0 ≤ C := by positivity
  have hG : ∀ k, cfourier N G k =
      cfourier N (unifProb N A₂) k * cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k *
        ((‖cfourier N (unifProb N X) k‖ ^ 2 : ℝ) : ℂ) ^ l := fun k ↦ cfourier_G A₂ K X l k
  -- pointwise bound
  have hpt : ∀ k, ‖cfourier N G k * (zchar N k s * (zchar N k t - 1) * ∑ a ∈ A₁, zchar N k a)‖ ≤
      C * (‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ *
        (A₁.card * ‖cfourier N (unifProb N A₁) k‖)) := by
    intro k
    have hW : ‖∑ a ∈ A₁, zchar N k a‖ = A₁.card * ‖cfourier N (unifProb N A₁) k‖ := by
      rw [norm_cfourier_unifProb, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [norm_mul, norm_mul, norm_mul, norm_zchar, one_mul, hW, hG, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    set f := ‖cfourier N (unifProb N X) k‖ with hf
    have hf1 : f ≤ 1 := norm_cfourier_unifProb_le X k
    have hf0 : 0 ≤ f := norm_nonneg _
    have hA2 := norm_cfourier_unifProb_le A₂ k
    have hKn : 0 ≤ ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ := norm_nonneg _
    have hAn : 0 ≤ ‖cfourier N (unifProb N A₁) k‖ := norm_nonneg _
    have hD : 0 ≤ ‖zchar N k t - 1‖ := norm_nonneg _
    have hfl : (f ^ 2) ^ l ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
    have hmain : ‖cfourier N (unifProb N A₂) k‖ * ‖cfourier N (fun x ↦ if x ∈ K then
        (1 : ℂ) else 0) k‖ * (f ^ 2) ^ l * ‖zchar N k t - 1‖ ≤
        C * ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ := by
      have hK' : ‖cfourier N (unifProb N A₂) k‖ * ‖cfourier N (fun x ↦ if x ∈ K then
          (1 : ℂ) else 0) k‖ * (f ^ 2) ^ l ≤
          ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ := by
        calc _ ≤ 1 * ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ * 1 := by
              gcongr
          _ = _ := by ring
      by_cases hcase : (1 : ℝ) / 2 ≤ f
      · have h1 := ht k hcase
        rw [norm_sub_rev] at h1
        calc _ ≤ ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ * δ := by
              exact mul_le_mul hK' h1 hD hKn
          _ ≤ C * ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ := by
              rw [hC]; nlinarith [mul_nonneg hKn (by positivity : (0 : ℝ) ≤ 2 * (4 : ℝ)⁻¹ ^ l)]
      · push Not at hcase
        have hf2 : f ^ 2 ≤ (4 : ℝ)⁻¹ := by nlinarith
        have hfl2 : (f ^ 2) ^ l ≤ (4 : ℝ)⁻¹ ^ l := pow_le_pow_left₀ (by positivity) hf2 l
        have hd2 : ‖zchar N k t - 1‖ ≤ 2 := by
          calc ‖zchar N k t - 1‖ ≤ ‖zchar N k t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_zchar]; norm_num
        calc _ ≤ (‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ * (4 : ℝ)⁻¹ ^ l) * 2 := by
              apply mul_le_mul _ hd2 hD (by positivity)
              calc _ ≤ 1 * ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ *
                    (4 : ℝ)⁻¹ ^ l := by gcongr
                _ = _ := by ring
          _ ≤ C * ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ := by
              rw [hC]; nlinarith [mul_nonneg hKn hδ]
    have hApos : (0 : ℝ) ≤ A₁.card := hc.le
    calc _ = (‖cfourier N (unifProb N A₂) k‖ * ‖cfourier N (fun x ↦ if x ∈ K then
        (1 : ℂ) else 0) k‖ * (f ^ 2) ^ l * ‖zchar N k t - 1‖) *
          (A₁.card * ‖cfourier N (unifProb N A₁) k‖) := by ring
      _ ≤ (C * ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖) *
          (A₁.card * ‖cfourier N (unifProb N A₁) k‖) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = _ := by ring
  have hsum : ‖∑ k, cfourier N G k * (zchar N k s * (zchar N k t - 1) * ∑ a ∈ A₁, zchar N k a)‖ ≤
      C * A₁.card * ∑ k, ‖cfourier N (unifProb N A₁) k‖ *
        ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k, C * A₁.card * (‖cfourier N (unifProb N A₁) k‖ *
        ‖cfourier N (fun x ↦ if x ∈ K then (1 : ℂ) else 0) k‖) :=
          Finset.sum_le_sum fun k _ ↦ (hpt k).trans (le_of_eq (by ring))
      _ = _ := by rw [← Finset.mul_sum]
  have hcs := cs_bound A₁ K hA₁
  rw [← mul_sub, diff_formula G A₁ s t, norm_mul, norm_mul, norm_inv, norm_inv,
    Complex.norm_natCast, Complex.norm_natCast]
  have hfin : (A₁.card : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ‖∑ k, cfourier N G k *
      (zchar N k s * (zchar N k t - 1) * ∑ a ∈ A₁, zchar N k a)‖) ≤
      (A₁.card : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (C * A₁.card * (N * Real.sqrt (K.card / A₁.card)))) := by
    gcongr
    exact hsum.trans (by gcongr)
  refine hfin.trans (le_of_eq ?_)
  field_simp

end MultilinearJumps

end
