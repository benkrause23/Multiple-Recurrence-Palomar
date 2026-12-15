module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Basic
public import MultipleRecurrence.Basic.Norms

/-! # Three elementary estimates

A prime between `n` and `2n`, the truncation estimates for the unbounded dual, and the tail
bound for the clipped function in the comparison lemma. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace Elementary

lemma avgNorm_nonneg_aux {α : Type u} (E : Finset α) {s : ℝ} (F : α → ℝ) :
    0 ≤ (E.card : ℝ)⁻¹ * ∑ x ∈ E, |F x| ^ s := by
  have : 0 ≤ ∑ x ∈ E, |F x| ^ s := Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  positivity

lemma avgNorm_smul {α : Type u} (E : Finset α) {s : ℝ} (hs : 0 < s) (c : ℝ) (F : α → ℝ) :
    avgNorm E s (fun x ↦ c * F x) = |c| * avgNorm E s F := by
  unfold avgNorm
  have h1 : ∑ x ∈ E, |c * F x| ^ s = |c| ^ s * ∑ x ∈ E, |F x| ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [h1, ← mul_assoc, mul_comm (E.card : ℝ)⁻¹, mul_assoc,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (avgNorm_nonneg_aux E F), ← Real.rpow_mul
      (abs_nonneg _)]
  rw [mul_one_div_cancel hs.ne', Real.rpow_one]

lemma avgNorm_add_le {α : Type u} (E : Finset α) {s : ℝ} (hs : 1 ≤ s) (f g : α → ℝ) :
    avgNorm E s (fun x ↦ f x + g x) ≤ avgNorm E s f + avgNorm E s g := by
  unfold avgNorm
  have hc : 0 ≤ (E.card : ℝ)⁻¹ := by positivity
  have hsum : ∀ F : α → ℝ, 0 ≤ ∑ x ∈ E, |F x| ^ s := fun F =>
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.mul_rpow hc (hsum _), Real.mul_rpow hc (hsum f), Real.mul_rpow hc (hsum g), ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.Lp_add_le E f g hs) (Real.rpow_nonneg hc _)

lemma avgNorm_le_of {α : Type u} (E : Finset α) {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (F : α → ℝ) (h : (E.card : ℝ)⁻¹ * ∑ x ∈ E, |F x| ^ s ≤ B ^ s) : avgNorm E s F ≤ B := by
  unfold avgNorm
  calc _ ≤ (B ^ s) ^ (1 / s) := Real.rpow_le_rpow (avgNorm_nonneg_aux E F) h (by positivity)
    _ = B := by
      rw [← Real.rpow_mul hB, mul_one_div_cancel hs.ne', Real.rpow_one]

lemma pow_avg_le {α : Type u} (E : Finset α) {s B : ℝ} (hs : 0 < s) (_hB : 0 ≤ B)
    (F : α → ℝ) (h : avgNorm E s F ≤ B) : (E.card : ℝ)⁻¹ * ∑ x ∈ E, |F x| ^ s ≤ B ^ s := by
  unfold avgNorm at h
  have := Real.rpow_le_rpow (Real.rpow_nonneg (avgNorm_nonneg_aux E F) _) h hs.le
  rwa [← Real.rpow_mul (avgNorm_nonneg_aux E F), one_div_mul_cancel hs.ne', Real.rpow_one] at this

end Elementary

theorem exists_prime_between (n : ℕ) (hn : 2 ≤ n) : ∃ p, p.Prime ∧ n < p ∧ p < 2 * n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, h1, lt_of_le_of_ne h2 ?_⟩
  rintro rfl
  have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 ⟨n, rfl⟩)
  omega

theorem truncation_estimates {α : Type u} (E : Finset α) (hE : E.Nonempty) {s w M a : ℝ}
    (hs : 1 ≤ s) (hsw : s ≤ w) (hM : 1 ≤ M) (ha : 0 ≤ a) (F W : α → ℝ)
    (hF : avgNorm E w F ≤ 1) (hW : avgNorm E s W ≤ 1) :
    avgNorm E 1 (fun x ↦ F x - M * (M⁻¹ * max (-M) (min (F x) M))) ≤ M ^ (1 - w) ∧
      avgNorm E s (fun x ↦ (a * W x + (if M < |F x| then |F x| else 0)) / M) ≤
        a / M + M ^ (-w / s) := by
  have _ := hE
  have hM0 : 0 < M := by linarith
  have hs0 : 0 < s := by linarith
  have hw1 : 1 ≤ w := hs.trans hsw
  have hw0 : 0 < w := by linarith
  have hA : (E.card : ℝ)⁻¹ * ∑ x ∈ E, |F x| ^ w ≤ 1 := by
    simpa using Elementary.pow_avg_le E hw0 zero_le_one F hF
  have hcpos : 0 ≤ (E.card : ℝ)⁻¹ := by positivity
  constructor
  · refine Elementary.avgNorm_le_of E one_pos (by positivity) _ ?_
    simp only [Real.rpow_one]
    have key : ∀ x ∈ E, |F x - M * (M⁻¹ * max (-M) (min (F x) M))| ≤ M ^ (1 - w) * |F x| ^ w := by
      intro x _
      rw [← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul]
      by_cases hx : M < |F x|
      · have h1 : |F x - max (-M) (min (F x) M)| ≤ |F x| := by
          rcases le_or_gt 0 (F x) with h | h
          · rw [abs_of_nonneg h] at hx ⊢
            have : max (-M) (min (F x) M) = M := by
              rw [min_eq_right hx.le]; exact max_eq_right (by linarith)
            rw [this, abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg h] at hx ⊢
            have : max (-M) (min (F x) M) = -M := by
              rw [min_eq_left (by linarith)]; exact max_eq_left (by linarith)
            rw [this, abs_of_nonpos (by linarith)]; linarith
        have h2 : |F x| ≤ M ^ (1 - w) * |F x| ^ w := by
          have hpos : 0 < |F x| := by linarith
          have h3 : M ^ (1 - w) ≥ |F x| ^ (1 - w) :=
            Real.rpow_le_rpow_of_nonpos hM0 hx.le (by linarith)
          calc |F x| = |F x| ^ (1 - w) * |F x| ^ w := by
                rw [← Real.rpow_add hpos]; simp
            _ ≤ _ := by gcongr
        exact h1.trans h2
      · rw [not_lt] at hx
        have : F x - max (-M) (min (F x) M) = 0 := by
          rw [min_eq_left (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]; ring
        rw [this, abs_zero]
        positivity
    calc _ ≤ (E.card : ℝ)⁻¹ * ∑ x ∈ E, M ^ (1 - w) * |F x| ^ w := by
          gcongr with x hx; exact key x hx
      _ = M ^ (1 - w) * ((E.card : ℝ)⁻¹ * ∑ x ∈ E, |F x| ^ w) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ M ^ (1 - w) * 1 := by gcongr
      _ = _ := mul_one _
  · have hfun : (fun x ↦ (a * W x + (if M < |F x| then |F x| else 0)) / M) =
        fun x ↦ (a / M) * W x + M⁻¹ * (if M < |F x| then |F x| else 0) := by
      funext x; field_simp
    rw [hfun]
    refine (Elementary.avgNorm_add_le E hs _ _).trans (add_le_add ?_ ?_)
    · rw [Elementary.avgNorm_smul E hs0, abs_of_nonneg (by positivity)]
      calc _ ≤ a / M * 1 := by gcongr
        _ = _ := mul_one _
    · rw [Elementary.avgNorm_smul E hs0, abs_of_pos (inv_pos.2 hM0)]
      have hT : avgNorm E s (fun x ↦ if M < |F x| then |F x| else 0) ≤ M ^ ((s - w) / s) := by
        refine Elementary.avgNorm_le_of E hs0 (by positivity) _ ?_
        rw [← Real.rpow_mul hM0.le, div_mul_cancel₀ _ hs0.ne']
        have key : ∀ x ∈ E, |(if M < |F x| then |F x| else 0)| ^ s ≤ M ^ (s - w) * |F x| ^ w := by
          intro x _
          by_cases hx : M < |F x|
          · simp only [hx, ite_true, abs_abs]
            have hpos : 0 < |F x| := by linarith
            have h3 : M ^ (s - w) ≥ |F x| ^ (s - w) :=
              Real.rpow_le_rpow_of_nonpos hM0 hx.le (by linarith)
            calc |F x| ^ s = |F x| ^ (s - w) * |F x| ^ w := by
                  rw [← Real.rpow_add hpos]; simp
              _ ≤ _ := by gcongr
          · simp only [hx, ite_false, abs_zero]
            rw [Real.zero_rpow hs0.ne']
            positivity
        calc _ ≤ (E.card : ℝ)⁻¹ * ∑ x ∈ E, M ^ (s - w) * |F x| ^ w := by
              gcongr with x hx; exact key x hx
          _ = M ^ (s - w) * ((E.card : ℝ)⁻¹ * ∑ x ∈ E, |F x| ^ w) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ M ^ (s - w) * 1 := by gcongr
          _ = _ := mul_one _
      calc M⁻¹ * _ ≤ M⁻¹ * M ^ ((s - w) / s) := by gcongr
        _ = M ^ (-w / s) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hM0]
          congr 1
          field_simp
          ring

namespace Elementary

lemma exp_le_one_div_twenty : Real.exp (-10) ≤ 1 / 20 := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have : Real.exp 10 = Real.exp 5 * Real.exp 5 := by rw [← Real.exp_add]; norm_num
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith

end Elementary

theorem clipping_tail_bound {G : Type u} [AddCommGroup G] [Fintype G] {p β ε : ℝ}
    (hp : 0 ≤ p) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (f J g S : G → ℝ) (hJ0 : ∀ y, 0 ≤ J y) (hJ : ∀ y, J y ≤ Real.exp p)
    (hg0 : ∀ y, 0 ≤ g y) (hg : avgNorm Finset.univ (1 + β) g ≤ Real.exp p)
    (hS0 : ∀ y, 0 ≤ S y) (hS1 : ∀ y, S y ≤ 1) (h : G) :
    0 ≤ (Fintype.card G : ℝ)⁻¹ * ∑ y, ((f y - (1 + ε) * min (g y) (Real.exp (10 * (p + 1) / β)))
        - (f y - (1 + ε) * g y)) * J (y + h) * S y ∧
      (Fintype.card G : ℝ)⁻¹ * ∑ y, ((f y - (1 + ε) * min (g y) (Real.exp (10 * (p + 1) / β)))
        - (f y - (1 + ε) * g y)) * J (y + h) * S y ≤
        2 * Real.exp ((2 + β) * p - β * (10 * (p + 1) / β)) ∧
      2 * Real.exp ((2 + β) * p - β * (10 * (p + 1) / β)) ≤ Real.exp (-p) / 10 := by
  set T : ℝ := Real.exp (10 * (p + 1) / β) with hT
  set K : ℝ := Real.exp (10 * (p + 1)) with hK
  have hTpos : 0 < T := Real.exp_pos _
  have hKT : T ^ β = K := by
    rw [hT, ← Real.exp_mul, hK]; congr 1; field_simp
  have hcpos : (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ := by
    have : 0 < Fintype.card G := Fintype.card_pos
    positivity
  have hb1 : (0 : ℝ) < 1 + β := by linarith
  have hexpp : 0 < Real.exp p := Real.exp_pos _
  have hA : (Fintype.card G : ℝ)⁻¹ * ∑ y, g y ^ (1 + β) ≤ Real.exp ((1 + β) * p) := by
    have := Elementary.pow_avg_le Finset.univ hb1 hexpp.le g hg
    rw [← Real.exp_mul, mul_comm p] at this
    simpa [Finset.card_univ, abs_of_nonneg (hg0 _)] using this
  -- pointwise
  have hterm : ∀ y, ((f y - (1 + ε) * min (g y) T) - (f y - (1 + ε) * g y)) * J (y + h) * S y
      = (1 + ε) * (g y - min (g y) T) * J (y + h) * S y := fun y => by ring
  have hpt0 : ∀ y, 0 ≤ ((f y - (1 + ε) * min (g y) T) - (f y - (1 + ε) * g y)) * J (y + h) * S y :=
    fun y => by
      rw [hterm]
      have := min_le_left (g y) T
      have := hJ0 (y + h); have := hS0 y
      apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) ‹_›) ‹_›
  have hpt : ∀ y, ((f y - (1 + ε) * min (g y) T) - (f y - (1 + ε) * g y)) * J (y + h) * S y
      ≤ 2 * Real.exp p * K⁻¹ * g y ^ (1 + β) := by
    intro y
    rw [hterm]
    have hgy := hg0 y
    have hJy := hJ (y + h); have hJ0y := hJ0 (y + h)
    have hSy := hS1 y; have hS0y := hS0 y
    have hKpos : 0 < K := Real.exp_pos _
    by_cases hx : g y ≤ T
    · rw [min_eq_left hx]
      simp only [sub_self, mul_zero, zero_mul]
      positivity
    · rw [not_le] at hx
      rw [min_eq_right hx.le]
      have h1 : g y ≤ K⁻¹ * g y ^ (1 + β) := by
        have h2 : K ≤ g y ^ β := by
          rw [← hKT]; exact Real.rpow_le_rpow hTpos.le hx.le hβ0.le
        rw [Real.rpow_add (by linarith), Real.rpow_one, ← mul_assoc, mul_comm K⁻¹, mul_assoc]
        calc g y = g y * (K⁻¹ * K) := by rw [inv_mul_cancel₀ hKpos.ne']; ring
          _ ≤ g y * (K⁻¹ * g y ^ β) := by gcongr
      have h3 : (1 + ε) * (g y - T) * J (y + h) * S y ≤ 2 * Real.exp p * (g y) := by
        have : 0 ≤ g y - T := by linarith
        have e1 : (1 + ε) * (g y - T) ≤ 2 * g y := by nlinarith
        have h2g : 0 ≤ 2 * g y := by linarith
        calc (1 + ε) * (g y - T) * J (y + h) * S y ≤ (2 * g y) * Real.exp p * 1 :=
              mul_le_mul (mul_le_mul e1 hJy hJ0y h2g) hSy hS0y (mul_nonneg h2g hexpp.le)
          _ = _ := by ring
      calc _ ≤ 2 * Real.exp p * (g y) := h3
        _ ≤ 2 * Real.exp p * (K⁻¹ * g y ^ (1 + β)) := by gcongr
        _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · exact mul_nonneg hcpos.le (Finset.sum_nonneg fun y _ => hpt0 y)
  · calc _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ y, 2 * Real.exp p * K⁻¹ * g y ^ (1 + β) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) hcpos.le
      _ = 2 * Real.exp p * K⁻¹ * ((Fintype.card G : ℝ)⁻¹ * ∑ y, g y ^ (1 + β)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 2 * Real.exp p * K⁻¹ * Real.exp ((1 + β) * p) := by gcongr
      _ = _ := by
          have e : Real.exp ((2 + β) * p - β * (10 * (p + 1) / β)) =
              Real.exp p * K⁻¹ * Real.exp ((1 + β) * p) := by
            rw [hK, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
            congr 1
            field_simp
            ring
          rw [e]; ring
  · have hexp : (2 + β) * p - β * (10 * (p + 1) / β) ≤ -p - 10 := by
      have : β * (10 * (p + 1) / β) = 10 * (p + 1) := by field_simp
      rw [this]; nlinarith
    calc 2 * Real.exp ((2 + β) * p - β * (10 * (p + 1) / β))
        ≤ 2 * Real.exp (-p + -10) := by gcongr; linarith
      _ = Real.exp (-p) * (2 * Real.exp (-10)) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (-p) * (2 * (1 / 20)) := by gcongr; exact Elementary.exp_le_one_div_twenty
      _ = _ := by ring

end MultilinearJumps

end
