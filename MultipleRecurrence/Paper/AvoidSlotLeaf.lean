module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Analysis.Maximal

/-! # Lemma `avoid`, one slot: the maximal-function leaves (A2a, A2b, A2c)

(A2a) a progression sum is controlled by the maximal function at every nearby point;
(A2b) `∑_A 𝓜G ≲ ‖G‖₁ (1 + log(‖G‖_∞ |A| / ‖G‖₁))`, by the layer cake formula and the weak
`(1,1)` bound; (A2c) `∑ a_l log(1/a_l) ≤ t log(n/t)`. -/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

/-- (A2c) `∑ a_l log(1/a_l) ≤ t log(n/t)`. -/
theorem sum_mul_log_le {ι : Type} (T : Finset ι) (a : ι → ℝ) (ha : ∀ l ∈ T, 0 < a l)
    (hT : T.Nonempty) :
    ∑ l ∈ T, a l * Real.log (1 / a l) ≤
      (∑ l ∈ T, a l) * Real.log (T.card / ∑ l ∈ T, a l) := by
  set t := ∑ l ∈ T, a l with ht
  have htpos : 0 < t := Finset.sum_pos ha hT
  have hn : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have key : ∀ l ∈ T, a l * Real.log (1 / a l) - a l * Real.log (T.card / t) ≤
      t / T.card - a l := by
    intro l hl
    have hal := ha l hl
    have h1 : Real.log (1 / a l) - Real.log (T.card / t) = Real.log (t / (a l * T.card)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    have h2 := Real.log_le_sub_one_of_pos (show 0 < t / (a l * T.card) by positivity)
    calc a l * Real.log (1 / a l) - a l * Real.log (T.card / t)
        = a l * (Real.log (1 / a l) - Real.log (T.card / t)) := by ring
      _ = a l * Real.log (t / (a l * T.card)) := by rw [h1]
      _ ≤ a l * (t / (a l * T.card) - 1) := mul_le_mul_of_nonneg_left h2 hal.le
      _ = t / T.card - a l := by field_simp
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul] at hsum
  have : (T.card : ℝ) * (t / T.card) = t := by field_simp
  rw [this, ← ht] at hsum
  linarith


namespace AvoidSlot

theorem sum_le_card_mul_maximal (G : ℤ → ℝ) (hG : (Function.support G).Finite)
    (hnn : ∀ y, 0 ≤ G y) (y : ℤ) (R : ℕ) :
    ∑ z ∈ Finset.Icc (y - R) (y + R), G z ≤ (2 * (R : ℝ) + 1) * (maximalFn G y).toReal := by
  have hcard : ((Finset.Icc (y - R) (y + R)).card : ℝ) = 2 * (R : ℝ) + 1 := by
    rw [Int.card_Icc]
    have : (y + R + 1 - (y - R)).toNat = 2 * R + 1 := by omega
    rw [this]; push_cast; ring
  have hle : (∑ z ∈ Finset.Icc (y - R) (y + R), ‖G z‖ₑ) /
      ((Finset.Icc (y - R) (y + R)).card : ENNReal) ≤ maximalFn G y := by
    unfold maximalFn
    exact le_iSup₂_of_le (y - R) (y + R) (le_iSup_of_le (by omega) le_rfl)
  have hpos : ((Finset.Icc (y - R) (y + R)).card : ENNReal) ≠ 0 := by
    have : 0 < (Finset.Icc (y - R) (y + R)).card := by
      rw [Finset.card_pos]; exact ⟨y, by simp⟩
    exact_mod_cast this.ne'
  have hle2 : ∑ z ∈ Finset.Icc (y - R) (y + R), ‖G z‖ₑ ≤
      ((Finset.Icc (y - R) (y + R)).card : ENNReal) * maximalFn G y := by
    rw [mul_comm]
    exact ENNReal.div_le_iff hpos (ENNReal.natCast_ne_top _) |>.1 hle
  have hne := Maximal.maximalFn_ne_top G hG y
  have hsumne : ∑ z ∈ Finset.Icc (y - R) (y + R), ‖G z‖ₑ ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun _ _ => enorm_lt_top).ne
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hne) hle2
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun _ _ => enorm_ne_top)] at h3
  simp only [ENNReal.toReal_natCast] at h3
  rw [hcard] at h3
  refine le_trans (le_of_eq ?_) h3
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnn z), ENNReal.toReal_ofReal (hnn z)]

end AvoidSlot

/-- (A2a) a progression of `L` points through `x` is controlled by `𝓜G(y)` for every `y` near
`x`. -/
theorem sum_progression_le_maximal (G : ℤ → ℝ) (hG : (Function.support G).Finite)
    (hnn : ∀ y, 0 ≤ G y) (x c : ℤ) (hc : c ≠ 0) (L : ℕ) (y : ℤ) :
    ∑ n ∈ Finset.Icc 1 L, G (x + c * n) ≤
      (2 * |(y - x : ℤ)| + 2 * |c| * L + 1 : ℤ) * (maximalFn G y).toReal := by
  set R : ℕ := ((y - x).natAbs + c.natAbs * L) with hR
  have hRz : (R : ℤ) = |y - x| + |c| * L := by
    simp [hR]
  have hmain := AvoidSlot.sum_le_card_mul_maximal G hG hnn y R
  have hinj : Set.InjOn (fun n : ℕ => x + c * (n : ℤ)) (Finset.Icc 1 L : Set ℕ) := by
    intro n1 _ n2 _ h
    have : c * (n1 : ℤ) = c * (n2 : ℤ) := by simpa using h
    exact_mod_cast mul_left_cancel₀ hc this
  have hsub : (Finset.Icc 1 L).image (fun n : ℕ => x + c * (n : ℤ)) ⊆
      Finset.Icc (y - R) (y + R) := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_Icc] at hn ⊢
    have h1 : |c * (n : ℤ)| ≤ |c| * L := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [Nat.abs_cast]; exact_mod_cast hn.2
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 (le_refl |y - x|)
    omega
  calc ∑ n ∈ Finset.Icc 1 L, G (x + c * n)
      = ∑ z ∈ (Finset.Icc 1 L).image (fun n : ℕ => x + c * (n : ℤ)), G z := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ z ∈ Finset.Icc (y - R) (y + R), G z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnn z
    _ ≤ _ := hmain
    _ = _ := by
        congr 1
        have : (2 * (R : ℤ) + 1) = 2 * |y - x| + 2 * |c| * L + 1 := by rw [hRz]; ring
        rw [← this]; push_cast; ring


namespace AvoidSlot

theorem maximalFn_toReal_le (G : ℤ → ℝ) (hnn : ∀ y, 0 ≤ G y) (Bnd : ℝ) (hB : ∀ y, G y ≤ Bnd)
    (y : ℤ) : (maximalFn G y).toReal ≤ Bnd := by
  have hB0 : 0 ≤ Bnd := (hnn 0).trans (hB 0)
  have : maximalFn G y ≤ ENNReal.ofReal Bnd := by
    unfold maximalFn
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    have hpos : 0 < (Finset.Icc a b).card := by
      rw [Finset.card_pos]; exact ⟨y, Finset.mem_Icc.2 hab⟩
    have hne : ((Finset.Icc a b).card : ENNReal) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ENNReal.div_le_of_le_mul ?_
    calc ∑ z ∈ Finset.Icc a b, ‖G z‖ₑ ≤ ∑ z ∈ Finset.Icc a b, ENNReal.ofReal Bnd := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnn z)]
          exact ENNReal.ofReal_le_ofReal (hB z)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact ENNReal.toReal_le_of_le_ofReal hB0 this

theorem lintegral_bound (t0 Bnd N c : ℝ) (ht0 : 0 < t0) (hle : t0 ≤ Bnd) (hN : 0 ≤ N)
    (hc : 0 ≤ c) :
    ∫⁻ t in Set.Ioi (0:ℝ), ((Set.Ioc 0 t0).indicator (fun _ => ENNReal.ofReal N) t +
      (Set.Ioo t0 Bnd).indicator (fun t => ENNReal.ofReal (c / t)) t) =
      ENNReal.ofReal (N * t0) + ENNReal.ofReal (c * Real.log (Bnd / t0)) := by
  have hBpos : 0 < Bnd := lt_of_lt_of_le ht0 hle
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc)]
  congr 1
  · rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    have : Set.Ioc (0:ℝ) t0 ∩ Set.Ioi 0 = Set.Ioc 0 t0 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]; tauto
    rw [this, setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hN]
  · have hm : Measurable fun t : ℝ => ENNReal.ofReal (c / t) := by fun_prop
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have : Set.Ioo t0 Bnd ∩ Set.Ioi 0 = Set.Ioo t0 Bnd := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, lt_trans ht0 h.1⟩
    rw [this]
    have hint : IntervalIntegrable (fun t : ℝ => c * t⁻¹) volume t0 Bnd := by
      refine (intervalIntegral.intervalIntegrable_inv ?_ ?_).const_mul c
      · intro t ht
        rw [Set.uIcc_of_le hle] at ht
        exact (lt_of_lt_of_le ht0 ht.1).ne'
      · exact continuousOn_id
    have hint' : IntegrableOn (fun t : ℝ => c * t⁻¹) (Set.Ioo t0 Bnd) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hint
      exact hint.mono_set Set.Ioo_subset_Ioc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo t0 Bnd)] fun t : ℝ => c * t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg hc (inv_nonneg.2 (lt_trans ht0 ht.1).le)
    have e1 : ∫⁻ t in Set.Ioo t0 Bnd, ENNReal.ofReal (c / t) =
        ∫⁻ t in Set.Ioo t0 Bnd, ENNReal.ofReal (c * t⁻¹) := by
      simp only [div_eq_mul_inv]
    rw [e1, ← ofReal_integral_eq_lintegral_ofReal hint' hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ht0 hBpos]


theorem layer_sum (f : ℤ → ℝ) (A : Finset ℤ) (hsupp : ∀ y, y ∉ A → f y = 0)
    (hnn : ∀ y, 0 ≤ f y) :
    ENNReal.ofReal (∑ y ∈ A, f y) = ∫⁻ t in Set.Ioi (0:ℝ), Measure.count {a : ℤ | t < f a} := by
  rw [← lintegral_eq_lintegral_meas_lt Measure.count (Filter.Eventually.of_forall hnn)
    Measurable.of_discrete.aemeasurable, lintegral_count, tsum_eq_sum (s := A)
    (fun y hy => by simp [hsupp y hy]), ENNReal.ofReal_sum_of_nonneg (fun y _ => hnn y)]

end AvoidSlot

/-- (A2b) `∑ 𝓜G ≲ ‖G‖₁ (1 + log(‖G‖_∞ |A| / ‖G‖₁))`. -/
theorem sum_maximalFn_le (G : ℤ → ℝ) (A : Finset ℤ) (hG : (Function.support G).Finite)
    (hsupp : ∀ y, y ∉ A → G y = 0) (hnn : ∀ y, 0 ≤ G y) (Bnd : ℝ) (hB : ∀ y, G y ≤ Bnd)
    (hpos : 0 < ∑ y ∈ A, G y) :
    ∑ y ∈ A, (maximalFn G y).toReal ≤
      (∑ y ∈ A, G y) * (13 + 6 * Real.logb 2 (Bnd * A.card / ∑ y ∈ A, G y)) := by
  set S := ∑ y ∈ A, G y with hS
  have hNpos : (0 : ℝ) < A.card := by
    have : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, hS] at hpos
    exact_mod_cast this.card_pos
  set N : ℝ := (A.card : ℝ) with hN
  set t0 : ℝ := S / N with ht0def
  have ht0 : 0 < t0 := div_pos hpos hNpos
  -- each value is at most the maximum
  have hSle : S ≤ Bnd * N := by
    calc S ≤ ∑ y ∈ A, Bnd := Finset.sum_le_sum fun y _ => hB y
      _ = Bnd * N := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hBpos : 0 < Bnd := by
    by_contra h
    push Not at h
    nlinarith
  have hle : t0 ≤ Bnd := by
    rw [ht0def, div_le_iff₀ hNpos]; linarith
  set F : ℤ → ℝ := fun y => (maximalFn G y).toReal with hF
  set f : ℤ → ℝ := fun y => if y ∈ A then F y else 0 with hf
  have hFnn : ∀ y, 0 ≤ F y := fun y => ENNReal.toReal_nonneg
  have hfnn : ∀ y, 0 ≤ f y := fun y => by simp only [hf]; split_ifs <;> [exact hFnn y; exact le_rfl]
  have hfsupp : ∀ y, y ∉ A → f y = 0 := fun y hy => by simp [hf, hy]
  have hsumf : ∑ y ∈ A, f y = ∑ y ∈ A, F y :=
    Finset.sum_congr rfl fun y hy => by simp [hf, hy]
  have hFB : ∀ y, F y ≤ Bnd := AvoidSlot.maximalFn_toReal_le G hnn Bnd hB
  have hlayer := AvoidSlot.layer_sum f A hfsupp hfnn
  rw [hsumf] at hlayer
  have hpt : ∀ t ∈ Set.Ioi (0:ℝ), Measure.count {a : ℤ | t < f a} ≤
      ((Set.Ioc 0 t0).indicator (fun _ => ENNReal.ofReal N) t +
      (Set.Ioo t0 Bnd).indicator (fun t => ENNReal.ofReal (6 * S / t)) t) := by
    intro t ht
    have ht : 0 < t := ht
    by_cases hB' : Bnd ≤ t
    · have : {a : ℤ | t < f a} = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have : f a ≤ Bnd := by
          simp only [hf]; split_ifs
          · exact hFB a
          · exact hBpos.le
        linarith
      rw [this]; simp
    · push Not at hB'
      by_cases h0 : t ≤ t0
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 t0 from ⟨ht, h0⟩)]
        refine le_trans ?_ le_self_add
        have hsub : {a : ℤ | t < f a} ⊆ (A : Set ℤ) := by
          intro a ha
          by_contra hna
          have := hfsupp a hna
          simp only [Set.mem_ofPred_eq] at ha
          linarith
        refine (measure_mono hsub).trans ?_
        rw [Measure.count_apply_finset]
        simp [hN]
      · push Not at h0
        rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 t0 by
          simp only [Set.mem_Ioc]; intro h; linarith [h.2]), zero_add,
          Set.indicator_of_mem (show t ∈ Set.Ioo t0 Bnd from ⟨h0, hB'⟩)]
        have hsub : {a : ℤ | t < f a} ⊆ {a : ℤ | t < (maximalFn G a).toReal} := by
          intro a ha
          simp only [Set.mem_ofPred_eq, hf] at ha ⊢
          split_ifs at ha
          · exact ha
          · linarith
        refine (measure_mono hsub).trans ((Maximal.weak_pointwise G hG ht).trans ?_)
        have hts : ∑' y, (if t / 2 < |G y| then ‖G y‖ₑ else 0) ≤ ENNReal.ofReal S := by
          rw [tsum_eq_sum (s := A) (fun y hy => by simp [hsupp y hy])]
          calc ∑ y ∈ A, (if t / 2 < |G y| then ‖G y‖ₑ else 0) ≤ ∑ y ∈ A, ‖G y‖ₑ :=
                Finset.sum_le_sum fun y _ => by split_ifs <;> simp
            _ = ENNReal.ofReal S := by
                rw [hS, ENNReal.ofReal_sum_of_nonneg (fun y _ => hnn y)]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnn y)]
        calc ENNReal.ofReal (6 / t) * ∑' y, (if t / 2 < |G y| then ‖G y‖ₑ else 0)
            ≤ ENNReal.ofReal (6 / t) * ENNReal.ofReal S := by gcongr
          _ = ENNReal.ofReal (6 * S / t) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hint := setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Ioi hpt
  rw [AvoidSlot.lintegral_bound t0 Bnd N (6 * S) ht0 hle hNpos.le (by positivity)] at hint
  have hN0 : N * t0 = S := by rw [ht0def]; field_simp
  have hL0 : 0 ≤ Real.log (Bnd / t0) := Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  have hnnr : 0 ≤ S + 6 * S * Real.log (Bnd / t0) :=
    add_nonneg hpos.le (mul_nonneg (by positivity) hL0)
  rw [hN0, ← ENNReal.ofReal_add hpos.le (mul_nonneg (by positivity) hL0)] at hint
  have hfin := (hlayer.trans_le hint)
  have hfin2 := (ENNReal.ofReal_le_ofReal_iff hnnr).1 hfin
  -- convert log to logb
  have hX : Bnd * N / S = Bnd / t0 := by rw [ht0def]; field_simp
  rw [hX]
  have hX1 : 1 ≤ Bnd / t0 := by rw [le_div_iff₀ ht0]; linarith
  have hlogb : Real.log (Bnd / t0) ≤ Real.logb 2 (Bnd / t0) := by
    rw [Real.logb]
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have h3 := Real.log_nonneg hX1
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  have hlb0 : 0 ≤ Real.logb 2 (Bnd / t0) := Real.logb_nonneg (by norm_num) hX1
  nlinarith


end MultilinearJumps

end
