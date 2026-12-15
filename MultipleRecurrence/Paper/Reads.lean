module

public import Mathlib.Analysis.MeanInequalities
public import MultipleRecurrence.Paper.Basic
public import MultipleRecurrence.Analysis.Maximal

/-! # Lemma `reads`: the maximal estimate with selected lengths

Lemma `reads` of `sources/Multilinear_Jumps_Standalone.tex` (lines 360–376): the sampled points of
each entry lie in an interval through the center, so the average along the entry is controlled by
the maximal function; Hölder and the site condition (2.1) then reduce to the strong `(u,u)` bound
for the maximal function with `u = s/t`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace Reads

/-- The `t`-th power of the absolute value of `F B` extended by zero outside `B`. -/
noncomputable def gfun (F : Finset ℤ → ℤ → ℝ) (t : ℝ) (B : Finset ℤ) (y : ℤ) : ℝ :=
  |(if y ∈ B then F B y else 0)| ^ t

lemma gfun_nonneg (F : Finset ℤ → ℤ → ℝ) (t : ℝ) (B : Finset ℤ) (y : ℤ) :
    0 ≤ gfun F t B y := by
  unfold gfun; positivity

lemma gfun_support_finite (F : Finset ℤ → ℤ → ℝ) {t : ℝ} (ht : 0 < t) (B : Finset ℤ) :
    (Function.support (gfun F t B)).Finite := by
  refine B.finite_toSet.subset fun y hy => ?_
  by_contra h
  have h' : y ∉ B := by simpa using h
  apply hy
  simp [gfun, h', Real.zero_rpow ht.ne']

lemma sum_abs_le_card_mul (G : ℤ → ℝ) (hG : (Function.support G).Finite) {c d x : ℤ}
    (hcx : c ≤ x) (hxd : x ≤ d) :
    ∑ y ∈ Finset.Icc c d, |G y| ≤
      ((Finset.Icc c d).card : ℝ) * (maximalFn G x).toReal := by
  have hpos : 0 < (Finset.Icc c d).card := by
    rw [Finset.card_pos]; exact ⟨x, Finset.mem_Icc.2 ⟨hcx, hxd⟩⟩
  have hle : (∑ y ∈ Finset.Icc c d, ‖G y‖ₑ) / ((Finset.Icc c d).card : ℝ≥0∞) ≤
      maximalFn G x := by
    unfold maximalFn
    exact le_iSup₂_of_le c d (le_iSup_of_le ⟨hcx, hxd⟩ le_rfl)
  have h2 := ENNReal.toReal_mono (Maximal.maximalFn_ne_top G hG x) hle
  rw [ENNReal.toReal_div, ENNReal.toReal_sum (fun y _ => enorm_ne_top)] at h2
  simp only [toReal_enorm, ENNReal.toReal_natCast, Real.norm_eq_abs] at h2
  have hc : (0 : ℝ) < ((Finset.Icc c d).card : ℝ) := by exact_mod_cast hpos
  rw [div_le_iff₀ hc] at h2
  linarith

lemma sample_sum_le (G : ℤ → ℝ) (hG : (Function.support G).Finite) (hnn : ∀ y, 0 ≤ G y)
    (c : ℤ) (k : ℕ) (hc : c.natAbs ≤ k) (x : ℤ) (L : ℕ) (hL1 : 1 ≤ L) :
    ∑ n ∈ Finset.Icc 1 L, G (x + c * n) ≤
      (2 * (k : ℝ) + 1) * L * (maximalFn G x).toReal := by
  have hM : 0 ≤ (maximalFn G x).toReal := ENNReal.toReal_nonneg
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hGx : G x ≤ (maximalFn G x).toReal := by
    have := sum_abs_le_card_mul G hG (c := x) (d := x) (x := x) le_rfl le_rfl
    simpa [abs_of_nonneg (hnn x)] using this
  by_cases h0 : c = 0
  · subst h0
    simp only [zero_mul, add_zero, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul]
    have : (L : ℝ) * G x ≤ (L : ℝ) * (maximalFn G x).toReal := by gcongr
    nlinarith [mul_nonneg hL hM]
  · have hinj : Set.InjOn (fun n : ℕ => x + c * (n : ℤ)) (Finset.Icc 1 L : Finset ℕ) := by
      intro n _ n' _ h
      simp only at h
      have : c * (n : ℤ) = c * (n' : ℤ) := by linarith
      exact_mod_cast mul_left_cancel₀ h0 this
    have hsub : (Finset.Icc 1 L).image (fun n : ℕ => x + c * (n : ℤ)) ⊆
        Finset.Icc (x - k * L) (x + k * L) := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
      have h1 : |c| ≤ (k : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hc
      have h2 : |c * (n : ℤ)| ≤ (k : ℤ) * L := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul h1 (by exact_mod_cast hn2) (by positivity) (by positivity)
      rw [abs_le] at h2
      exact Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
    have hkL : (0 : ℤ) ≤ (k : ℤ) * L := by positivity
    calc ∑ n ∈ Finset.Icc 1 L, G (x + c * n)
        = ∑ y ∈ (Finset.Icc 1 L).image (fun n : ℕ => x + c * (n : ℤ)), G y :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ y ∈ Finset.Icc (x - k * L) (x + k * L), G y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hnn y)
      _ = ∑ y ∈ Finset.Icc (x - k * L) (x + k * L), |G y| :=
          Finset.sum_congr rfl fun y _ => (abs_of_nonneg (hnn y)).symm
      _ ≤ ((Finset.Icc (x - k * L) (x + k * L)).card : ℝ) * (maximalFn G x).toReal :=
          sum_abs_le_card_mul G hG (c := x - k * L) (d := x + k * L) (x := x)
            (by linarith) (by linarith)
      _ ≤ (2 * (k : ℝ) + 1) * L * (maximalFn G x).toReal := by
          have hcard : (((Finset.Icc (x - k * L) (x + k * L)).card : ℕ) : ℤ) =
              2 * ((k : ℤ) * L) + 1 := by
            rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
            ring
          have hcardR : (((Finset.Icc (x - k * L) (x + k * L)).card : ℕ) : ℝ) =
              2 * ((k : ℝ) * L) + 1 := by exact_mod_cast hcard
          have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
          rw [hcardR]
          gcongr
          nlinarith

open Classical in
lemma group_sum {ι : Type u} [Fintype ι] (P : Finset ℤ) (x : ι → ℤ) (hx : ∀ a, x a ∈ P)
    (w : ι → ℝ) (hw : ∀ a, 0 < w a)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y), w a ≤ 1)
    (A : ι → Finset ℤ) (hA : ∀ a, x a ∈ A a) (f : Finset ℤ → ℤ → ℝ) (hf : ∀ B y, 0 ≤ f B y) :
    ∑ a, w a / P.card * f (A a) (x a) ≤
      ∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * f B y := by
  have hH : (0 : ℝ) ≤ (P.card : ℝ)⁻¹ := by positivity
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image A) (g := A)
    (fun a _ => Finset.mem_image_of_mem A (Finset.mem_univ a))]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun a => A a = B) (t := B)
    (g := x) (fun a ha => by
      have := (Finset.mem_filter.1 ha).2
      rw [← this]; exact hA a)]
  refine Finset.sum_le_sum fun y hy => ?_
  have hterm : ∀ a ∈ (Finset.univ.filter fun a => A a = B).filter (fun a => x a = y),
      w a / P.card * f (A a) (x a) = w a * ((P.card : ℝ)⁻¹ * f B y) := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    rw [(Finset.mem_filter.1 ha1).2, ha2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hw1 : ∑ a ∈ (Finset.univ.filter fun a => A a = B).filter (fun a => x a = y), w a ≤ 1 := by
    by_cases hne : ((Finset.univ.filter fun a => A a = B).filter (fun a => x a = y)).Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      have hyP : y ∈ P := by
        rw [← (Finset.mem_filter.1 ha0).2]; exact hx a0
      refine le_trans ?_ (hsite y hyP)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => (hw a).le)
      intro a ha
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
  have hnn : 0 ≤ (P.card : ℝ)⁻¹ * f B y := mul_nonneg hH (hf B y)
  nlinarith


lemma group_bound (F : Finset ℤ → ℤ → ℝ) {s t : ℝ} (ht : 0 < t) (hts : t < s) (B : Finset ℤ) :
    ∑ y ∈ B, ((maximalFn (gfun F t B) y).toReal) ^ (s / t) ≤
      maximalConst (s / t) * ∑ y ∈ B, |F B y| ^ s := by
  have hu : 1 < s / t := by rw [lt_div_iff₀ ht]; linarith
  have hu0 : 0 < s / t := by linarith
  have hst : t * (s / t) = s := by field_simp
  have hG := gfun_support_finite F ht B
  have hmc : 0 ≤ maximalConst (s / t) := by
    unfold maximalConst
    have : 0 < s / t - 1 := by linarith
    positivity
  have h1 := tsum_maximalFn_rpow_le (gfun F t B) hG hu
  have hterm : ∀ y, ‖gfun F t B y‖ₑ ^ (s / t) =
      if y ∈ B then ENNReal.ofReal (|F B y| ^ s) else 0 := by
    intro y
    by_cases hy : y ∈ B
    · simp only [hy, ↓reduceIte]
      rw [Real.enorm_of_nonneg (gfun_nonneg F t B y), ENNReal.ofReal_rpow_of_nonneg
        (gfun_nonneg F t B y) hu0.le]
      congr 1
      simp only [gfun, hy, ↓reduceIte]
      rw [← Real.rpow_mul (abs_nonneg _), hst]
    · simp only [hy, ↓reduceIte, gfun]
      simp [Real.zero_rpow ht.ne', hu0]
  have h2 : ∑' y, ‖gfun F t B y‖ₑ ^ (s / t) = ∑ y ∈ B, ENNReal.ofReal (|F B y| ^ s) := by
    simp_rw [hterm]
    rw [tsum_eq_sum (s := B) (fun y hy => by simp [hy])]
    exact Finset.sum_congr rfl fun y hy => by simp [hy]
  rw [h2] at h1
  have h3 : ∑ y ∈ B, (maximalFn (gfun F t B) y) ^ (s / t) ≤
      ∑' y, (maximalFn (gfun F t B) y) ^ (s / t) := ENNReal.sum_le_tsum _
  have h4 := h3.trans h1
  have hL : ∑ y ∈ B, (maximalFn (gfun F t B) y) ^ (s / t) =
      ENNReal.ofReal (∑ y ∈ B, ((maximalFn (gfun F t B) y).toReal) ^ (s / t)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hu0.le,
      ENNReal.ofReal_toReal (Maximal.maximalFn_ne_top _ hG y)]
  have hR : ENNReal.ofReal (maximalConst (s / t)) * ∑ y ∈ B, ENNReal.ofReal (|F B y| ^ s) =
      ENNReal.ofReal (maximalConst (s / t) * ∑ y ∈ B, |F B y| ^ s) := by
    rw [ENNReal.ofReal_mul hmc, ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
  rw [hL, hR] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

end Reads

variable {m : ℕ}

/-- A constant depending only on `b_*`, `s` and `t`. -/
noncomputable def readsConst (bs : ℕ) (s t : ℝ) : ℝ :=
  (2 * (bs : ℝ) + 1) ^ (1 / t) * maximalConst (s / t) ^ (1 / s)

open Classical in
/-- Lemma `reads`. -/
theorem reads_estimate (b : Fin m → ℤ) (i : Fin m) {ι : Type u} [Fintype ι]
    (P : Finset ℤ) (hP : Paper.IsDyadicRoot P) (x : ι → ℤ) (hx : ∀ a, x a ∈ P)
    (w : ι → ℝ) (hw : ∀ a, 0 < w a)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y), w a ≤ 1)
    (A : ι → Finset ℤ) (hA : ∀ a, Paper.IsDyadicIn P (A a) ∧ x a ∈ A a)
    (F : Finset ℤ → ℤ → ℝ) (L : ι → ℕ) (hL : ∀ a, 0 < L a) {s t : ℝ} (ht : 1 ≤ t) (hts : t < s) :
    (∑ a, ∑ n ∈ Finset.Icc 1 (L a), w a / (P.card * L a) *
        |(if x a + b i * n ∈ A a then F (A a) (x a + b i * n) else 0)| ^ t) ^ (1 / t) ≤
      readsConst (Paper.bStar b) s t *
        (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |F B y| ^ s) ^ (1 / s) := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hu : 1 < s / t := by rw [lt_div_iff₀ ht0]; linarith
  have hu0 : 0 < s / t := by linarith
  have hHpos : (0 : ℝ) < P.card := by
    obtain ⟨s0, K, hPe⟩ := hP
    have h1 : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    rw [hPe]
    exact_mod_cast Finset.card_pos.2 ⟨s0, Finset.mem_Icc.2 ⟨le_rfl, by push_cast; linarith⟩⟩
  set H : ℝ := (P.card : ℝ) with hH
  set C : ℝ := 2 * ((Paper.bStar b : ℕ) : ℝ) + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  set Mf : Finset ℤ → ℤ → ℝ := fun B y => (maximalFn (Reads.gfun F t B) y).toReal with hMf
  have hMf0 : ∀ B y, 0 ≤ Mf B y := fun B y => ENNReal.toReal_nonneg
  set mc : ℝ := maximalConst (s / t) with hmc
  have hmc0 : 0 ≤ mc := by
    rw [hmc]; unfold maximalConst
    have : 0 < s / t - 1 := by linarith
    positivity
  set Q : ℝ := ∑ B ∈ Finset.univ.image A, ∑ y ∈ B, H⁻¹ * |F B y| ^ s with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hbi : (b i).natAbs ≤ Paper.bStar b :=
    Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i)
  -- step A
  have hA1 : ∀ a, ∑ n ∈ Finset.Icc 1 (L a), w a / (H * L a) *
        |(if x a + b i * n ∈ A a then F (A a) (x a + b i * n) else 0)| ^ t ≤
      C * (w a / H * Mf (A a) (x a)) := by
    intro a
    have hLa : (0 : ℝ) < L a := by exact_mod_cast hL a
    have h1 := Reads.sample_sum_le (Reads.gfun F t (A a)) (Reads.gfun_support_finite F ht0 _)
      (Reads.gfun_nonneg F t (A a)) (b i) _ hbi (x a) (L a) (hL a)
    rw [← Finset.mul_sum]
    have h2 : ∑ n ∈ Finset.Icc 1 (L a), |(if x a + b i * n ∈ A a then F (A a) (x a + b i * n)
        else 0)| ^ t ≤ C * L a * Mf (A a) (x a) := h1
    calc w a / (H * L a) * ∑ n ∈ Finset.Icc 1 (L a), |(if x a + b i * n ∈ A a then
          F (A a) (x a + b i * n) else 0)| ^ t
        ≤ w a / (H * L a) * (C * L a * Mf (A a) (x a)) := by
          gcongr; exact (div_nonneg (hw a).le (by positivity))
      _ = C * (w a / H * Mf (A a) (x a)) := by field_simp
  have hT : (∑ a, ∑ n ∈ Finset.Icc 1 (L a), w a / (H * L a) *
        |(if x a + b i * n ∈ A a then F (A a) (x a + b i * n) else 0)| ^ t) ≤
      C * ∑ a, w a / H * Mf (A a) (x a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hA1 a
  have hT0 : 0 ≤ ∑ a, ∑ n ∈ Finset.Icc 1 (L a), w a / (H * L a) *
        |(if x a + b i * n ∈ A a then F (A a) (x a + b i * n) else 0)| ^ t :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (div_nonneg (hw a).le (by positivity)) (by positivity)
  -- total weight
  have hsumw : ∑ a, w a / H ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hHpos]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := P) (g := x)
      (fun a _ => hx a)]
    calc ∑ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a => x a = y), w a ≤ ∑ y ∈ P, 1 :=
          Finset.sum_le_sum fun y hy => hsite y hy
      _ = H := by simp [hH]
  -- Hölder
  have hholder : ∑ a, w a / H * Mf (A a) (x a) ≤
      (∑ a, w a / H * Mf (A a) (x a) ^ (s / t)) ^ (s / t)⁻¹ := by
    have h1 := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hu.le (fun a => w a / H)
      (fun a => Mf (A a) (x a)) (fun a => div_nonneg (hw a).le hHpos.le)
      (fun a => hMf0 _ _)
    refine h1.trans ?_
    have h2 : (∑ a, w a / H) ^ (1 - (s / t)⁻¹) ≤ 1 :=
      Real.rpow_le_one (Finset.sum_nonneg fun a _ => div_nonneg (hw a).le hHpos.le) hsumw
        (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hu.le)
    have h3 : 0 ≤ (∑ a, w a / H * Mf (A a) (x a) ^ (s / t)) ^ (s / t)⁻¹ :=
      Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (div_nonneg (hw a).le hHpos.le) (Real.rpow_nonneg (hMf0 _ _) _)) _
    nlinarith
  -- grouping
  have hgroup := Reads.group_sum P x hx w hw hsite A (fun a => (hA a).2)
    (fun B y => Mf B y ^ (s / t)) (fun B y => Real.rpow_nonneg (hMf0 B y) _)
  have hS : ∑ a, w a / H * Mf (A a) (x a) ^ (s / t) ≤ mc * Q := by
    refine hgroup.trans ?_
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ => ?_
    have h1 := Reads.group_bound F ht0 hts B
    calc ∑ y ∈ B, H⁻¹ * Mf B y ^ (s / t) = H⁻¹ * ∑ y ∈ B, Mf B y ^ (s / t) := by
          rw [Finset.mul_sum]
      _ ≤ H⁻¹ * (mc * ∑ y ∈ B, |F B y| ^ s) := by gcongr
      _ = mc * ∑ y ∈ B, H⁻¹ * |F B y| ^ s := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
  have hS0 : 0 ≤ ∑ a, w a / H * Mf (A a) (x a) ^ (s / t) :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (div_nonneg (hw a).le hHpos.le) (Real.rpow_nonneg (hMf0 _ _) _)
  have hmain : (∑ a, ∑ n ∈ Finset.Icc 1 (L a), w a / (H * L a) *
        |(if x a + b i * n ∈ A a then F (A a) (x a + b i * n) else 0)| ^ t) ≤
      C * (mc * Q) ^ (s / t)⁻¹ := by
    refine hT.trans ?_
    gcongr
    refine hholder.trans ?_
    gcongr
  have hexp : (s / t)⁻¹ * (1 / t) = 1 / s := by field_simp
  calc (∑ a, ∑ n ∈ Finset.Icc 1 (L a), w a / (H * L a) *
        |(if x a + b i * n ∈ A a then F (A a) (x a + b i * n) else 0)| ^ t) ^ (1 / t)
      ≤ (C * (mc * Q) ^ (s / t)⁻¹) ^ (1 / t) :=
        Real.rpow_le_rpow hT0 hmain (by positivity)
    _ = C ^ (1 / t) * (mc ^ (1 / s) * Q ^ (1 / s)) := by
        rw [Real.mul_rpow hC0 (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul
          (by positivity), hexp, Real.mul_rpow hmc0 hQ0]
    _ = readsConst (Paper.bStar b) s t * Q ^ (1 / s) := by
        unfold readsConst; ring


end MultilinearJumps

end
