module

public import Mathlib.Analysis.MeanInequalities
public import MultipleRecurrence.Paper.Basic
public import MultipleRecurrence.Paper.Reads

/-! # Lemma `avoid`: record mass and the deletion cost

The record mass bound (source lines 920-923) and the size truncation (line 956) of Lemma `avoid`
of `sources/Multilinear_Jumps_Standalone.tex`: a generalized Hölder inequality for a weight of
total mass at most one, combined with the estimate `reads_estimate`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace MultilinearJumps

namespace RecordMass

section Holder

variable {S J : Type*}

/-- Hölder with exactly `|V|` factors, each in `L^{|V|}`; no mass assumption. -/
lemma holder_exact (T : Finset S) (σ : S → ℝ) (hσ : ∀ p, 0 ≤ σ p)
    (V : Finset J) (hV : V.Nonempty) (f : J → S → ℝ) (hf : ∀ i p, 0 ≤ f i p) :
    ∑ p ∈ T, σ p * ∏ i ∈ V, f i p ≤
      ∏ i ∈ V, (∑ p ∈ T, σ p * f i p ^ (V.card : ℝ)) ^ (1 / (V.card : ℝ)) := by
  set k : ℝ := (V.card : ℝ) with hk
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast hV.card_pos
  set N : J → ℝ := fun i => (∑ p ∈ T, σ p * f i p ^ k) ^ (1 / k) with hN
  have hS0 : ∀ i, 0 ≤ ∑ p ∈ T, σ p * f i p ^ k := fun i =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hσ p) (Real.rpow_nonneg (hf i p) _)
  have hN0 : ∀ i, 0 ≤ N i := fun i => Real.rpow_nonneg (hS0 i) _
  have hNk : ∀ i, N i ^ k = ∑ p ∈ T, σ p * f i p ^ k := fun i => by
    rw [hN]
    dsimp only
    rw [← Real.rpow_mul (hS0 i), one_div, inv_mul_cancel₀ hk0.ne', Real.rpow_one]
  by_cases h : ∃ i ∈ V, N i = 0
  · obtain ⟨i, hi, hi0⟩ := h
    have hz : ∑ p ∈ T, σ p * f i p ^ k = 0 := by
      rw [← hNk i, hi0]; exact Real.zero_rpow hk0.ne'
    rw [Finset.prod_eq_zero hi hi0]
    refine le_of_eq (Finset.sum_eq_zero fun p hp => ?_)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => mul_nonneg (hσ p) (Real.rpow_nonneg (hf i p) k))).1 hz p hp
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2, zero_mul]
    · have h3 : f i p = 0 := (Real.rpow_eq_zero (hf i p) hk0.ne').1 h2
      rw [Finset.prod_eq_zero hi h3, mul_zero]
  · push Not at h
    have hNpos : ∀ i ∈ V, 0 < N i := fun i hi => lt_of_le_of_ne (hN0 i) (h i hi).symm
    have hne : ∏ i ∈ V, N i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => (hNpos i hi).ne'
    have hpt : ∀ p ∈ T, σ p * ∏ i ∈ V, f i p ≤
        (∏ i ∈ V, N i) * ∑ i ∈ V, (1 / k) * (σ p * (f i p ^ k / N i ^ k)) := by
      intro p _
      have hamgm := Real.geom_mean_le_arith_mean_weighted V (fun _ => 1 / k)
        (fun i => f i p ^ k / N i ^ k) (fun _ _ => by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul, ← hk]; exact mul_one_div_cancel hk0.ne')
        (fun i _ => div_nonneg (Real.rpow_nonneg (hf i p) _) (Real.rpow_nonneg (hN0 i) _))
      have hrw : ∀ i ∈ V, (f i p ^ k / N i ^ k) ^ (1 / k) = f i p / N i := by
        intro i _
        rw [← Real.div_rpow (hf i p) (hN0 i), one_div,
          Real.rpow_rpow_inv (div_nonneg (hf i p) (hN0 i)) hk0.ne']
      rw [Finset.prod_congr rfl hrw, Finset.prod_div_distrib] at hamgm
      have hprod : ∏ i ∈ V, f i p = (∏ i ∈ V, N i) * ((∏ i ∈ V, f i p) / ∏ i ∈ V, N i) := by
        field_simp
      have hσp := hσ p
      calc σ p * ∏ i ∈ V, f i p
          = σ p * ((∏ i ∈ V, N i) * ((∏ i ∈ V, f i p) / ∏ i ∈ V, N i)) := by rw [← hprod]
        _ ≤ σ p * ((∏ i ∈ V, N i) * ∑ i ∈ V, (1 / k) * (f i p ^ k / N i ^ k)) := by
            gcongr
            exact Finset.prod_nonneg fun i _ => hN0 i
        _ = (∏ i ∈ V, N i) * ∑ i ∈ V, (1 / k) * (σ p * (f i p ^ k / N i ^ k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
    calc ∑ p ∈ T, σ p * ∏ i ∈ V, f i p
        ≤ ∑ p ∈ T, (∏ i ∈ V, N i) * ∑ i ∈ V, (1 / k) * (σ p * (f i p ^ k / N i ^ k)) :=
          Finset.sum_le_sum hpt
      _ = (∏ i ∈ V, N i) * ∑ i ∈ V, (1 / k) * 1 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.mul_sum]
          congr 1
          have : ∑ p ∈ T, σ p * (f i p ^ k / N i ^ k) =
              (∑ p ∈ T, σ p * f i p ^ k) / N i ^ k := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun p _ => by ring
          rw [this, ← hNk i]
          exact div_self (Real.rpow_pos_of_pos (hNpos i hi) k).ne'
      _ = ∏ i ∈ V, N i := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hk, mul_one, mul_one_div_cancel hk0.ne', mul_one]

/-- Monotonicity of weighted `L^p` norms for a weight of total mass at most one. -/
lemma lp_mono (T : Finset S) (σ : S → ℝ) (hσ : ∀ p, 0 ≤ σ p) (hmass : ∑ p ∈ T, σ p ≤ 1)
    (f : S → ℝ) (hf : ∀ p, 0 ≤ f p) {k t : ℝ} (hk : 0 < k) (hkt : k ≤ t) :
    (∑ p ∈ T, σ p * f p ^ k) ^ (1 / k) ≤ (∑ p ∈ T, σ p * f p ^ t) ^ (1 / t) := by
  have ht : 0 < t := lt_of_lt_of_le hk hkt
  have hp : 1 ≤ t / k := by rw [le_div_iff₀ hk]; linarith
  have h1 := Real.inner_le_weight_mul_Lp_of_nonneg T hp σ (fun p => f p ^ k) hσ
    (fun p => Real.rpow_nonneg (hf p) _)
  have hpk : (t / k)⁻¹ = k / t := by rw [inv_div]
  have hexp : ∀ p, (f p ^ k) ^ (t / k) = f p ^ t := fun p => by
    rw [← Real.rpow_mul (hf p), mul_div_cancel₀ _ hk.ne']
  simp only [hexp, hpk] at h1
  have hS0 : 0 ≤ ∑ p ∈ T, σ p := Finset.sum_nonneg fun p _ => hσ p
  have h2 : (∑ p ∈ T, σ p) ^ (1 - k / t) ≤ 1 :=
    Real.rpow_le_one hS0 hmass (by rw [sub_nonneg, div_le_one ht]; exact hkt)
  have hT0 : 0 ≤ ∑ p ∈ T, σ p * f p ^ t :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hσ p) (Real.rpow_nonneg (hf p) _)
  have h3 : ∑ p ∈ T, σ p * f p ^ k ≤ (∑ p ∈ T, σ p * f p ^ t) ^ (k / t) := by
    calc ∑ p ∈ T, σ p * f p ^ k
        ≤ (∑ p ∈ T, σ p) ^ (1 - k / t) * (∑ p ∈ T, σ p * f p ^ t) ^ (k / t) := h1
      _ ≤ 1 * (∑ p ∈ T, σ p * f p ^ t) ^ (k / t) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hT0 _)
      _ = _ := one_mul _
  calc (∑ p ∈ T, σ p * f p ^ k) ^ (1 / k)
      ≤ ((∑ p ∈ T, σ p * f p ^ t) ^ (k / t)) ^ (1 / k) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun p _ => mul_nonneg (hσ p)
          (Real.rpow_nonneg (hf p) _)) h3 (by positivity)
    _ = (∑ p ∈ T, σ p * f p ^ t) ^ (1 / t) := by
        rw [← Real.rpow_mul hT0]
        congr 1
        field_simp

/-- Generalized Hölder for a weight of total mass at most one and `|V| ≤ t`. -/
lemma holder (T : Finset S) (σ : S → ℝ) (hσ : ∀ p, 0 ≤ σ p)
    (hmass : ∑ p ∈ T, σ p ≤ 1) (V : Finset J) (f : J → S → ℝ) (hf : ∀ i p, 0 ≤ f i p)
    {t : ℝ} (hVt : (V.card : ℝ) ≤ t) :
    ∑ p ∈ T, σ p * ∏ i ∈ V, f i p ≤ ∏ i ∈ V, (∑ p ∈ T, σ p * f i p ^ t) ^ (1 / t) := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simpa using hmass
  · have h0 : ∀ i ∈ V, 0 ≤ (∑ p ∈ T, σ p * f i p ^ (V.card : ℝ)) ^ (1 / (V.card : ℝ)) :=
      fun i _ => Real.rpow_nonneg (Finset.sum_nonneg fun p _ =>
        mul_nonneg (hσ p) (Real.rpow_nonneg (hf i p) _)) _
    have hk : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
    refine (holder_exact T σ hσ V hV f hf).trans ?_
    exact Finset.prod_le_prod₀ h0 (fun i _ => lp_mono T σ hσ hmass (f i) (hf i) hk hVt)

/-- Hölder for squares, with `2|V| ≤ t`. -/
lemma holder_sq (T : Finset S) (σ : S → ℝ) (hσ : ∀ p, 0 ≤ σ p)
    (hmass : ∑ p ∈ T, σ p ≤ 1) (V : Finset J) (f : J → S → ℝ) (hf : ∀ i p, 0 ≤ f i p)
    {t : ℝ} (hVt : 2 * (V.card : ℝ) ≤ t) :
    ∑ p ∈ T, σ p * ∏ i ∈ V, f i p ^ 2 ≤
      ∏ i ∈ V, ((∑ p ∈ T, σ p * f i p ^ t) ^ (1 / t)) ^ 2 := by
  have h := holder T σ hσ hmass V (fun i p => f i p ^ 2) (fun i p => by have := hf i p; positivity)
    (t := t / 2) (by linarith)
  refine h.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  have h1 : ∀ p, (f i p ^ 2) ^ (t / 2) = f i p ^ t := fun p => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i p)]
    congr 1
    push_cast
    ring
  simp only [h1]
  rw [← Real.rpow_natCast, ← Real.rpow_mul
    (Finset.sum_nonneg fun p _ => mul_nonneg (hσ p) (Real.rpow_nonneg (hf i p) _))]
  congr 1
  push_cast
  field_simp

/-- Weighted Cauchy-Schwarz. -/
lemma cs (T : Finset S) (σ : S → ℝ) (hσ : ∀ p, 0 ≤ σ p) (f g : S → ℝ) :
    ∑ p ∈ T, σ p * (f p * g p) ≤
      Real.sqrt (∑ p ∈ T, σ p * f p ^ 2) * Real.sqrt (∑ p ∈ T, σ p * g p ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun p => Real.sqrt (σ p) * f p)
    (fun p => Real.sqrt (σ p) * g p)
  have e1 : ∀ p, (Real.sqrt (σ p) * f p) * (Real.sqrt (σ p) * g p) = σ p * (f p * g p) :=
    fun p => by
      have := Real.mul_self_sqrt (hσ p)
      calc _ = (Real.sqrt (σ p) * Real.sqrt (σ p)) * (f p * g p) := by ring
        _ = _ := by rw [this]
  have e2 : ∀ (h : S → ℝ) p, (Real.sqrt (σ p) * h p) ^ 2 = σ p * h p ^ 2 := fun h p => by
    rw [mul_pow, Real.sq_sqrt (hσ p)]
  simp only [e1, e2] at h
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun p _ => mul_nonneg (hσ p) (sq_nonneg _))]
  exact Real.le_sqrt_of_sq_le h

end Holder

section Core

variable {m : ℕ}

lemma card_pos' {P : Finset ℤ} (hP : Paper.IsDyadicRoot P) : (0 : ℝ) < P.card := by
  obtain ⟨s0, K, hPe⟩ := hP
  have h1 : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  rw [hPe]
  exact_mod_cast Finset.card_pos.2 ⟨s0, Finset.mem_Icc.2 ⟨le_rfl, by push_cast; linarith⟩⟩

/-- The sum over the entries `(a, n)` with `1 ≤ n ≤ L a`, in terms of the sum over `a`. -/
lemma sum_sigma_eq {ι : Type u} [Fintype ι] {H : ℝ} (hH : 0 < H) (w : ι → ℝ) (L : ι → ℕ)
    (hL : ∀ a, 0 < L a) (φ : ι → ℝ) :
    ∑ p ∈ Finset.univ.sigma (fun a : ι => Finset.Icc 1 (L a)), w p.1 / (H * L p.1) * φ p.1 =
      (∑ a, w a * φ a) / H := by
  rw [← Finset.sum_sigma' (f := fun a (_ : ℕ) => w a / (H * L a) * φ a), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : (0 : ℝ) < L a := by exact_mod_cast hL a
  simp only [Nat.add_sub_cancel]
  field_simp

open Classical in
lemma mass_le {ι : Type u} [Fintype ι] (P : Finset ℤ) (hP : Paper.IsDyadicRoot P) (x : ι → ℤ)
    (hx : ∀ a, x a ∈ P) (w : ι → ℝ)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y), w a ≤ 1)
    (L : ι → ℕ) (hL : ∀ a, 0 < L a) :
    ∑ p ∈ Finset.univ.sigma (fun a : ι => Finset.Icc 1 (L a)), w p.1 / (P.card * L p.1) ≤ 1 := by
  have hH := card_pos' hP
  have h := sum_sigma_eq hH w L hL (fun _ => 1)
  simp only [mul_one] at h
  rw [h, div_le_one hH]
  calc ∑ a, w a = ∑ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y), w a :=
        (Finset.sum_fiberwise_of_maps_to (fun a _ => hx a) w).symm
    _ ≤ ∑ y ∈ P, (1 : ℝ) := Finset.sum_le_sum hsite
    _ = P.card := by simp

open Classical in
lemma norm_le (b : Fin m → ℤ) (V : Finset (Fin m)) {ι : Type u} [Fintype ι]
    (P : Finset ℤ) (hP : Paper.IsDyadicRoot P) (x : ι → ℤ) (hx : ∀ a, x a ∈ P)
    (w : ι → ℝ) (hw : ∀ a, 0 < w a)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y), w a ≤ 1)
    (A : ι → Finset ℤ) (hA : ∀ a, Paper.IsDyadicIn P (A a) ∧ x a ∈ A a)
    (F : Fin m → Finset ℤ → ℤ → ℝ) (hF : ∀ i B y, 0 ≤ F i B y)
    (L : ι → ℕ) (hL : ∀ a, 0 < L a) {s t : ℝ} (ht : 1 ≤ t) (hts : t < s)
    {K : ℝ} (hK : ∀ i ∈ V,
      (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |F i B y| ^ s) ^ (1 / s) ≤ K)
    (G : Fin m → ι → ℕ → ℝ)
    (hG : ∀ i a n, G i a n = if x a + b i * n ∈ A a then F i (A a) (x a + b i * n) else 0)
    (i : Fin m) (hi : i ∈ V) :
    (∑ p ∈ Finset.univ.sigma (fun a : ι => Finset.Icc 1 (L a)),
        w p.1 / (P.card * L p.1) * G i p.1 p.2 ^ t) ^ (1 / t) ≤
      readsConst (Paper.bStar b) s t * K := by
  have ht0 : 0 < t := by linarith
  have hu : 1 < s / t := by rw [lt_div_iff₀ ht0]; linarith
  have hc : 0 ≤ readsConst (Paper.bStar b) s t := by
    unfold readsConst maximalConst
    have h1 : 0 ≤ s / t - 1 := by linarith
    have h2 : 0 ≤ s / t := by linarith
    positivity
  have hr := reads_estimate b i P hP x hx w hw hsite A hA (F i) L hL ht hts
  have hG0 : ∀ (a : ι) (n : ℕ), 0 ≤ G i a n := fun a n => by
    rw [hG]; split_ifs
    · exact hF _ _ _
    · exact le_rfl
  have hrw : ∀ (a : ι) (n : ℕ),
      |(if x a + b i * n ∈ A a then F i (A a) (x a + b i * n) else 0)| ^ t =
      G i a n ^ t := fun a n => by rw [← hG, abs_of_nonneg (hG0 a n)]
  simp only [hrw] at hr
  rw [← Finset.sum_sigma' (f := fun a n => w a / (P.card * L a) * G i a n ^ t)]
  exact hr.trans (mul_le_mul_of_nonneg_left (hK i hi) hc)

end Core

end RecordMass

variable {m : ℕ}

open Classical in
/-- Graph node `avoid#size-truncation` (record mass bound, source L920-L923). -/
theorem record_mass_le (b : Fin m → ℤ) (V : Finset (Fin m)) {ι : Type u} [Fintype ι]
    (P : Finset ℤ) (hP : Paper.IsDyadicRoot P) (x : ι → ℤ) (hx : ∀ a, x a ∈ P)
    (w : ι → ℝ) (hw : ∀ a, 0 < w a)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y), w a ≤ 1)
    (A : ι → Finset ℤ) (hA : ∀ a, Paper.IsDyadicIn P (A a) ∧ x a ∈ A a)
    (F : Fin m → Finset ℤ → ℤ → ℝ) (hF : ∀ i B y, 0 ≤ F i B y)
    (L : ι → ℕ) (hL : ∀ a, 0 < L a) {s t : ℝ} (ht : 1 ≤ t) (hVt : (V.card : ℝ) ≤ t) (hts : t < s)
    {K : ℝ} (hK : ∀ i ∈ V,
      (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |F i B y| ^ s) ^ (1 / s) ≤ K)
    (G : Fin m → ι → ℕ → ℝ)
    (hG : ∀ i a n, G i a n = if x a + b i * n ∈ A a then F i (A a) (x a + b i * n) else 0) :
    ∑ a, ∑ n ∈ Finset.Icc 1 (L a), w a / (P.card * L a) * ∏ i ∈ V, G i a n ≤
      (readsConst (Paper.bStar b) s t * K) ^ V.card := by
  set T := Finset.univ.sigma (fun a : ι => Finset.Icc 1 (L a)) with hT
  set σ : (Σ _ : ι, ℕ) → ℝ := fun p => w p.1 / (P.card * L p.1) with hσdef
  have hH := RecordMass.card_pos' hP
  have hσ : ∀ p, 0 ≤ σ p := fun p => by
    have : (0 : ℝ) < L p.1 := by exact_mod_cast hL p.1
    have := hw p.1
    positivity
  have hmass : ∑ p ∈ T, σ p ≤ 1 := RecordMass.mass_le P hP x hx w hsite L hL
  have hG0 : ∀ i (p : Σ _ : ι, ℕ), 0 ≤ G i p.1 p.2 := fun i p => by
    rw [hG]; split_ifs
    · exact hF _ _ _
    · exact le_rfl
  have h := RecordMass.holder T σ hσ hmass V (fun i p => G i p.1 p.2) hG0 hVt
  rw [Finset.sum_sigma' (s := Finset.univ) (t := fun a => Finset.Icc 1 (L a))
    (f := fun a n => w a / (P.card * L a) * ∏ i ∈ V, G i a n)]
  refine h.trans ?_
  have h0 : ∀ i ∈ V, 0 ≤ (∑ p ∈ T, σ p * G i p.1 p.2 ^ t) ^ (1 / t) := fun i _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hσ p)
      (Real.rpow_nonneg (hG0 i p) _)) _
  refine (Finset.prod_le_prod₀ h0 fun i hi =>
    RecordMass.norm_le b V P hP x hx w hw hsite A hA F hF L hL ht hts hK G hG i hi).trans ?_
  rw [Finset.prod_const]

open Classical in
/-- Graph node `avoid#size-truncation` (L956): the combined cost of deleting the entries of
`E` (those with `t_{I_a} ≥ R`) and the records with some `H_j > A₀`. -/
theorem record_deletion_cost (b : Fin m → ℤ) (V : Finset (Fin m)) (hV : V.Nonempty)
    {ι : Type u} [Fintype ι]
    (P : Finset ℤ) (hP : Paper.IsDyadicRoot P) (x : ι → ℤ) (hx : ∀ a, x a ∈ P)
    (w : ι → ℝ) (hw : ∀ a, 0 < w a)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y), w a ≤ 1)
    (A : ι → Finset ℤ) (hA : ∀ a, Paper.IsDyadicIn P (A a) ∧ x a ∈ A a)
    (F : Fin m → Finset ℤ → ℤ → ℝ) (hF : ∀ i B y, 0 ≤ F i B y)
    (L : ι → ℕ) (hL : ∀ a, 0 < L a) {s t : ℝ} (ht : 2 * (V.card : ℝ) ≤ t) (hts : t < s)
    {K : ℝ} (hK : ∀ i ∈ V,
      (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |F i B y| ^ s) ^ (1 / s) ≤ K)
    (G : Fin m → ι → ℕ → ℝ)
    (hG : ∀ i a n, G i a n = if x a + b i * n ∈ A a then F i (A a) (x a + b i * n) else 0)
    (E : Finset ι) {R : ℝ} (hR : 0 < R) (hE : ∑ a ∈ E, w a ≤ (P.card : ℝ) / R)
    {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∑ a, ∑ n ∈ Finset.Icc 1 (L a),
        (if a ∈ E ∨ ∃ j ∈ V, A₀ < G j a n then w a / (P.card * L a) * ∏ i ∈ V, G i a n else 0) ≤
      (readsConst (Paper.bStar b) s t * K) ^ V.card / Real.sqrt R +
        V.card * (readsConst (Paper.bStar b) s t * K) ^ (V.card + 1) / A₀ := by
  set T := Finset.univ.sigma (fun a : ι => Finset.Icc 1 (L a)) with hT
  set σ : (Σ _ : ι, ℕ) → ℝ := fun p => w p.1 / (P.card * L p.1) with hσdef
  set M : ℝ := readsConst (Paper.bStar b) s t * K with hM
  have hH := RecordMass.card_pos' hP
  have hcard : (1 : ℝ) ≤ V.card := by exact_mod_cast hV.card_pos
  have ht1 : 1 ≤ t := by linarith
  have hσ : ∀ p, 0 ≤ σ p := fun p => by
    have : (0 : ℝ) < L p.1 := by exact_mod_cast hL p.1
    have := hw p.1
    positivity
  have hmass : ∑ p ∈ T, σ p ≤ 1 := RecordMass.mass_le P hP x hx w hsite L hL
  have hG0 : ∀ i (p : Σ _ : ι, ℕ), 0 ≤ G i p.1 p.2 := fun i p => by
    rw [hG]; split_ifs
    · exact hF _ _ _
    · exact le_rfl
  have hnorm : ∀ i ∈ V, (∑ p ∈ T, σ p * G i p.1 p.2 ^ t) ^ (1 / t) ≤ M := fun i hi =>
    RecordMass.norm_le b V P hP x hx w hw hsite A hA F hF L hL ht1 hts hK G hG i hi
  have hM0 : 0 ≤ M := by
    obtain ⟨i, hi⟩ := hV
    exact le_trans (Real.rpow_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hσ p)
      (Real.rpow_nonneg (hG0 i p) _)) _) (hnorm i hi)
  set Pr : (Σ _ : ι, ℕ) → ℝ := fun p => ∏ i ∈ V, G i p.1 p.2 with hPr
  have hPr0 : ∀ p, 0 ≤ Pr p := fun p => Finset.prod_nonneg fun i _ => hG0 i p
  -- the squared product
  have hsq : ∑ p ∈ T, σ p * Pr p ^ 2 ≤ (M ^ V.card) ^ 2 := by
    have h := RecordMass.holder_sq T σ hσ hmass V (fun i p => G i p.1 p.2) hG0 ht
    have e : ∀ p, Pr p ^ 2 = ∏ i ∈ V, G i p.1 p.2 ^ 2 := fun p => by
      rw [hPr, Finset.prod_pow]
    simp only [e]
    refine h.trans ?_
    have h0 : ∀ i ∈ V, 0 ≤ ((∑ p ∈ T, σ p * G i p.1 p.2 ^ t) ^ (1 / t)) ^ 2 := fun i _ =>
      sq_nonneg _
    refine (Finset.prod_le_prod₀ h0 fun i hi =>
      pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hσ p)
        (Real.rpow_nonneg (hG0 i p) _)) _) (hnorm i hi) 2).trans ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, mul_comm]
  have hsqrt : Real.sqrt (∑ p ∈ T, σ p * Pr p ^ 2) ≤ M ^ V.card :=
    Real.sqrt_le_iff.2 ⟨pow_nonneg hM0 _, hsq⟩
  -- pointwise split
  set ind : (Σ _ : ι, ℕ) → ℝ := fun p => if p.1 ∈ E then 1 else 0 with hind
  have hpt : ∀ p ∈ T, (if p.1 ∈ E ∨ ∃ j ∈ V, A₀ < G j p.1 p.2 then σ p * Pr p else 0) ≤
      σ p * (ind p * Pr p) + ∑ j ∈ V, (1 / A₀) * (σ p * (G j p.1 p.2 * Pr p)) := by
    intro p _
    have hσp := hσ p
    have hPrp := hPr0 p
    have hind0 : 0 ≤ ind p := by rw [hind]; dsimp only; split_ifs <;> norm_num
    have hsum0 : 0 ≤ ∑ j ∈ V, (1 / A₀) * (σ p * (G j p.1 p.2 * Pr p)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
        (mul_nonneg hσp (mul_nonneg (hG0 j p) hPrp))
    have h1 : 0 ≤ σ p * (ind p * Pr p) := mul_nonneg hσp (mul_nonneg hind0 hPrp)
    split_ifs with hc
    · rcases hc with hc | ⟨j, hj, hjA⟩
      · have : ind p = 1 := by rw [hind]; simp [hc]
        rw [this, one_mul]
        linarith
      · have h2 : σ p * Pr p ≤ (1 / A₀) * (σ p * (G j p.1 p.2 * Pr p)) := by
          have : 1 ≤ G j p.1 p.2 / A₀ := by rw [le_div_iff₀ hA₀]; linarith
          calc σ p * Pr p = (σ p * Pr p) * 1 := (mul_one _).symm
            _ ≤ (σ p * Pr p) * (G j p.1 p.2 / A₀) :=
                mul_le_mul_of_nonneg_left this (mul_nonneg hσp hPrp)
            _ = _ := by ring
        have h3 := Finset.single_le_sum (f := fun j => (1 / A₀) * (σ p * (G j p.1 p.2 * Pr p)))
          (fun j _ => mul_nonneg (by positivity)
            (mul_nonneg hσp (mul_nonneg (hG0 j p) hPrp))) hj
        linarith
    · linarith
  -- bound the two pieces
  have hE1 : ∑ p ∈ T, σ p * ind p ^ 2 ≤ 1 / R := by
    have e : ∀ p, ind p ^ 2 = ind p := fun p => by
      rw [hind]; dsimp only; split_ifs <;> norm_num
    simp only [e]
    have h := RecordMass.sum_sigma_eq hH w L hL (fun a => if a ∈ E then 1 else 0)
    have h' : ∑ p ∈ T, σ p * ind p = (∑ a, w a * (if a ∈ E then 1 else 0)) / P.card := h
    rw [h']
    have : ∑ a, w a * (if a ∈ E then 1 else 0) = ∑ a ∈ E, w a := by
      simp [Finset.sum_ite_mem]
    rw [this, div_le_iff₀ hH]
    calc ∑ a ∈ E, w a ≤ (P.card : ℝ) / R := hE
      _ = 1 / R * P.card := by ring
  have hterm1 : ∑ p ∈ T, σ p * (ind p * Pr p) ≤ M ^ V.card / Real.sqrt R := by
    refine (RecordMass.cs T σ hσ ind Pr).trans ?_
    have hs1 : Real.sqrt (∑ p ∈ T, σ p * ind p ^ 2) ≤ 1 / Real.sqrt R := by
      calc Real.sqrt (∑ p ∈ T, σ p * ind p ^ 2) ≤ Real.sqrt (1 / R) := Real.sqrt_le_sqrt hE1
        _ = 1 / Real.sqrt R := by rw [one_div, Real.sqrt_inv, one_div]
    have hR' : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
    calc Real.sqrt (∑ p ∈ T, σ p * ind p ^ 2) * Real.sqrt (∑ p ∈ T, σ p * Pr p ^ 2)
        ≤ (1 / Real.sqrt R) * M ^ V.card :=
          mul_le_mul hs1 hsqrt (Real.sqrt_nonneg _) (by positivity)
      _ = M ^ V.card / Real.sqrt R := by ring
  have hterm2 : ∀ j ∈ V, ∑ p ∈ T, (1 / A₀) * (σ p * (G j p.1 p.2 * Pr p)) ≤
      (1 / A₀) * (M * M ^ V.card) := by
    intro j hj
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (RecordMass.cs T σ hσ (fun p => G j p.1 p.2) Pr).trans ?_
    have hj2 : Real.sqrt (∑ p ∈ T, σ p * G j p.1 p.2 ^ 2) ≤ M := by
      have h := RecordMass.lp_mono T σ hσ hmass (fun p => G j p.1 p.2) (hG0 j)
        (k := 2) (t := t) two_pos (by linarith)
      simp only [Real.rpow_two] at h
      rw [Real.sqrt_eq_rpow]
      exact h.trans (hnorm j hj)
    exact mul_le_mul hj2 hsqrt (Real.sqrt_nonneg _) hM0
  rw [Finset.sum_sigma' (s := Finset.univ) (t := fun a => Finset.Icc 1 (L a))
    (f := fun a n => if a ∈ E ∨ ∃ j ∈ V, A₀ < G j a n then
      w a / (P.card * L a) * ∏ i ∈ V, G i a n else 0)]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  calc ∑ p ∈ T, σ p * (ind p * Pr p) + ∑ j ∈ V, ∑ p ∈ T, (1 / A₀) * (σ p * (G j p.1 p.2 * Pr p))
      ≤ M ^ V.card / Real.sqrt R + ∑ j ∈ V, (1 / A₀) * (M * M ^ V.card) :=
        add_le_add hterm1 (Finset.sum_le_sum hterm2)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end MultilinearJumps

end
