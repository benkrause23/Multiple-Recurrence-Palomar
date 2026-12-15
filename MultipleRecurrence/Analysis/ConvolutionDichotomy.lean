module

public import MultipleRecurrence.Analysis.AutocorrelationMoments
public import MultipleRecurrence.Analysis.ConvolutionMomentCS
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-! # The dichotomy for the localized convolution

Appendix A, lemma `basecase`, step "two alternatives": given the boundary errors, either the
localized convolution `F₁ *_L F₂` is `δ`-close to `1` in `L^{2j}(ν)`, or one of the
autocorrelations `R_F` has a large `L^q(ν)` norm for some even `2j ≤ q ≤ 2 R₀ j`. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace ConvolutionDichotomy

variable {G : Type u} [AddCommGroup G] [Fintype G]

/-- The expectation against `ν = m_S * m_S`, as a double average over `S × S`. -/
noncomputable def Ev (S : Finset G) (g : G → G → ℝ) : ℝ :=
  ((S.card : ℝ)⁻¹) ^ 2 * ∑ s ∈ S, ∑ s' ∈ S, g s s'

/-- The `L^n(ν)` norm of a function of `(s, s')`. -/
noncomputable def nrm (S : Finset G) (n : ℕ) (g : G → G → ℝ) : ℝ :=
  (Ev S (fun s s' => |g s s'| ^ n)) ^ ((n : ℝ)⁻¹)

omit [AddCommGroup G] [Fintype G] in
lemma Ev_nonneg (S : Finset G) {g : G → G → ℝ} (h : ∀ s ∈ S, ∀ s' ∈ S, 0 ≤ g s s') :
    0 ≤ Ev S g :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun s' hs' => h s hs s' hs')

omit [AddCommGroup G] [Fintype G] in
lemma nrm_nonneg (S : Finset G) (n : ℕ) (g : G → G → ℝ) : 0 ≤ nrm S n g :=
  Real.rpow_nonneg (Ev_nonneg S fun _ _ _ _ => by positivity) _

omit [AddCommGroup G] [Fintype G] in
lemma nrm_pow (S : Finset G) {n : ℕ} (hn : n ≠ 0) (g : G → G → ℝ) :
    (nrm S n g) ^ n = Ev S (fun s s' => |g s s'| ^ n) :=
  Real.rpow_inv_natCast_pow (Ev_nonneg S fun _ _ _ _ => by positivity) hn

omit [AddCommGroup G] [Fintype G] in
lemma nrm_add (S : Finset G) {n : ℕ} (hn : 1 ≤ n) (f g : G → G → ℝ) :
    nrm S n (fun s s' => f s s' + g s s') ≤ nrm S n f + nrm S n g := by
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ h : G → G → ℝ, nrm S n h = (((S.card : ℝ)⁻¹) ^ 2) ^ ((n : ℝ)⁻¹) *
      (∑ i ∈ S ×ˢ S, |h i.1 i.2| ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) := by
    intro h
    unfold nrm Ev
    rw [Real.mul_rpow (by positivity) (by positivity), Finset.sum_product]
    simp only [Real.rpow_natCast]
  rw [key, key f, key g, ← mul_add]
  gcongr
  have := Real.Lp_add_le (S ×ˢ S) (fun i => f i.1 i.2) (fun i => g i.1 i.2) hp
  simpa [one_div] using this

omit [AddCommGroup G] [Fintype G] in
lemma nrm_le (S : Finset G) (hS : S.Nonempty) {n : ℕ} (hn : n ≠ 0) (g : G → G → ℝ) {ε : ℝ}
    (h : ∀ s ∈ S, ∀ s' ∈ S, |g s s'| ≤ ε) : nrm S n g ≤ ε := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h s₀ hs₀ s₀ hs₀)
  have hcard : (S.card : ℝ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.2 ⟨s₀, hs₀⟩
    positivity
  have h1 : Ev S (fun s s' => |g s s'| ^ n) ≤ ε ^ n := by
    unfold Ev
    calc ((S.card : ℝ)⁻¹) ^ 2 * ∑ s ∈ S, ∑ s' ∈ S, |g s s'| ^ n
        ≤ ((S.card : ℝ)⁻¹) ^ 2 * ∑ _s ∈ S, ∑ _s' ∈ S, ε ^ n := by
          gcongr with s hs s' hs'
          exact h s hs s' hs'
      _ = ε ^ n := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp
  calc nrm S n g ≤ (ε ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Ev_nonneg S fun _ _ _ _ => by positivity) h1 (by positivity)
    _ = ε := Real.pow_rpow_inv_natCast hε hn

omit [Fintype G] in
lemma sum_sub_eq_sum_add (S : Finset G) (hS : ∀ s ∈ S, -s ∈ S) (g : G → ℝ) :
    ∑ s ∈ S, ∑ s' ∈ S, g (s - s') = ∑ s ∈ S, ∑ s' ∈ S, g (s + s') := by
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) (fun x hx => hS x hx)
    (fun x hx => hS x hx) (by simp) (by simp) (fun x _ => by simp [sub_eq_add_neg])

lemma Ev_autocorr_nonneg (S : Finset G) (hS : ∀ s ∈ S, -s ∈ S) (L : Finset G) (a : G → ℝ)
    (k : ℕ) :
    0 ≤ Ev S (fun s s' => ((L.card : ℝ)⁻¹ * ∑ x, a (x + (s + s')) * a x) ^ k) := by
  unfold Ev
  have h := autocorrelation_moments_nonneg S a k
  have hs := sum_sub_eq_sum_add S hS (fun t => (∑ x, a (x + t) * a x) ^ k)
  have e : ∑ s ∈ S, ∑ s' ∈ S, ((L.card : ℝ)⁻¹ * ∑ x, a (x + (s + s')) * a x) ^ k =
      ((L.card : ℝ)⁻¹) ^ k *
        ∑ s ∈ S, ∑ s' ∈ S, (∑ x, a (x + (s - s')) * a x) ^ k := by
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [mul_pow]
  rw [e]
  positivity

lemma Ev_conv_le (S : Finset G) (hS : ∀ s ∈ S, -s ∈ S) (L : Finset G) (a F : G → ℝ) (n : ℕ) :
    Ev S (fun s s' => ((L.card : ℝ)⁻¹ * ∑ x, a x * F (s + s' - x)) ^ n) ≤
      Real.sqrt (Ev S (fun s s' => ((L.card : ℝ)⁻¹ * ∑ x, a (x + (s + s')) * a x) ^ n)) *
        Real.sqrt (Ev S (fun s s' => ((L.card : ℝ)⁻¹ * ∑ x, F (x + (s + s')) * F x) ^ n)) := by
  have hCS := convolution_moment_cauchy_schwarz S a F n
  have hsA := sum_sub_eq_sum_add S hS (fun t => (∑ x, a (x + t) * a x) ^ n)
  have hsF := sum_sub_eq_sum_add S hS (fun t => (∑ x, F (x + t) * F x) ^ n)
  set K : ℝ := ((S.card : ℝ)⁻¹) ^ 2 * ((L.card : ℝ)⁻¹) ^ n with hK
  have hK0 : 0 ≤ K := by positivity
  have e : ∀ H : G → G → ℝ, ∑ s ∈ S, ∑ s' ∈ S, ((L.card : ℝ)⁻¹ * H s s') ^ n =
      ((L.card : ℝ)⁻¹) ^ n * ∑ s ∈ S, ∑ s' ∈ S, H s s' ^ n := by
    intro H
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [mul_pow]
  have eL : Ev S (fun s s' => ((L.card : ℝ)⁻¹ * ∑ x, a x * F (s + s' - x)) ^ n) =
      K * ∑ s₁ ∈ S, ∑ s₂ ∈ S, (∑ x, a x * F (s₁ + s₂ - x)) ^ n := by
    unfold Ev
    rw [e (fun s s' => ∑ x, a x * F (s + s' - x)), hK]
    ring
  have eA : Ev S (fun s s' => ((L.card : ℝ)⁻¹ * ∑ x, a (x + (s + s')) * a x) ^ n) =
      K * ∑ s ∈ S, ∑ s' ∈ S, (∑ x, a (x + (s - s')) * a x) ^ n := by
    unfold Ev
    rw [e (fun s s' => ∑ x, a (x + (s + s')) * a x), hK, hsA]
    ring
  have eF : Ev S (fun s s' => ((L.card : ℝ)⁻¹ * ∑ x, F (x + (s + s')) * F x) ^ n) =
      K * ∑ s ∈ S, ∑ s' ∈ S, (∑ x, F (x + (s - s')) * F x) ^ n := by
    unfold Ev
    rw [e (fun s s' => ∑ x, F (x + (s + s')) * F x), hK, hsF]
    ring
  rw [eL, eA, eF, Real.sqrt_mul hK0, Real.sqrt_mul hK0]
  have hsq : ∀ x y : ℝ, K * (x * y) = Real.sqrt K * x * (Real.sqrt K * y) := fun x y => by
    rw [show Real.sqrt K * x * (Real.sqrt K * y) = (Real.sqrt K * Real.sqrt K) * (x * y) by ring,
      Real.mul_self_sqrt hK0]
  calc K * ∑ s₁ ∈ S, ∑ s₂ ∈ S, (∑ x, a x * F (s₁ + s₂ - x)) ^ n
      ≤ K * (Real.sqrt (∑ s ∈ S, ∑ s' ∈ S, (∑ x, a (x + (s - s')) * a x) ^ n) *
        Real.sqrt (∑ s ∈ S, ∑ s' ∈ S, (∑ x, F (x + (s - s')) * F x) ^ n)) :=
        mul_le_mul_of_nonneg_left hCS hK0
    _ = _ := hsq _ _

end ConvolutionDichotomy

open ConvolutionDichotomy

theorem dichotomy_of_boundary_errors {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (L S : Finset G) (hL : L.Nonempty) (hS : S.Nonempty) (hSsymm : ∀ s ∈ S, -s ∈ S)
    (F₁ F₂ : G → ℝ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 1000 * ε ≤ δ ^ 2) {j : ℕ}
    (hj : 1 ≤ j)
    (herr₁ : ∀ s ∈ S, ∀ s' ∈ S,
      |(L.card : ℝ)⁻¹ * ∑ x, (if x ∈ L then (1 : ℝ) else 0) * F₂ (s + s' - x) - 1| ≤ ε)
    (herr₂ : ∀ s ∈ S, ∀ s' ∈ S,
      |(L.card : ℝ)⁻¹ * ∑ x, F₁ (x + (s + s')) * F₁ x - 1 -
        (L.card : ℝ)⁻¹ * ∑ x, (F₁ (x + (s + s')) - if x + (s + s') ∈ L then 1 else 0) *
          (F₁ x - if x ∈ L then 1 else 0)| ≤ ε) :
    ((S.card : ℝ)⁻¹) ^ 2 * ∑ s ∈ S, ∑ s' ∈ S,
        |(L.card : ℝ)⁻¹ * ∑ x, F₁ x * F₂ (s + s' - x) - 1| ^ (2 * j) ≤ δ ^ (2 * j) ∨
      ∃ F : G → ℝ, (F = F₁ ∨ F = F₂) ∧ ∃ q : ℕ, Even q ∧ 2 * j ≤ q ∧ q ≤ 2 * ⌈32 / δ ^ 2⌉₊ * j ∧
        (1 + 2 * (δ ^ 2 / 1000)) ^ q ≤
          ((S.card : ℝ)⁻¹) ^ 2 * ∑ s ∈ S, ∑ s' ∈ S,
            |(L.card : ℝ)⁻¹ * ∑ x, F (x + (s + s')) * F x| ^ q := by
  have _ := hL
  by_cases h1 : ((S.card : ℝ)⁻¹) ^ 2 * ∑ s ∈ S, ∑ s' ∈ S,
        |(L.card : ℝ)⁻¹ * ∑ x, F₁ x * F₂ (s + s' - x) - 1| ^ (2 * j) ≤ δ ^ (2 * j)
  · exact Or.inl h1
  refine Or.inr ?_
  replace h1 := not_le.1 h1
  set n : ℕ := 2 * j with hn
  set R₀ : ℕ := ⌈32 / δ ^ 2⌉₊ with hR₀def
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 ≤ n := by omega
  have hnev : Even n := ⟨j, by omega⟩
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hεδ : ε ≤ δ / 1000 := by nlinarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (herr₁ _ hS.choose_spec _ hS.choose_spec)
  have hR₀ge : 32 / δ ^ 2 ≤ (R₀ : ℝ) := Nat.le_ceil _
  have hR₀1 : 1 ≤ R₀ := by
    have : (0 : ℝ) < 32 / δ ^ 2 := by positivity
    exact Nat.ceil_pos.2 this
  -- the functions
  set a : G → ℝ := fun x => F₁ x - if x ∈ L then 1 else 0 with ha
  set Cv : G → G → ℝ := fun s s' => (L.card : ℝ)⁻¹ * ∑ x, F₁ x * F₂ (s + s' - x) - 1 with hCv
  set P : G → G → ℝ := fun s s' => (L.card : ℝ)⁻¹ * ∑ x, a x * F₂ (s + s' - x) with hP
  set Q : G → G → ℝ := fun s s' =>
    (L.card : ℝ)⁻¹ * ∑ x, (if x ∈ L then (1 : ℝ) else 0) * F₂ (s + s' - x) - 1 with hQ
  have hCvPQ : Cv = fun s s' => P s s' + Q s s' := by
    funext s s'
    simp only [hCv, hP, hQ, ha, sub_mul, Finset.sum_sub_distrib, mul_sub]
    ring
  have hnQ : nrm S n Q ≤ ε := nrm_le S hS hn0 Q herr₁
  have hnCv : δ < nrm S n Cv := by
    have h2 : δ ^ n < Ev S (fun s s' => |Cv s s'| ^ n) := h1
    calc δ = (δ ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hδ0.le hn0).symm
      _ < _ := Real.rpow_lt_rpow (by positivity) h2 (by positivity)
  have hnP : δ / 2 ≤ nrm S n P := by
    have := nrm_add S hn1 P Q
    rw [← hCvPQ] at this
    linarith
  -- moments
  set Ra : G → G → ℝ := fun s s' => (L.card : ℝ)⁻¹ * ∑ x, a (x + (s + s')) * a x with hRa
  set Rb : G → G → ℝ := fun s s' => (L.card : ℝ)⁻¹ * ∑ x, F₂ (x + (s + s')) * F₂ x with hRb
  have hPmom : (δ / 2) ^ n ≤ Ev S (fun s s' => P s s' ^ n) := by
    have h3 : (δ / 2) ^ n ≤ (nrm S n P) ^ n := pow_le_pow_left₀ (by positivity) hnP n
    rw [nrm_pow S hn0] at h3
    simpa [hnev.pow_abs] using h3
  have hCS : Ev S (fun s s' => P s s' ^ n) ≤
      Real.sqrt (Ev S (fun s s' => Ra s s' ^ n)) * Real.sqrt (Ev S (fun s s' => Rb s s' ^ n)) :=
    Ev_conv_le S hSsymm L a F₂ n
  have hMA : 0 ≤ Ev S (fun s s' => Ra s s' ^ n) := Ev_autocorr_nonneg S hSsymm L a n
  have hMF : 0 ≤ Ev S (fun s s' => Rb s s' ^ n) := Ev_autocorr_nonneg S hSsymm L F₂ n
  by_cases hcase : (2 : ℝ) ^ n ≤ Ev S (fun s s' => Rb s s' ^ n)
  · refine ⟨F₂, Or.inr rfl, n, hnev, le_rfl, ?_, ?_⟩
    · have : 1 ≤ R₀ := hR₀1
      nlinarith
    · have h4 : (1 + 2 * (δ ^ 2 / 1000)) ^ n ≤ 2 ^ n :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) n
      refine h4.trans (hcase.trans (le_of_eq ?_))
      change Ev S (fun s s' => Rb s s' ^ n) = Ev S (fun s s' => |Rb s s'| ^ n)
      simp only [hnev.pow_abs]
  · replace hcase := not_le.1 hcase
    -- large autocorrelation moment of A
    have hMAlarge : (δ ^ 2 / 8) ^ n ≤ Ev S (fun s s' => Ra s s' ^ n) := by
      have hs1 : ((δ / 2) ^ n) ^ 2 ≤
          Ev S (fun s s' => Ra s s' ^ n) * Ev S (fun s s' => Rb s s' ^ n) := by
        have h5 : ((δ / 2) ^ n) ^ 2 ≤ (Real.sqrt (Ev S (fun s s' => Ra s s' ^ n)) *
            Real.sqrt (Ev S (fun s s' => Rb s s' ^ n))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hPmom.trans hCS) 2
        rwa [mul_pow, Real.sq_sqrt hMA, Real.sq_sqrt hMF] at h5
      have hs2 : (δ ^ 2 / 8) ^ n * 2 ^ n ≤ Ev S (fun s s' => Ra s s' ^ n) * 2 ^ n := by
        calc (δ ^ 2 / 8) ^ n * 2 ^ n = ((δ / 2) ^ n) ^ 2 := by
              rw [← mul_pow, show δ ^ 2 / 8 * 2 = (δ / 2) ^ 2 by ring, ← pow_mul, ← pow_mul,
                mul_comm]
          _ ≤ _ := hs1
          _ ≤ _ := mul_le_mul_of_nonneg_left hcase.le hMA
      exact le_of_mul_le_mul_right hs2 (by positivity)
    have hsum : ∀ φ : G → G → ℝ,
        ∑ i ∈ S ×ˢ S, ((S.card : ℝ)⁻¹) ^ 2 * φ i.1 i.2 = Ev S φ := by
      intro φ
      unfold Ev
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
    have hbin := binomial_moment_lower (S ×ˢ S) (fun _ => ((S.card : ℝ)⁻¹) ^ 2)
      (fun i => Ra i.1 i.2) (fun _ _ => by positivity)
      (fun k => (Ev_autocorr_nonneg S hSsymm L a k).trans_eq
        (hsum (fun s s' => Ra s s' ^ k)).symm) hδ0 hj hR₀ge
      (hMAlarge.trans_eq (hsum (fun s s' => Ra s s' ^ n)).symm)
    have hbin' : (4 : ℝ) ^ n ≤ Ev S (fun s s' => (1 + Ra s s') ^ (2 * R₀ * j)) :=
      hbin.trans_eq (hsum (fun s s' => (1 + Ra s s') ^ (2 * R₀ * j)))
    set q : ℕ := 2 * R₀ * j with hq
    have hq0 : q ≠ 0 := by positivity
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
    have hqev : Even q := ⟨R₀ * j, by rw [hq]; ring⟩
    refine ⟨F₁, Or.inl rfl, q, hqev, by rw [hq]; nlinarith, le_rfl, ?_⟩
    by_contra hlt
    replace hlt := not_le.1 hlt
    set RF1 : G → G → ℝ := fun s s' => (L.card : ℝ)⁻¹ * ∑ x, F₁ (x + (s + s')) * F₁ x with hRF1
    set Φ : G → G → ℝ := fun s s' => 1 + Ra s s' with hΦ
    have hnR : nrm S q RF1 < 1 + 2 * (δ ^ 2 / 1000) := by
      have hlt' : Ev S (fun s s' => |RF1 s s'| ^ q) < (1 + 2 * (δ ^ 2 / 1000)) ^ q := hlt
      calc nrm S q RF1 < ((1 + 2 * (δ ^ 2 / 1000)) ^ q) ^ ((q : ℝ)⁻¹) :=
            Real.rpow_lt_rpow (Ev_nonneg S fun _ _ _ _ => by positivity) hlt' (by positivity)
        _ = _ := Real.pow_rpow_inv_natCast (by positivity) hq0
    have hΦsum : Φ = fun s s' => RF1 s s' + -(RF1 s s' - 1 - Ra s s') := by
      funext s s'
      simp only [hΦ]
      ring
    have hnΦ : nrm S q Φ ≤ nrm S q RF1 + ε := by
      have h6 := nrm_add S hq1 RF1 (fun s s' => -(RF1 s s' - 1 - Ra s s'))
      have h7 : nrm S q (fun s s' => -(RF1 s s' - 1 - Ra s s')) ≤ ε :=
        nrm_le S hS hq0 _ fun s hs s' hs' => by
          rw [abs_neg]
          exact herr₂ s hs s' hs'
      rw [← hΦsum] at h6
      linarith
    have hpowΦ : (nrm S q Φ) ^ q = Ev S (fun s s' => (1 + Ra s s') ^ q) := by
      rw [nrm_pow S hq0]
      simp only [hqev.pow_abs, hΦ]
    have hlt2 : nrm S q Φ < 1 + 2 * (δ ^ 2 / 1000) + ε := by linarith
    have hlt3 : (nrm S q Φ) ^ q < (1 + 2 * (δ ^ 2 / 1000) + ε) ^ q :=
      pow_lt_pow_left₀ hlt2 (nrm_nonneg S q Φ) hq0
    -- the final numerical comparison
    have hτ : (1 + 2 * (δ ^ 2 / 1000) + ε) ^ q ≤ (4 : ℝ) ^ n := by
      have hx : 1 + 2 * (δ ^ 2 / 1000) + ε ≤ Real.exp (3 * δ ^ 2 / 1000) := by
        have := Real.add_one_le_exp (3 * δ ^ 2 / 1000)
        nlinarith
      have hR₀le : (R₀ : ℝ) * δ ^ 2 ≤ 33 := by
        have h8 : (R₀ : ℝ) < 32 / δ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
        have h9 : (R₀ : ℝ) * δ ^ 2 < (32 / δ ^ 2 + 1) * δ ^ 2 :=
          mul_lt_mul_of_pos_right h8 hδ2
        have h10 : (32 / δ ^ 2 + 1) * δ ^ 2 = 32 + δ ^ 2 := by field_simp
        nlinarith
      have h11 : (1 + 2 * (δ ^ 2 / 1000) + ε) ^ R₀ ≤ 4 := by
        calc (1 + 2 * (δ ^ 2 / 1000) + ε) ^ R₀ ≤ Real.exp (3 * δ ^ 2 / 1000) ^ R₀ :=
              pow_le_pow_left₀ (by positivity) hx R₀
          _ = Real.exp (R₀ * (3 * δ ^ 2 / 1000)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by nlinarith)
          _ ≤ 4 := by have := Real.exp_one_lt_d9; linarith
      calc (1 + 2 * (δ ^ 2 / 1000) + ε) ^ q
          = ((1 + 2 * (δ ^ 2 / 1000) + ε) ^ R₀) ^ n := by
            rw [← pow_mul, hq, hn]; congr 1; ring
        _ ≤ 4 ^ n := pow_le_pow_left₀ (by positivity) h11 n
    have : (4 : ℝ) ^ n < (4 : ℝ) ^ n :=
      calc (4 : ℝ) ^ n ≤ _ := hbin'
        _ = (nrm S q Φ) ^ q := hpowΦ.symm
        _ < _ := hlt3
        _ ≤ _ := hτ
    exact lt_irrefl _ this

end MultilinearJumps

end
