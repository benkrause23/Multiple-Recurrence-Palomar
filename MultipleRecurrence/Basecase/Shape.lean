module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MultipleRecurrence.Basecase.Local
public import MultipleRecurrence.Analysis.SecondAlternativeDrop
public import MultipleRecurrence.Analysis.LocalAlmostPeriodicity
public import MultipleRecurrence.Analysis.BohrRegular

/-! # Second alternative: shape

`second_alternative_shape`: `local_almost_periodicity` (`Creg = 400`) applied to the kept sets, then
`kept_pairs_mean_square` with `α = b = c₂/100`, `ρ = 1 + c₂/2`.  The containments of the permitted
shape come from `Ω ⊆ Ωc` and `ωc ≤ ωS' ≤ τ ζ/500 · ωS` (no further shrinking is needed). -/

@[expose] public section

open scoped BigOperators Pointwise

namespace MultilinearJumps
namespace BasecaseSetup

namespace W58B

lemma bohrSet_anti {N : ℕ} [NeZero N] {Ω Ω' : Finset (ZMod N)} (h : Ω ⊆ Ω') (ω : ℝ) :
    bohrSet N Ω' ω ⊆ bohrSet N Ω ω := by
  intro x hx
  unfold bohrSet at hx ⊢
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, fun k hk => hx.2 k (h hk)⟩

lemma creg_eq : Creg = 400 := rfl

lemma creg_pos : (0 : ℝ) < Creg := by rw [creg_eq]; norm_num

lemma par_facts (par : Par) : 1 ≤ par.M ∧ 0 < par.c₂ ∧ par.c₂ < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : c0 * par.κ ≤ 1 / 400 := by
      have := par.hκ1
      unfold c0; nlinarith
    have h2 : 0 < c0 * par.κ := by unfold c0; have := par.hκ0; positivity
    rw [par.hM, le_inv_comm₀ one_pos h2]
    simp only [inv_one]; linarith
  · rw [par.hc₂, par.hδ]; have := par.hε0; positivity
  · have h1 : par.δ < 1 := by rw [par.hδ]; have := par.hε1; linarith
    have h0 : 0 < par.δ := by rw [par.hδ]; have := par.hε0; positivity
    rw [par.hc₂]; nlinarith

/-- The data extracted from the two dilation steps. -/
lemma dil_facts (par : Par) {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty)
    {ω ωS : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hS : DilAt par Ω ω ωS) :
    0 < ωS ∧ ωS ≤ 1 ∧ IsRegularBohr Creg N Ω ωS ∧
      ωS ≤ 1 / (Creg * Ω.card) * par.ζ / 500 * ω ∧
      par.ζ / 1000 * ω ≤ Creg * Ω.card * ωS := by
  obtain ⟨s, hs, hωS, hreg⟩ := hS
  have hDpos : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hD1 : (1 : ℝ) ≤ Ω.card := by exact_mod_cast hΩ.card_pos
  have hCD : 0 < Creg * (Ω.card : ℝ) := mul_pos creg_pos hDpos
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  have hτ0 : 0 < 1 / (Creg * (Ω.card : ℝ)) := by positivity
  have hτ1 : 1 / (Creg * (Ω.card : ℝ)) ≤ 1 := by
    rw [div_le_one hCD, creg_eq]; nlinarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hsle : s ≤ 1 / (Creg * Ω.card) * par.ζ / 500 := hs.2
  have hs1 : s ≤ 1 := by
    have := mul_le_mul hτ1 hζ1 hζ0.le zero_le_one
    linarith
  refine ⟨by rw [hωS]; positivity, by rw [hωS]; nlinarith, hωS ▸ hreg, ?_, ?_⟩
  · rw [hωS]; exact mul_le_mul_of_nonneg_right hsle hω0.le
  · have h := hs.1
    have e : Creg * (Ω.card : ℝ) * (1 / (Creg * Ω.card) * par.ζ / 1000) = par.ζ / 1000 := by
      have := creg_pos.ne'
      have := hDpos.ne'
      field_simp
    have h2 : par.ζ / 1000 ≤ Creg * Ω.card * s := by
      calc par.ζ / 1000 = Creg * Ω.card * (1 / (Creg * Ω.card) * par.ζ / 1000) := e.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h hCD.le
    rw [hωS]
    nlinarith

/-- The kept set has at most `2 |S|` elements. -/
private lemma kset_card (par : Par) {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty)
    {ω ωS ωS' : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hS : DilAt par Ω ω ωS)
    (hS' : DilAt par Ω ωS ωS') (F : ZMod N → ℝ) (s₀ : ZMod N) :
    ((Kset par (bohrSet N Ω ω) (bohrSet N Ω ωS) (bohrSet N Ω ωS') F s₀).card : ℝ) ≤
      2 * (bohrSet N Ω ωS).card := by
  obtain ⟨hωS0, hωS1, hregS, -⟩ := dil_facts par hΩ hω0 hω1 hS
  obtain ⟨-, -, -, hle, -⟩ := dil_facts par hΩ hωS0 hωS1 hS'
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  refine difference_set_card_le Creg creg_pos N Ω hΩ ωS hωS0 hωS1 hregS (bohrSet N Ω ωS')
    (ζ := par.ζ / 500) (by positivity) (by linarith) ?_ s₀ _ ?_
  · refine (BohrRegular.bohrSet_mono Ω ?_)
    calc _ ≤ _ := hle
      _ = 1 / (Creg * Ω.card) * (par.ζ / 500) * ωS := by ring
  · intro d hd
    unfold Kset at hd
    obtain ⟨a, ha, s, hs, hd⟩ := (Finset.mem_filter.mp hd).2.1
    exact ⟨a, ha, s, hs, hd⟩

/-- Shrinking is not needed: the output of `localap` is already a permitted shape. -/
private lemma permitted_of_localap (par : Par) {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)}
    (hΩ : Ω.Nonempty) {ωS ωS' : ℝ} (hωS0 : 0 < ωS) (hωS1 : ωS ≤ 1)
    (hS' : DilAt par Ω ωS ωS') {ΩC : Finset (ZMod N)} {ωC : ℝ} (hsub : Ω ⊆ ΩC)
    (hωC0 : 0 < ωC) (hωCle : ωC ≤ ωS') (hregC : IsRegularBohr Creg N ΩC ωC) {A W₀ : ℝ}
    (hcard : (ΩC.card : ℝ) ≤ Ω.card + A) (hlog : Real.log (ωS' / ωC) ≤ W₀) :
    PermittedAt par A (W₀ + Real.log (2000 * Creg * Ω.card / par.ζ)) Ω ωS ΩC ωC := by
  obtain ⟨hωS'0, hωS'1, -, hle, hge⟩ := dil_facts par hΩ hωS0 hωS1 hS'
  have hDpos : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hCD : 0 < Creg * (Ω.card : ℝ) := mul_pos creg_pos hDpos
  have hζ0 := par.hζ0
  have hΩC : ΩC.Nonempty := hΩ.mono hsub
  have hΩCcard : (1 : ℝ) ≤ ΩC.card := by exact_mod_cast hΩC.card_pos
  have hτζ : 0 ≤ 1 / (Creg * (Ω.card : ℝ)) * par.ζ * ωS := by positivity
  have hωCS' : ωC ≤ 1 / (Creg * Ω.card) * par.ζ / 500 * ωS := hωCle.trans hle
  refine ⟨hΩC, hωC0, hωCle.trans hωS'1, hregC, ?_, ?_, hcard, ?_⟩
  · intro x hx
    refine BohrRegular.bohrSet_mono Ω ?_ (bohrSet_anti hsub _ hx)
    linarith
  · intro x hx
    refine BohrRegular.bohrSet_mono Ω ?_ (bohrSet_anti hsub _ (by unfold bohrPlus at hx; exact hx))
    have hinv : 1 / (Creg * (ΩC.card : ℝ)) ≤ 1 := by
      have hpos : 0 < Creg * (ΩC.card : ℝ) := mul_pos creg_pos (by linarith)
      have h4 : (400 : ℝ) * 1 ≤ Creg * ΩC.card := by
        rw [creg_eq]; exact mul_le_mul_of_nonneg_left hΩCcard (by norm_num)
      rw [div_le_one hpos]; linarith
    have h5 := mul_le_mul_of_nonneg_right hinv hωC0.le
    have e1 : (1 + 1 / (Creg * (ΩC.card : ℝ))) * ωC =
        ωC + 1 / (Creg * (ΩC.card : ℝ)) * ωC := by ring
    have e2 : 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 500 * ωS =
        1 / (Creg * (Ω.card : ℝ)) * par.ζ * ωS / 500 := by ring
    have e3 : 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 50 * ωS =
        1 / (Creg * (Ω.card : ℝ)) * par.ζ * ωS / 50 := by ring
    rw [e1, e3]
    rw [e2] at hωCS'
    linarith
  · have h1 : ωS / ωS' ≤ 2000 * Creg * Ω.card / par.ζ := by
      rw [div_le_div_iff₀ hωS'0 hζ0]
      nlinarith [mul_pos hωS0 hζ0]
    have h2 : Real.log (ωS / ωS') ≤ Real.log (2000 * Creg * Ω.card / par.ζ) :=
      Real.log_le_log (div_pos hωS0 hωS'0) h1
    have e : ωS / ωC = (ωS / ωS') * (ωS' / ωC) := by field_simp
    have hl : Real.log (ωS / ωC) = Real.log (ωS / ωS') + Real.log (ωS' / ωC) := by
      rw [e, Real.log_mul (div_pos hωS0 hωS'0).ne' (div_pos hωS'0 hωC0).ne']
    rw [hl, add_comm]
    exact add_le_add hlog h2

end W58B

open W58B in
set_option linter.unusedVariables false in
/-- The shape: `localap` (`local_almost_periodicity`, `Creg = 400`, `hdil := exists_regular_dilate`)
applied to the kept sets, then shrunk by `exists_regular_dilate` (the almost-periodicity
conclusion is monotone in `C - C`, and `B(Ω_C, w) ⊆ B(Ω', w)` since `Ω' ⊆ Ω_C`), which supplies the
containments `C ⊆ S_{τ_D ζ/100}`, `C⁺ ⊆ S_{τ_D ζ/50}` that the statement of `localap` does not
record.  Then `kept_pairs_mean_square` with `α = b = c₂/100` and `ρ = 1 + c₂/2`.
Constants `2000`, `100/c₂`, and the exponent `cap` are placeholders (absolute).
(In the proof no shrinking is needed: `Ω ⊆ Ωc` and `ωc ≤ ωS' ≤ τ ζ/500 · ωS` already give the
containments.) -/
theorem second_alternative_shape :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ (par : Par) {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)} {ω ωS ωS' : ℝ}
      (hΩ : Ω.Nonempty) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr Creg N Ω ω)
      (hS : DilAt par Ω ω ωS) (hS' : DilAt par Ω ωS ωS') {F : ZMod N → ℝ}
      (hF0 : ∀ x, 0 ≤ F x) {q : ℕ} (s₀ : ZMod N) (A₁ A₂ : Finset (ZMod N))
      (hA₁ : A₁ ⊆ bohrSet N Ω ωS) (hA₂ : A₂ ⊆ (bohrSet N Ω ωS').image (s₀ + ·))
      (hd₁ : Real.exp (-(1 + q * Real.log (2 * par.M ^ 2))) * (bohrSet N Ω ωS).card ≤ A₁.card)
      (hd₂ : Real.exp (-(1 + q * Real.log (2 * par.M ^ 2))) * (bohrSet N Ω ωS').card ≤ A₂.card)
      (hbad : 1 - par.c₂ / 100 ≤ (((A₁ ×ˢ A₂).filter fun a =>
          a.1 - a.2 ∈ Kset par (bohrSet N Ω ω) (bohrSet N Ω ωS) (bohrSet N Ω ωS') F s₀).card : ℝ) /
        (A₁.card * A₂.card)),
      ∃ (Ωc : Finset (ZMod N)) (ωc : ℝ),
        PermittedAt par ((2 + (1 + q * Real.log (2 * par.M ^ 2)) + 100 / par.c₂) ^ cap)
          ((2 + Ω.card + (1 + q * Real.log (2 * par.M ^ 2)) + 100 / par.c₂) ^ cap +
            Real.log (2000 * Creg * Ω.card / par.ζ)) Ω ωS Ωc ωc ∧
        (1 + par.c₂ / 2) * (1 - par.c₂ / 50) ≤ ((bohrSet N Ω ω).card : ℝ)⁻¹ *
          ∑ x, (avg (bohrSet N Ωc ωc) fun t => F (x + t)) ^ 2 := by
  have hdil : ∀ (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)), Ω.Nonempty →
      ∀ ω a : ℝ, 0 < ω → ω ≤ 1 → 0 < a → a ≤ 1 →
        ∃ s ∈ Set.Icc (a / 2) a, IsRegularBohr Creg N Ω (s * ω) :=
    fun N _ Ω hΩ ω a h1 h2 h3 h4 => BohrRegular.regular_dilate_aux N Ω hΩ ω a h1 h2 h3 h4
  obtain ⟨c₀, hc₀⟩ := local_almost_periodicity Creg creg_pos hdil
  refine ⟨max c₀ 0, le_max_right _ _, ?_⟩
  intro par N _ Ω ω ωS ωS' hΩ hω0 hω1 hreg hS hS' F hF0 q s₀ A₁ A₂ hA₁ hA₂ hd₁ hd₂ hbad
  obtain ⟨hωS0, hωS1, hregS, -⟩ := dil_facts par hΩ hω0 hω1 hS
  obtain ⟨hωS'0, hωS'1, hregS', -⟩ := dil_facts par hΩ hωS0 hωS1 hS'
  have hKcard := kset_card par hΩ hω0 hω1 hS hS' F s₀
  have hD1 : (1 : ℝ) ≤ Ω.card := by exact_mod_cast hΩ.card_pos
  obtain ⟨hM1, hc₂0, hc₂1⟩ := par_facts par
  have hlog0 : 0 ≤ Real.log (2 * par.M ^ 2) := Real.log_nonneg (by nlinarith)
  have hq1 : 1 ≤ 1 + (q : ℝ) * Real.log (2 * par.M ^ 2) := by
    have : 0 ≤ (q : ℝ) * Real.log (2 * par.M ^ 2) := mul_nonneg (Nat.cast_nonneg _) hlog0
    linarith
  generalize 1 + (q : ℝ) * Real.log (2 * par.M ^ 2) = q' at hd₁ hd₂ hq1 ⊢
  have hα0 : 0 < par.c₂ / 100 := by positivity
  have hα1 : par.c₂ / 100 < 1 / 2 := by linarith
  have hmem : ∀ d ∈ Kset par (bohrSet N Ω ω) (bohrSet N Ω ωS) (bohrSet N Ω ωS') F s₀,
      1 + par.c₂ / 2 ≤ RF (bohrSet N Ω ω) F d := by
    intro d hd
    unfold Kset at hd
    exact (Finset.mem_filter.mp hd).2.2
  obtain ⟨ΩC, ωC, hsub, hωC0, hωCle, hregC, hcard, hlog, hap⟩ :=
    hc₀ N Ω Ω ωS ωS' Ω.card A₁ A₂ _ s₀ q' (par.c₂ / 100) rfl rfl hΩ.card_pos hωS0 hωS1 hωS'0
      hωS'1 hregS hregS' hA₁ hA₂ hq1 hd₁ hd₂ hKcard hα0 hα1
  have hbase : (1 : ℝ) ≤ 2 + q' + 100 / par.c₂ := by
    have : 0 < 100 / par.c₂ := by positivity
    linarith
  have hexp : ∀ x : ℝ, 1 ≤ x → x ^ c₀ ≤ x ^ (max c₀ 0) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
  rw [inv_div] at hcard hlog
  refine ⟨ΩC, ωC, permitted_of_localap par hΩ hωS0 hωS1 hS' hsub hωC0 hωCle hregC
    (hcard.trans (add_le_add_right (hexp _ hbase) _))
    (hlog.trans (hexp _ (by linarith))), ?_⟩
  have hA₁c : 0 < (A₁.card : ℝ) := lt_of_lt_of_le
    (mul_pos (Real.exp_pos _) (BohrRegular.cardR_pos Ω hωS0.le)) hd₁
  have hA₂c : 0 < (A₂.card : ℝ) := lt_of_lt_of_le
    (mul_pos (Real.exp_pos _) (BohrRegular.cardR_pos Ω hωS'0.le)) hd₂
  have hA₁ne : A₁.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA₁c)
  have hA₂ne : A₂.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA₂c)
  have hCne : (bohrSet N ΩC ωC).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (BohrRegular.cardR_pos ΩC hωC0.le))
  have hm : 0 < ((bohrSet N Ω ω).card : ℝ) := BohrRegular.cardR_pos Ω hω0.le
  have hK : ∀ z ∈ Kset par (bohrSet N Ω ω) (bohrSet N Ω ωS) (bohrSet N Ω ωS') F s₀,
      1 + par.c₂ / 2 ≤ ((bohrSet N Ω ω).card : ℝ)⁻¹ * ∑ x, F (x + z) * F x :=
    fun z hz => hmem z hz
  have := kept_pairs_mean_square A₁ A₂ _ (bohrSet N ΩC ωC) hA₁ne hA₂ne hCne F hF0
    (m := ((bohrSet N Ω ω).card : ℝ)) (ρ := 1 + par.c₂ / 2) (b := par.c₂ / 100)
    (α := par.c₂ / 100) hm (by linarith) hK hbad hap
  calc (1 + par.c₂ / 2) * (1 - par.c₂ / 50)
      = (1 + par.c₂ / 2) * (1 - par.c₂ / 100 - par.c₂ / 100) := by ring
    _ ≤ _ := this

end BasecaseSetup
end MultilinearJumps

end
