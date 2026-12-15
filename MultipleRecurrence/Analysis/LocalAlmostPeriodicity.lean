module

public import MultipleRecurrence.Analysis.LocalAlmostPeriodicityAux
public import MultipleRecurrence.Analysis.LocalAlmostPeriodicityNum

/-! # Lemma `localap`: local almost-periodicity
Assembly of the sampling approximation, the translation set, the smoothing estimates and the
large-spectrum Bohr set into the local almost-periodicity lemma (Appendix A of the source). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
open Pointwise

namespace MultilinearJumps

namespace LocalAlmostPeriodicity

lemma cfourier_unifProb_eq {N : ℕ} [NeZero N] (X : Finset (ZMod N)) (k : ZMod N) :
    cfourier N (unifProb N X) k = (X.card : ℂ)⁻¹ * ∑ x ∈ X, (starRingEnd ℂ) (zchar N k x) := by
  rw [Smoothing.cfourier_unifProb, map_mul, map_sum, map_inv₀, Complex.conj_natCast]

/-- The entropy bound `log (2|B|/|X|) ≤ 3 + k (1 + q)`. -/
lemma log_ratio_bound {Bc Xc q : ℝ} {k : ℕ} (hBpos : 0 < Bc) (hXpos : 0 < Xc)
    (hXcard : (2 * Real.exp q) ^ (-(k : ℝ)) / 2 * Bc ≤ Xc) :
    Real.log (2 * Bc / Xc) ≤ 3 + k * (1 + q) := by
  have hexp0 : (0 : ℝ) < Real.exp q := Real.exp_pos q
  have hpow : (2 * Real.exp q) ^ (-(k : ℝ)) = ((2 * Real.exp q) ^ k)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hP : (0 : ℝ) < (2 * Real.exp q) ^ k := by positivity
  rw [hpow] at hXcard
  have h1 : Bc ≤ 2 * (2 * Real.exp q) ^ k * Xc := by
    calc Bc = 2 * (2 * Real.exp q) ^ k * (((2 * Real.exp q) ^ k)⁻¹ / 2 * Bc) := by
          field_simp
      _ ≤ 2 * (2 * Real.exp q) ^ k * Xc := by gcongr
  have h2 : 2 * Bc / Xc ≤ 4 * (2 * Real.exp q) ^ k := by
    rw [div_le_iff₀ hXpos]; linarith
  have h3 : Real.log (2 * Bc / Xc) ≤ Real.log (4 * (2 * Real.exp q) ^ k) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by norm_num) hP.ne', Real.log_pow, Real.log_mul (by norm_num)
    hexp0.ne', Real.log_exp] at h3
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have h5 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h6 : (k : ℝ) * (Real.log 2 + q) ≤ k * (1 + q) := by gcongr
  linarith

/-- The probability estimate, given the almost-invariance of the large spectrum of `m_X`. -/
lemma prob_final {N : ℕ} [NeZero N] (A₁ A₂ K X : Finset (ZMod N)) (hA₁ : A₁.Nonempty)
    (hA₂ : A₂.Nonempty) (hX : X.Nonempty) {p₀ l : ℕ} (hp₀ : 1 ≤ p₀) (hl1 : 1 ≤ l)
    {ε q α : ℝ} (hεpos : 0 < ε) (hlε : (l : ℝ) * ε = α / 100)
    (hl3 : 3 + q + Real.log α⁻¹ ≤ l) (hq0 : 0 ≤ q) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hpexp : 2 * Real.exp q ≤ 2 ^ p₀)
    (hKA : (K.card : ℝ) ≤ (2 * Real.exp q) * A₁.card)
    (htr : ∀ b ∈ X, ∀ b' ∈ X, ∑ x, |Fr A₂ K (x + (b' - b)) - Fr A₂ K x| ^ p₀ ≤
      (2 * ε) ^ p₀ * K.card) (t : ZMod N)
    (ht : ∀ kk, (1 : ℝ) / 2 ≤ ‖cfourier N (unifProb N X) kk‖ →
      ‖1 - zchar N kk t‖ ≤ α * Real.exp (-q) / 20) :
    |Pr A₁ A₂ K t - Pr A₁ A₂ K 0| ≤ α := by
  have hA₁pos : (0 : ℝ) < A₁.card := by exact_mod_cast hA₁.card_pos
  have hexp0 : (0 : ℝ) < Real.exp q := Real.exp_pos q
  have hexpn0 : 0 < Real.exp (-q) := Real.exp_pos _
  have hexpq : Real.exp q * Real.exp (-q) = 1 := by rw [← Real.exp_add]; simp
  have hδ0 : 0 < α * Real.exp (-q) / 20 := by positivity
  have hsm := smooth_stage A₁ A₂ K X hA₁ hA₂ hX hp₀ hεpos l htr hδ0.le t ht
  have hKnn : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  have hK2 : (K.card : ℝ) ≤ 2 ^ p₀ * A₁.card := by
    refine hKA.trans ?_
    gcongr
  have hη := eta_bound hp₀ hεpos hKnn hA₁pos hK2
  have hE1 : (1 : ℝ) ≤ 2 * Real.exp q := by
    have := Real.one_le_exp hq0
    linarith
  have hsq := sqrt_bound hA₁pos hE1 hKA
  have htail := tail_bound hα0 (by linarith) hl3
  have hfirst : 2 * (l * (2 * ε * (K.card : ℝ) ^ (1 / (p₀ : ℝ))) *
      (A₁.card : ℝ) ^ (-(1 : ℝ) / p₀)) ≤ 8 * (α / 100) := by
    rw [← hlε]
    calc 2 * (l * (2 * ε * (K.card : ℝ) ^ (1 / (p₀ : ℝ))) * (A₁.card : ℝ) ^ (-(1 : ℝ) / p₀))
        = 2 * (l * (2 * ε * (K.card : ℝ) ^ (1 / (p₀ : ℝ)) * (A₁.card : ℝ) ^ (-(1 : ℝ) / p₀))) := by
          ring
      _ ≤ 2 * (l * (4 * ε)) := by gcongr
      _ = 8 * (l * ε) := by ring
  have hsecond : (α * Real.exp (-q) / 20 + 2 * (4 : ℝ)⁻¹ ^ l) * Real.sqrt (K.card / A₁.card) ≤
      α / 10 + α / 2 := by
    calc (α * Real.exp (-q) / 20 + 2 * (4 : ℝ)⁻¹ ^ l) * Real.sqrt (K.card / A₁.card)
        ≤ (α * Real.exp (-q) / 20 + 2 * (4 : ℝ)⁻¹ ^ l) * (2 * Real.exp q) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = α * (Real.exp q * Real.exp (-q)) / 10 + 4 * Real.exp q * (4 : ℝ)⁻¹ ^ l := by ring
      _ ≤ α / 10 + α / 2 := by
          rw [hexpq]
          linarith
  have hfinal := hsm.trans (add_le_add hfirst hsecond)
  linarith

end LocalAlmostPeriodicity

/-- **Lemma `localap`** (local almost-periodicity, Appendix A). -/
theorem local_almost_periodicity (Creg : ℝ) (hCreg : 0 < Creg)
    (hdil : ∀ (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)), Ω.Nonempty →
      ∀ ω a : ℝ, 0 < ω → ω ≤ 1 → 0 < a → a ≤ 1 →
        ∃ s ∈ Set.Icc (a / 2) a, IsRegularBohr Creg N Ω (s * ω)) :
    ∃ c₀ : ℝ, ∀ (N : ℕ) [NeZero N] (Ω Ω' : Finset (ZMod N)) (ω ω' : ℝ) (D : ℕ)
      (A₁ A₂ K : Finset (ZMod N)) (s₀ : ZMod N) (q α : ℝ),
      Ω.card = D → Ω'.card = D → 1 ≤ D → 0 < ω → ω ≤ 1 → 0 < ω' → ω' ≤ 1 →
      IsRegularBohr Creg N Ω ω → IsRegularBohr Creg N Ω' ω' →
      A₁ ⊆ bohrSet N Ω ω → A₂ ⊆ (bohrSet N Ω' ω').image (s₀ + ·) →
      1 ≤ q → Real.exp (-q) * (bohrSet N Ω ω).card ≤ A₁.card →
      Real.exp (-q) * (bohrSet N Ω' ω').card ≤ A₂.card →
      (K.card : ℝ) ≤ 2 * (bohrSet N Ω ω).card → 0 < α → α < 1 / 2 →
      ∃ (ΩC : Finset (ZMod N)) (ωC : ℝ), Ω' ⊆ ΩC ∧ 0 < ωC ∧ ωC ≤ ω' ∧
        IsRegularBohr Creg N ΩC ωC ∧
        (ΩC.card : ℝ) ≤ D + (2 + q + α⁻¹) ^ c₀ ∧
        Real.log (ω' / ωC) ≤ (2 + D + q + α⁻¹) ^ c₀ ∧
        ∀ t ∈ bohrSet N ΩC ωC - bohrSet N ΩC ωC,
          |(((A₁ ×ˢ A₂).filter fun a ↦ a.1 - a.2 + t ∈ K).card : ℝ) / (A₁.card * A₂.card) -
            (((A₁ ×ˢ A₂).filter fun a ↦ a.1 - a.2 ∈ K).card : ℝ) / (A₁.card * A₂.card)| ≤ α := by
  obtain ⟨c₁, hc₁⟩ := exists_bohr_for_large_spectrum Creg hCreg hdil
  refine ⟨LocalAlmostPeriodicity.expo Creg c₁, ?_⟩
  intro N _ Ω Ω' ω ω' D A₁ A₂ K s₀ q α hΩD hΩ'D hD hω0 hω1 hω'0 hω'1 hreg hreg' hA₁sub hA₂sub
    hq hd₁ hd₂ hK hα0 hα1
  have _ := hΩD
  have _ := hω1
  have _ := hreg
  have _ := hA₁sub
  obtain ⟨p₀, l, k, ε, hp₀, hpe, hpexp, hl1, hl3, hεpos, hlε, hk, hk1, hkM⟩ :=
    LocalAlmostPeriodicity.param_facts hq hα0 hα1
  have hΩ'ne : Ω'.Nonempty := by rw [← Finset.card_pos]; omega
  have hSpos : (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω hω0.le
  have hS'pos : (0 : ℝ) < (bohrSet N Ω' ω').card := BohrRegular.cardR_pos Ω' hω'0.le
  have hA₁pos : (0 : ℝ) < A₁.card := lt_of_lt_of_le (by positivity) hd₁
  have hA₂pos : (0 : ℝ) < A₂.card := lt_of_lt_of_le (by positivity) hd₂
  have hA₁ne : A₁.Nonempty := by rw [← Finset.card_pos]; exact_mod_cast hA₁pos
  have hA₂ne : A₂.Nonempty := by rw [← Finset.card_pos]; exact_mod_cast hA₂pos
  obtain ⟨ωB, X, hωB0, hωBle, hωBlow, hregB, hXB, hXcard, htr⟩ :=
    LocalAlmostPeriodicity.translation_stage Creg hCreg hdil Ω' ω' D hΩ'D hD hω'0 hω'1 hreg' A₂ K
      s₀ hA₂sub q hd₂ hp₀ hpe hεpos hk
  have hBpos : (0 : ℝ) < (bohrSet N Ω' ωB).card := BohrRegular.cardR_pos Ω' hωB0.le
  have hexp0 : (0 : ℝ) < Real.exp q := Real.exp_pos q
  have hXpos : (0 : ℝ) < X.card := by
    refine lt_of_lt_of_le ?_ hXcard
    have : (0 : ℝ) < (2 * Real.exp q) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hXne : X.Nonempty := by rw [← Finset.card_pos]; exact_mod_cast hXpos
  have hXBle : (X.card : ℝ) ≤ (bohrSet N Ω' ωB).card := by
    exact_mod_cast Finset.card_le_card hXB
  set δ : ℝ := α * Real.exp (-q) / 20 with hδ
  have hexpq : Real.exp q * Real.exp (-q) = 1 := by rw [← Real.exp_add]; simp
  have hexpn : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexpn0 : 0 < Real.exp (-q) := Real.exp_pos _
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by norm_num)]
    nlinarith
  obtain ⟨ΩC, ωC, hsub, hωC0, hωCle, hregC, hcardC, hlogC, hchar⟩ :=
    hc₁ N Ω' X ωB δ hΩ'ne hωB0 (hωBle.trans hω'1) hregB hXne hXB hδ0 hδ1
  rw [hΩ'D] at hcardC hlogC
  set Λ : ℝ := Real.log (2 * ((bohrSet N Ω' ωB).card : ℝ) / X.card) with hΛdef
  have hratio1 : 1 ≤ 2 * ((bohrSet N Ω' ωB).card : ℝ) / X.card := by
    rw [le_div_iff₀ hXpos]; linarith
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg hratio1
  have hΛ : Λ ≤ 3 + k * (1 + q) :=
    LocalAlmostPeriodicity.log_ratio_bound hBpos hXpos hXcard
  have hfin := LocalAlmostPeriodicity.final_bounds Creg c₁ hCreg hD hq hα0 hα1 hk1 hkM hΛ0 hΛ
    hω'0 hωB0 hωC0 hωBlow hlogC hcardC
  refine ⟨ΩC, ωC, hsub, hωC0, hωCle.trans hωBle, hregC, hfin.1, hfin.2, ?_⟩
  intro t ht
  obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := Finset.mem_sub.1 ht
  have ht' : ∀ kk, (1 : ℝ) / 2 ≤ ‖cfourier N (unifProb N X) kk‖ →
      ‖1 - zchar N kk (t₁ - t₂)‖ ≤ δ := by
    intro kk hkk
    rw [LocalAlmostPeriodicity.cfourier_unifProb_eq] at hkk
    exact hchar kk hkk t₁ h₁ t₂ h₂
  have hSle : ((bohrSet N Ω ω).card : ℝ) ≤ Real.exp q * A₁.card := by
    calc ((bohrSet N Ω ω).card : ℝ) = Real.exp q * (Real.exp (-q) * (bohrSet N Ω ω).card) := by
          rw [← mul_assoc, hexpq, one_mul]
      _ ≤ Real.exp q * A₁.card := by gcongr
  have hKA : (K.card : ℝ) ≤ (2 * Real.exp q) * A₁.card := by linarith
  have hfinal := LocalAlmostPeriodicity.prob_final A₁ A₂ K X hA₁ne hA₂ne hXne (by omega) hl1
    hεpos hlε hl3 (by linarith) hα0 hα1 hpexp hKA htr (t₁ - t₂) ht'
  have e0 : LocalAlmostPeriodicity.Pr A₁ A₂ K 0 =
      (((A₁ ×ˢ A₂).filter fun a ↦ a.1 - a.2 ∈ K).card : ℝ) / (A₁.card * A₂.card) := by
    simp [LocalAlmostPeriodicity.Pr]
  rw [e0] at hfinal
  exact hfinal

end MultilinearJumps

end
