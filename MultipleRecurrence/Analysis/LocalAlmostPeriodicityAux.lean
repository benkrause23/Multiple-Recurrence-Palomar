module

public import MultipleRecurrence.Analysis.Sampling
public import MultipleRecurrence.Analysis.TranslationSet
public import MultipleRecurrence.Analysis.Smoothing
public import MultipleRecurrence.Analysis.SmoothingChange
public import MultipleRecurrence.Analysis.LargeSpectrumBohr
public import MultipleRecurrence.Analysis.BohrRegular
public import MultipleRecurrence.Analysis.Bohr

/-! # Local almost-periodicity: the probabilistic and translation stages
The probability `Pr` of `a₁ - a₂ + t ∈ K` as an average of `F = m_{A₂} * 1_K` over `t + A₁`,
the choice of the translation set `X` inside a regular dilate `B`, and the bound on the change of
`Pr` under translation by an element with all large characters of `m_X` almost invariant. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
open Pointwise

namespace MultilinearJumps
namespace LocalAlmostPeriodicity

variable {N : ℕ} [NeZero N]

/-- `F = m_{A₂} * 1_K` as a real function: `F x = |A₂|⁻¹ #{a ∈ A₂ : x - a ∈ K}`. -/
noncomputable def Fr (A₂ K : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  (A₂.card : ℝ)⁻¹ * ((A₂.filter fun y ↦ x - y ∈ K).card : ℝ)

/-- `F = m_{A₂} * 1_K` as a complex convolution. -/
noncomputable def Fc (A₂ K : Finset (ZMod N)) : ZMod N → ℂ :=
  cconv N (unifProb N A₂) (fun x ↦ if x ∈ K then 1 else 0)

/-- The complex and real versions of `F` agree. -/
lemma Fc_eq (A₂ K : Finset (ZMod N)) (x : ZMod N) : Fc A₂ K x = ((Fr A₂ K x : ℝ) : ℂ) := by
  unfold Fc cconv Fr unifProb
  have h : ∀ y : ZMod N, (if y ∈ A₂ then ((A₂.card : ℂ))⁻¹ else 0) *
      (if x - y ∈ K then (1 : ℂ) else 0) =
      if y ∈ A₂ then (if x - y ∈ K then ((A₂.card : ℂ))⁻¹ else 0) else 0 := by
    intro y; split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

omit [NeZero N] in
lemma prob_eq (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N) :
    (((A₁ ×ˢ A₂).filter fun a ↦ a.1 - a.2 + t ∈ K).card : ℝ) / (A₁.card * A₂.card) =
      (A₁.card : ℝ)⁻¹ * ∑ a ∈ A₁, Fr A₂ K (a + t) := by
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  rw [div_eq_inv_mul, mul_inv, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fr, Finset.card_filter]
  push_cast
  congr 3
  funext y
  rw [show a + t - y = a - y + t by ring]


lemma translation_stage (Creg : ℝ) (hCreg : 0 < Creg)
    (hdil : ∀ (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)), Ω.Nonempty →
      ∀ ω a : ℝ, 0 < ω → ω ≤ 1 → 0 < a → a ≤ 1 →
        ∃ s ∈ Set.Icc (a / 2) a, IsRegularBohr Creg N Ω (s * ω))
    (Ω' : Finset (ZMod N)) (ω' : ℝ) (D : ℕ) (hD : Ω'.card = D) (hD1 : 1 ≤ D)
    (hω'0 : 0 < ω') (hω'1 : ω' ≤ 1) (hreg' : IsRegularBohr Creg N Ω' ω')
    (A₂ K : Finset (ZMod N)) (s₀ : ZMod N)
    (hA₂ : A₂ ⊆ (bohrSet N Ω' ω').image (s₀ + ·)) (q : ℝ)
    (hd₂ : Real.exp (-q) * (bohrSet N Ω' ω').card ≤ A₂.card)
    {p₀ k : ℕ} (hp : 2 ≤ p₀) (hpe : Even p₀) {ε : ℝ} (hε : 0 < ε)
    (hk : samplingConst * p₀ ^ 2 / ε ^ 2 ≤ k) :
    ∃ (ωB : ℝ) (X : Finset (ZMod N)), 0 < ωB ∧ ωB ≤ ω' ∧
      ω' ≤ 2 * (1 + Creg * D) * ωB ∧ IsRegularBohr Creg N Ω' ωB ∧
      X ⊆ bohrSet N Ω' ωB ∧
      (2 * Real.exp q) ^ (-(k : ℝ)) / 2 * (bohrSet N Ω' ωB).card ≤ X.card ∧
      ∀ b ∈ X, ∀ b' ∈ X, ∑ x, |Fr A₂ K (x + (b' - b)) - Fr A₂ K x| ^ p₀ ≤
        (2 * ε) ^ p₀ * K.card := by
  have hΩ'ne : Ω'.Nonempty := by rw [← Finset.card_pos]; omega
  have hS'pos : (0 : ℝ) < (bohrSet N Ω' ω').card := BohrRegular.cardR_pos Ω' hω'0.le
  have hA₂pos : (0 : ℝ) < A₂.card := lt_of_lt_of_le (by positivity) hd₂
  have hA₂ne : A₂.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hA₂pos
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hcardR : (Ω'.card : ℝ) = D := by rw [hD]
  obtain ⟨hS2, -⟩ := regular_translation_bound Creg hCreg N Ω' hΩ'ne ω' hω'0 hω'1 hreg'
  set τ : ℝ := 1 / (Creg * Ω'.card) with hτ
  have hτpos : 0 < τ := by rw [hτ, hcardR]; positivity
  set ω₀ : ℝ := min τ 1 * ω' with hω₀
  have hmin0 : 0 < min τ 1 := lt_min hτpos one_pos
  have hω₀pos : 0 < ω₀ := mul_pos hmin0 hω'0
  have hω₀1 : ω₀ ≤ 1 := by
    have : min τ 1 ≤ 1 := min_le_right _ _
    nlinarith
  have hω₀τ : ω₀ ≤ τ * ω' := mul_le_mul_of_nonneg_right (min_le_left _ _) hω'0.le
  obtain ⟨s, hs, hregB⟩ := hdil N Ω' hΩ'ne ω₀ 1 hω₀pos hω₀1 one_pos le_rfl
  have hs1 : 1 / 2 ≤ s := by simpa using hs.1
  have hs2 : s ≤ 1 := hs.2
  set ωB : ℝ := s * ω₀ with hωB
  have hωBpos : 0 < ωB := by positivity
  have hωBle : ωB ≤ τ * ω' := by
    calc ωB ≤ 1 * ω₀ := by rw [hωB]; exact mul_le_mul_of_nonneg_right hs2 hω₀pos.le
      _ ≤ τ * ω' := by linarith
  have hωBle' : ωB ≤ ω' := by
    have : min τ 1 ≤ 1 := min_le_right _ _
    calc ωB ≤ ω₀ := by nlinarith
      _ ≤ 1 * ω' := mul_le_mul_of_nonneg_right this hω'0.le
      _ = ω' := one_mul _
  -- lower bound on ωB
  have hωBlow : ω' ≤ 2 * (1 + Creg * D) * ωB := by
    have h1 : 1 / (1 + Creg * D) ≤ min τ 1 := by
      refine le_min ?_ ?_
      · rw [hτ, hcardR]
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      · rw [div_le_one (by positivity)]
        nlinarith [mul_pos hCreg hDpos]
    have h2 : ω' ≤ (1 + Creg * D) * ω₀ := by
      have := mul_le_mul_of_nonneg_right h1 hω'0.le
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at this
      linarith
    have h3 : ω₀ ≤ 2 * ωB := by rw [hωB]; nlinarith
    have h4 : 0 < 1 + Creg * D := by positivity
    nlinarith
  set B := bohrSet N Ω' ωB with hB
  have hBne : B.Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet Ω' hωBpos.le⟩
  have hsum : ((A₂ + B).card : ℝ) ≤ 2 * ((bohrSet N Ω' ω').card : ℝ) := by
    refine le_trans ?_ hS2
    have hsub : A₂ + B ⊆ (bohrSet N Ω' ((1 + τ) * ω')).image (s₀ + ·) := by
      intro z hz
      rw [Finset.mem_add] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hA₂ ha)
      refine Finset.mem_image.2 ⟨u + b, ?_, by abel⟩
      have := bohrSet_add_subset N Ω' u hu b hb
      refine BohrRegular.bohrSet_mono Ω' ?_ this
      nlinarith
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsamp := sampling_approximation A₂ K hA₂ne hp hpe hε hk
  obtain ⟨c, X, hXB, hXcard, hXgood⟩ := exists_translation_set A₂ B hA₂ne hBne
    ((Fintype.piFinset fun _ : Fin k ↦ A₂).filter fun a ↦
        (∑ x, |(k : ℝ)⁻¹ * ∑ j, (if x - a j ∈ K then (1 : ℝ) else 0) -
            (A₂.card : ℝ)⁻¹ * ((A₂.filter fun y ↦ x - y ∈ K).card : ℝ)| ^ p₀) ≤
          ε ^ p₀ * K.card) (Finset.filter_subset _ _) hsamp hsum hd₂
  refine ⟨ωB, X, hωBpos, hωBle', hωBlow, hregB, hXB, hXcard, ?_⟩
  intro b hb b' hb'
  have h1 := (Finset.mem_filter.1 (hXgood b hb)).2
  have h2 := (Finset.mem_filter.1 (hXgood b' hb')).2
  exact translation_bound_of_good (by omega) K (Fr A₂ K) c hε.le b b' h1 h2


/-- The probability of `a₁ - a₂ + t ∈ K`. -/
noncomputable def Pr (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N) : ℝ :=
  (((A₁ ×ˢ A₂).filter fun a ↦ a.1 - a.2 + t ∈ K).card : ℝ) / (A₁.card * A₂.card)

lemma Pr_complex (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N) :
    ((Pr A₁ A₂ K t : ℝ) : ℂ) = (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, Fc A₂ K (t + a) := by
  rw [Pr, prob_eq]
  push_cast
  simp_rw [Fc_eq, add_comm t]

lemma smooth_stage (A₁ A₂ K X : Finset (ZMod N)) (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hX : X.Nonempty) {p₀ : ℕ} (hp : 1 ≤ p₀) {ε : ℝ} (hε : 0 < ε) (l : ℕ)
    (htr : ∀ b ∈ X, ∀ b' ∈ X, ∑ x, |Fr A₂ K (x + (b' - b)) - Fr A₂ K x| ^ p₀ ≤
      (2 * ε) ^ p₀ * K.card)
    {δ : ℝ} (hδ : 0 ≤ δ) (t : ZMod N)
    (ht : ∀ k, (1 : ℝ) / 2 ≤ ‖cfourier N (unifProb N X) k‖ → ‖1 - zchar N k t‖ ≤ δ) :
    |Pr A₁ A₂ K t - Pr A₁ A₂ K 0| ≤
      2 * (l * (2 * ε * (K.card : ℝ) ^ (1 / (p₀ : ℝ))) * (A₁.card : ℝ) ^ (-(1 : ℝ) / p₀)) +
        (δ + 2 * (4 : ℝ)⁻¹ ^ l) * Real.sqrt (K.card / A₁.card) := by
  set η : ℝ := 2 * ε * (K.card : ℝ) ^ (1 / (p₀ : ℝ)) with hη
  have hKnn : (0 : ℝ) ≤ K.card := by positivity
  have hη0 : 0 ≤ η := by positivity
  have htrans : ∀ b ∈ X, ∀ b' ∈ X, ∑ x, ‖Fc A₂ K (x + (b' - b)) - Fc A₂ K x‖ ^ p₀ ≤ η ^ p₀ := by
    intro b hb b' hb'
    have h := htr b hb b' hb'
    have e : η ^ p₀ = (2 * ε) ^ p₀ * K.card := by
      rw [hη, mul_pow, ← Real.rpow_natCast ((K.card : ℝ) ^ (1 / (p₀ : ℝ))) p₀,
        ← Real.rpow_mul hKnn, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
    rw [e]
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fc_eq, Fc_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsc := fun s => smoothing_change_le N X A₁ hX hA₁ (Fc A₂ K) hp hη0 htrans l s
  have hsm : ‖(A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, cconv N (Fc A₂ K) (smoothingKernel N X l) (t + a) -
      (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, cconv N (Fc A₂ K) (smoothingKernel N X l) (0 + a)‖ ≤
      (δ + 2 * (4 : ℝ)⁻¹ ^ l) * Real.sqrt (K.card / A₁.card) := by
    have h := smoothed_average_change N A₁ A₂ K X hA₁ hA₂ hX l hδ t ht 0
    have e : ∀ a : ZMod N, 0 + a + t = t + a := fun a => by ring
    simp only [e] at h
    exact h
  have h1 := hsc t
  have h2 := hsc 0
  have hP : ((Pr A₁ A₂ K t - Pr A₁ A₂ K 0 : ℝ) : ℂ) =
      (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, Fc A₂ K (t + a) -
        (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, Fc A₂ K (0 + a) := by
    rw [Complex.ofReal_sub, Pr_complex, Pr_complex]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hP]
  set St := (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, cconv N (Fc A₂ K) (smoothingKernel N X l) (t + a)
  set S0 := (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, cconv N (Fc A₂ K) (smoothingKernel N X l) (0 + a)
  set Rt := (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, Fc A₂ K (t + a)
  set R0 := (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, Fc A₂ K (0 + a)
  have e : Rt - R0 = -(St - Rt) + (St - S0) + (S0 - R0) := by ring
  rw [e]
  calc ‖-(St - Rt) + (St - S0) + (S0 - R0)‖ ≤ ‖-(St - Rt) + (St - S0)‖ + ‖S0 - R0‖ :=
        norm_add_le _ _
    _ ≤ ‖-(St - Rt)‖ + ‖St - S0‖ + ‖S0 - R0‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by
        rw [norm_neg]
        linarith

end LocalAlmostPeriodicity
end MultilinearJumps

end
