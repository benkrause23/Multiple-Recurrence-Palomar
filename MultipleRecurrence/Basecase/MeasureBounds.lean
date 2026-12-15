module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Basecase.Local
public import MultipleRecurrence.Analysis.BasecaseSetupFacts

/-! # Terminal and return measure bounds

`terminal_measure_bound` and `return_measure_bound`: the averaged stopping measures of terminal and
returning pairs are bounded by `4 Λ_B` and `16 Λ_B` (paper, "The pointwise measure bound").
The proof is one counting lemma (`W55B.Measure.K0`): for a regular Bohr set `B`, a probability
`μ` supported in `B_{τ_D ω}` satisfies `E_{b,b'∈B} μ(w - b - b') ≤ 4 (m_{B⁺} * m_{B⁺})(w)`,
which is used for the terminal measure, for the returned sample, and for the outer average. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]
namespace W55B
namespace Measure


lemma avg_cell (Ω : Finset (ZMod N)) (ω : ℝ) (x : ZMod N) (F : ZMod N → ℝ) :
    avg (cell Ω ω x) F = avg (bohrSet N Ω ω) (fun b => F (x + b)) := by
  unfold avg cell
  rw [Finset.card_image_of_injective _ (add_right_injective x),
    Finset.sum_image (fun a _ b _ h => add_left_cancel h)]

lemma conv_pointMass (c : ZMod N) (F : ZMod N → ℝ) :
    conv (pointMass c) F = fun x => F (x - c) := by
  funext x
  simp [conv, pointMass]

lemma conv_shift (F H : ZMod N → ℝ) (c z : ZMod N) :
    conv (fun x => F (x - c)) H z = conv F H (z - c) := by
  unfold conv
  refine Fintype.sum_equiv (Equiv.subRight c) _ _ (fun y => ?_)
  change F (y - c) * H (z - y) = F (y - c) * H (z - c - (y - c))
  rw [show z - c - (y - c) = z - y by ring]

lemma conv_avg_left (S : Finset (ZMod N)) (G : ZMod N → ZMod N → ℝ) (H : ZMod N → ℝ)
    (z : ZMod N) :
    conv (fun x => avg S fun s => G s x) H z = avg S fun s => conv (G s) H z := by
  unfold conv avg
  beta_reduce
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

lemma conv_unif_eq (A : Finset (ZMod N)) (w : ZMod N) :
    conv (unifMeas A) (unifMeas A) w =
      avg A fun e => avg A fun e' => pointMass (e + e') w := by
  unfold conv unifMeas avg pointMass
  beta_reduce
  set c : ℝ := (A.card : ℝ)⁻¹ with hc
  have h1 : ∀ x : ZMod N, (if x ∈ A then c else 0) * (if w - x ∈ A then c else 0) =
      if x ∈ A then (if w - x ∈ A then c * c else 0) else 0 := by
    intro x; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_filter]
  have h2 : Finset.univ.filter (fun x => x ∈ A) = A := by ext; simp
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h3 : ∀ i : ZMod N, (if w = x + i then (1 : ℝ) else 0) = if i = w - x then 1 else 0 := by
    intro i
    have : (w = x + i) ↔ (i = w - x) := by
      constructor <;> intro h <;> [rw [h]; rw [h]] <;> ring
    simp only [this]
  simp_rw [h3, Finset.sum_ite_eq']
  split_ifs <;> simp


lemma sum_le_indicator {Ω : Finset (ZMod N)} {ω : ℝ} (μ : ZMod N → ℝ) (hμ0 : ∀ w, 0 ≤ μ w)
    (hμ1 : ∑ w, μ w = 1)
    (hsupp : ∀ w, μ w ≠ 0 → w ∈ bohrSet N Ω (1 / (Creg * Ω.card) * ω))
    (c : ZMod N) :
    ∑ b' ∈ bohrSet N Ω ω, μ (c - b') ≤ if c ∈ bohrPlus Creg Ω ω then 1 else 0 := by
  classical
  have h1 : ∑ b' ∈ bohrSet N Ω ω, μ (c - b') =
      ∑ w', if c - w' ∈ bohrSet N Ω ω then μ w' else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun b' => c - b') (fun w' => c - w') ?_ ?_ ?_ ?_ ?_
    · intro b' hb'; simpa using hb'
    · intro w' hw'; simpa using hw'
    · intro b' _; simp
    · intro w' _; simp
    · intro b' _; rfl
  rw [h1]
  split_ifs with hc
  · rw [← hμ1]
    exact Finset.sum_le_sum fun w' _ => by split_ifs <;> simp [hμ0 w']
  · refine Finset.sum_nonpos fun w' _ => ?_
    split_ifs with h
    · by_contra hne
      push Not at hne
      have hμ : μ w' ≠ 0 := hne.ne'
      have := bohrSet_add_subset N Ω _ h _ (hsupp w' hμ)
      apply hc
      unfold bohrPlus
      have e : (1 + 1 / (Creg * (Ω.card : ℝ))) * ω = ω + 1 / (Creg * Ω.card) * ω := by ring
      rw [e]
      simpa using this
    · exact le_rfl


lemma conv_plus_eq {Ω : Finset (ZMod N)} {ω : ℝ} (z : ZMod N) :
    conv (unifMeas (bohrPlus Creg Ω ω)) (unifMeas (bohrPlus Creg Ω ω)) z =
      ((bohrPlus Creg Ω ω).card : ℝ)⁻¹ ^ 2 *
        ∑ y ∈ bohrPlus Creg Ω ω, if z - y ∈ bohrPlus Creg Ω ω then (1 : ℝ) else 0 := by
  generalize bohrPlus Creg Ω ω = A
  unfold conv unifMeas
  set c : ℝ := (A.card : ℝ)⁻¹
  have h1 : ∀ x : ZMod N, (if x ∈ A then c else 0) * (if z - x ∈ A then c else 0) =
      if x ∈ A then (if z - x ∈ A then c * c else 0) else 0 := by
    intro x; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_filter]
  have h2 : Finset.univ.filter (fun x => x ∈ A) = A := by ext; simp
  rw [h2, pow_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma K0 {Ω : Finset (ZMod N)} {ω : ℝ} (hΩ : Ω.Nonempty) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hreg : IsRegularBohr Creg N Ω ω) (μ : ZMod N → ℝ) (hμ0 : ∀ w, 0 ≤ μ w)
    (hμ1 : ∑ w, μ w = 1)
    (hsupp : ∀ w, μ w ≠ 0 → w ∈ bohrSet N Ω (1 / (Creg * Ω.card) * ω)) (w : ZMod N) :
    avg (bohrSet N Ω ω) (fun b => avg (bohrSet N Ω ω) fun b' => μ (w - (b + b'))) ≤
      4 * conv (unifMeas (bohrPlus Creg Ω ω)) (unifMeas (bohrPlus Creg Ω ω)) w := by
  classical
  have hC : (0 : ℝ) < Creg := by unfold Creg; norm_num
  have h2 := (regular_translation_bound Creg hC N Ω hΩ ω hω0 hω1 hreg).1
  have hBpos : (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω hω0.le
  have hBpl : bohrSet N Ω ω ⊆ bohrPlus Creg Ω ω := by
    refine BohrRegular.bohrSet_mono Ω ?_
    have : (0 : ℝ) ≤ 1 / (Creg * Ω.card) := by positivity
    nlinarith
  have hBp : (0 : ℝ) < (bohrPlus Creg Ω ω).card := by
    exact_mod_cast Finset.card_pos.2 ⟨0, hBpl (BohrRegular.zero_mem_bohrSet Ω hω0.le)⟩
  rw [conv_plus_eq]
  unfold avg
  set B := bohrSet N Ω ω
  set Bp := bohrPlus Creg Ω ω
  have h2' : (Bp.card : ℝ) ≤ 2 * B.card := h2
  have step : ∀ b ∈ B, (B.card : ℝ)⁻¹ * ∑ b' ∈ B, μ (w - (b + b')) ≤
      (B.card : ℝ)⁻¹ * (if w - b ∈ Bp then 1 else 0) := by
    intro b _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := sum_le_indicator (Ω := Ω) (ω := ω) μ hμ0 hμ1 hsupp (w - b)
    simpa [sub_add_eq_sub_sub, sub_right_comm] using this
  calc (B.card : ℝ)⁻¹ * ∑ b ∈ B, (B.card : ℝ)⁻¹ * ∑ b' ∈ B, μ (w - (b + b'))
      ≤ (B.card : ℝ)⁻¹ * ∑ b ∈ B, (B.card : ℝ)⁻¹ * (if w - b ∈ Bp then 1 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum step) (by positivity)
    _ = (B.card : ℝ)⁻¹ ^ 2 * ∑ b ∈ B, (if w - b ∈ Bp then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum, pow_two]; ring
    _ ≤ (B.card : ℝ)⁻¹ ^ 2 * ∑ b ∈ Bp, (if w - b ∈ Bp then (1 : ℝ) else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hBpl (fun _ _ _ => by positivity)
    _ ≤ 4 * ((Bp.card : ℝ)⁻¹ ^ 2 * ∑ b ∈ Bp, (if w - b ∈ Bp then (1 : ℝ) else 0)) := by
        have hs : 0 ≤ ∑ b ∈ Bp, (if w - b ∈ Bp then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by positivity
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hs
        have : ((B.card : ℝ))⁻¹ ^ 2 ≤ 4 * ((Bp.card : ℝ))⁻¹ ^ 2 := by
          have h3 : (B.card : ℝ)⁻¹ ≤ 2 * (Bp.card : ℝ)⁻¹ := by
            rw [show 2 * (Bp.card : ℝ)⁻¹ = ((Bp.card : ℝ) / 2)⁻¹ by field_simp]
            exact inv_anti₀ (by positivity) (by linarith)
          calc (B.card : ℝ)⁻¹ ^ 2 ≤ (2 * (Bp.card : ℝ)⁻¹) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h3 2
            _ = 4 * (Bp.card : ℝ)⁻¹ ^ 2 := by ring
        exact this


/-- The law of a sum of two independent uniform points of `A`. -/
noncomputable def muA (A : Finset (ZMod N)) (w : ZMod N) : ℝ :=
  avg A fun e => avg A fun e' => pointMass (e + e') w

lemma muA_nonneg (A : Finset (ZMod N)) (w : ZMod N) : 0 ≤ muA A w :=
  Facts.avg_nonneg _ fun _ => Facts.avg_nonneg _ fun _ => Facts.pointMass_nonneg _ _

lemma muA_sum {A : Finset (ZMod N)} (hA : A.Nonempty) : ∑ w, muA A w = 1 := by
  have : ∀ w, muA A w = conv (unifMeas A) (unifMeas A) w := fun w => (conv_unif_eq A w).symm
  simp_rw [this, Facts.sum_conv, Facts.sum_unifMeas hA, one_mul]

lemma muA_supp {A : Finset (ZMod N)} {Ω : Finset (ZMod N)} {t T : ℝ}
    (hA : ∀ e ∈ A, e ∈ bohrSet N Ω t) (hT : t + t ≤ T) (w : ZMod N) (hw : muA A w ≠ 0) :
    w ∈ bohrSet N Ω T := by
  by_contra hcon
  apply hw
  unfold muA avg
  have : ∀ e ∈ A, ∀ e' ∈ A, pointMass (e + e') w = 0 := by
    intro e he e' he'
    unfold pointMass
    rw [ite_eq_right_iff]
    rintro rfl
    exact (hcon (BohrRegular.bohrSet_mono Ω hT
      (bohrSet_add_subset N Ω _ (hA e he) _ (hA e' he')))).elim
  rw [Finset.sum_eq_zero (fun e he => by
    rw [Finset.sum_eq_zero (fun e' he' => this e he e' he'), mul_zero]), mul_zero]

omit [NeZero N] in
lemma centerNu_eq (S : Finset (ZMod N)) (x₀ y₀ z : ZMod N) :
    centerNu S x₀ y₀ z = muA S (z - (x₀ + y₀)) := by
  unfold centerNu muA
  congr 1; funext s; congr 1; funext s'
  unfold pointMass
  have : (z = x₀ + y₀ + (s + s')) ↔ (z - (x₀ + y₀) = s + s') := by
    constructor <;> intro h <;> [rw [h]; rw [← h]] <;> ring
  simp only [this]

lemma Lam_eq (P : CellPair Creg N) (z : ZMod N) :
    P.Lam z = conv (unifMeas (bohrPlus Creg P.Ω P.ω)) (unifMeas (bohrPlus Creg P.Ω P.ω))
      (z - (P.xB + P.yB)) := by
  unfold CellPair.Lam
  rw [conv_pointMass, conv_shift]
  rfl

lemma dilAt_bounds (par : Par) {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty) {ω₀ ω₁ : ℝ}
    (h : DilAt par Ω ω₀ ω₁) (hω0 : 0 < ω₀) :
    0 < ω₁ ∧ ω₁ ≤ 1 / (Creg * Ω.card) / 500 * ω₀ ∧ IsRegularBohr Creg N Ω ω₁ := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl, hreg⟩ := h
  have hτ : 0 < 1 / (Creg * (Ω.card : ℝ)) := by
    have : (0 : ℝ) < Creg := by unfold Creg; norm_num
    have := hΩ.card_pos
    positivity
  have hs0 : 0 < s := lt_of_lt_of_le (by have := par.hζ0; positivity) hs1
  refine ⟨mul_pos hs0 hω0, ?_, hreg⟩
  refine mul_le_mul_of_nonneg_right ?_ hω0.le
  calc s ≤ 1 / (Creg * Ω.card) * par.ζ / 500 := hs2
    _ ≤ 1 / (Creg * Ω.card) * 1 / 500 := by
      have := par.hζ1; gcongr
    _ = _ := by ring

omit [NeZero N] in
lemma tau_le {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty) :
    1 / (Creg * (Ω.card : ℝ)) ≤ 1 / 400 ∧ 0 < 1 / (Creg * (Ω.card : ℝ)) := by
  have hc : (Creg : ℝ) = 400 := rfl
  have h1 : (1 : ℝ) ≤ Ω.card := by exact_mod_cast hΩ.card_pos
  rw [hc]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · positivity


/-- Common facts on a pair `(Ω, ω)` and the two nested dilates. -/
lemma widths (par : Par) (P : CellPair Creg N) {ωL ωS : ℝ} (hL : DilAt par P.Ω P.ω ωL)
    (hS : DilAt par P.Ω ωL ωS) :
    0 < ωS ∧ IsRegularBohr Creg N P.Ω ωS ∧
      ωS ≤ 1 / (Creg * P.Ω.card) / 500 * P.ω ∧ ωS ≤ 1 := by
  obtain ⟨hL0, hL1, -⟩ := dilAt_bounds par P.nonempty hL P.ω_pos
  obtain ⟨hS0, hS1, hSreg⟩ := dilAt_bounds par P.nonempty hS hL0
  obtain ⟨ht1, ht0⟩ := tau_le P.nonempty
  have hω := P.ω_le
  have hωp := P.ω_pos
  have h500 : 1 / (Creg * (P.Ω.card : ℝ)) / 500 ≤ 1 := by linarith
  have hLω : ωL ≤ P.ω := hL1.trans (by nlinarith)
  have hSω : ωS ≤ 1 / (Creg * (P.Ω.card : ℝ)) / 500 * P.ω :=
    hS1.trans (mul_le_mul_of_nonneg_left hLω (by positivity))
  refine ⟨hS0, hSreg, hSω, hSω.trans ?_⟩
  nlinarith

lemma conv_conv_pointMass (c : ZMod N) (F : ZMod N → ℝ) (z : ZMod N) :
    conv (conv (pointMass c) F) F z = conv F F (z - c) := by
  rw [conv_pointMass, conv_shift]

lemma conv_conv_centerNu (S : Finset (ZMod N)) (x₀ y₀ : ZMod N) (H : ZMod N → ℝ) (z : ZMod N) :
    conv (conv (centerNu S x₀ y₀) H) H z =
      avg S fun s => avg S fun s' => conv H H (z - (x₀ + y₀ + (s + s'))) := by
  have h_a : conv (centerNu S x₀ y₀) H = fun y => avg S fun s => avg S fun s' =>
      conv (pointMass (x₀ + y₀ + (s + s'))) H y := by
    funext y
    unfold centerNu
    refine (conv_avg_left S
      (fun s x => avg S fun s' => pointMass (x₀ + y₀ + (s + s')) x) H y).trans ?_
    congr 1; funext s
    exact conv_avg_left S (fun s' x => pointMass (x₀ + y₀ + (s + s')) x) H y
  rw [h_a]
  refine (conv_avg_left S (fun s y => avg S fun s' => conv (pointMass (x₀ + y₀ + (s + s'))) H y)
    H z).trans ?_
  congr 1; funext s
  refine (conv_avg_left S (fun s' y => conv (pointMass (x₀ + y₀ + (s + s'))) H y) H z).trans ?_
  congr 1; funext s'
  exact conv_conv_pointMass _ _ _


end Measure
end W55B

open W55B.Measure in
theorem terminal_measure_bound (par : Par) (P : CellPair Creg N) {ωL ωS : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) (z : ZMod N) :
    avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ => centerNu (bohrSet N P.Ω ωS) x₀ y₀ z) ≤
      4 * P.Lam z := by
  obtain ⟨hS0, -, hSω, -⟩ := widths par P hL hS
  obtain ⟨ht1, ht0⟩ := tau_le P.nonempty
  have hωp := P.ω_pos
  have hS' : ∀ e ∈ bohrSet N P.Ω ωS, e ∈ bohrSet N P.Ω ωS := fun e he => he
  have hsupp : ∀ w, muA (bohrSet N P.Ω ωS) w ≠ 0 →
      w ∈ bohrSet N P.Ω (1 / (Creg * P.Ω.card) * P.ω) := fun w hw =>
    muA_supp hS' (T := 1 / (Creg * P.Ω.card) * P.ω) (by nlinarith) w hw
  have key := K0 P.nonempty P.ω_pos P.ω_le P.regular (muA (bohrSet N P.Ω ωS)) (muA_nonneg _)
    (muA_sum ⟨0, BohrRegular.zero_mem_bohrSet _ hS0.le⟩) hsupp (z - (P.xB + P.yB))
  rw [← Lam_eq] at key
  unfold CellPair.cell₁ CellPair.cell₂
  rw [avg_cell]
  simp_rw [avg_cell, centerNu_eq]
  refine le_trans (le_of_eq ?_) key
  congr 1; funext b; congr 1; funext b'
  congr 1; ring


open W55B.Measure in
theorem return_measure_bound (par : Par) (P : CellPair Creg N) {ωL ωS : ℝ} {A W : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS)
    (Ωc : ZMod N → ZMod N → Finset (ZMod N)) (ωc : ZMod N → ZMod N → ℝ)
    (hC : ∀ x₀ y₀, PermittedAt par A W P.Ω ωS (Ωc x₀ y₀) (ωc x₀ y₀)) (z : ZMod N) :
    avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ =>
      conv (conv (centerNu (bohrSet N P.Ω ωS) x₀ y₀)
        (unifMeas (bohrPlus Creg (Ωc x₀ y₀) (ωc x₀ y₀))))
        (unifMeas (bohrPlus Creg (Ωc x₀ y₀) (ωc x₀ y₀))) z) ≤ 16 * P.Lam z := by
  obtain ⟨hS0, hSreg, hSω, hS1⟩ := widths par P hL hS
  obtain ⟨ht1, ht0⟩ := tau_le P.nonempty
  have hωp := P.ω_pos
  have hSp : ∀ e ∈ bohrPlus Creg P.Ω ωS, e ∈ bohrSet N P.Ω ((1 + 1 / (Creg * P.Ω.card)) * ωS) :=
    fun e he => he
  have hSne : (bohrPlus Creg P.Ω ωS).Nonempty := by
    refine ⟨0, BohrRegular.zero_mem_bohrSet _ ?_⟩
    have : (0 : ℝ) ≤ 1 / (Creg * P.Ω.card) := ht0.le
    positivity
  -- outer measure
  have hsupp : ∀ w, muA (bohrPlus Creg P.Ω ωS) w ≠ 0 →
      w ∈ bohrSet N P.Ω (1 / (Creg * P.Ω.card) * P.ω) := fun w hw =>
    muA_supp hSp (T := 1 / (Creg * P.Ω.card) * P.ω) (by nlinarith) w hw
  have key := fun w => K0 P.nonempty P.ω_pos P.ω_le P.regular (muA (bohrPlus Creg P.Ω ωS))
    (muA_nonneg _) (muA_sum hSne) hsupp w
  -- pointwise bound
  have pt : ∀ x₀ y₀, conv (conv (centerNu (bohrSet N P.Ω ωS) x₀ y₀)
        (unifMeas (bohrPlus Creg (Ωc x₀ y₀) (ωc x₀ y₀))))
        (unifMeas (bohrPlus Creg (Ωc x₀ y₀) (ωc x₀ y₀))) z ≤
      4 * muA (bohrPlus Creg P.Ω ωS) (z - (x₀ + y₀)) := by
    intro x₀ y₀
    obtain ⟨hne, hω'0, -, -, -, hplus, -, -⟩ := hC x₀ y₀
    have hCne : (bohrPlus Creg (Ωc x₀ y₀) (ωc x₀ y₀)).Nonempty := by
      refine ⟨0, BohrRegular.zero_mem_bohrSet _ ?_⟩
      have : (0 : ℝ) ≤ 1 / (Creg * (Ωc x₀ y₀).card) := by unfold Creg; positivity
      positivity
    have hsuppC : ∀ w, muA (bohrPlus Creg (Ωc x₀ y₀) (ωc x₀ y₀)) w ≠ 0 →
        w ∈ bohrSet N P.Ω (1 / (Creg * P.Ω.card) * ωS) := fun w hw =>
      muA_supp (fun e he => hplus he) (T := 1 / (Creg * P.Ω.card) * ωS)
        (by
          have := mul_nonneg (mul_nonneg ht0.le hS0.le) (sub_nonneg.2 par.hζ1)
          nlinarith) w hw
    have k2 := K0 P.nonempty hS0 hS1 hSreg
      (muA (bohrPlus Creg (Ωc x₀ y₀) (ωc x₀ y₀))) (muA_nonneg _) (muA_sum hCne) hsuppC
      (z - (x₀ + y₀))
    rw [conv_conv_centerNu]
    refine le_trans (le_of_eq ?_) (k2.trans (le_of_eq ?_))
    · congr 1; funext s; congr 1; funext s'
      rw [conv_unif_eq]
      change muA _ _ = muA _ _
      congr 1; ring
    · rw [conv_unif_eq]; rfl
  have fin : avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ =>
      4 * muA (bohrPlus Creg P.Ω ωS) (z - (x₀ + y₀))) =
      4 * avg (bohrSet N P.Ω P.ω) (fun b => avg (bohrSet N P.Ω P.ω) fun b' =>
        muA (bohrPlus Creg P.Ω ωS) (z - (P.xB + P.yB) - (b + b'))) := by
    unfold CellPair.cell₁ CellPair.cell₂
    rw [avg_cell]
    simp_rw [avg_cell, Facts.avg_const_mul]
    congr 2; funext b; congr 1; funext b'; congr 1; ring
  calc _ ≤ avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ =>
      4 * muA (bohrPlus Creg P.Ω ωS) (z - (x₀ + y₀))) :=
        Facts.avg_mono _ fun x₀ => Facts.avg_mono _ fun y₀ => pt x₀ y₀
    _ = _ := fin
    _ ≤ 4 * (4 * conv (unifMeas (bohrPlus Creg P.Ω P.ω)) (unifMeas (bohrPlus Creg P.Ω P.ω))
        (z - (P.xB + P.yB))) := by
        have := key (z - (P.xB + P.yB))
        linarith
    _ = 16 * P.Lam z := by rw [Lam_eq]; ring


end BasecaseSetup
end MultilinearJumps

end
