module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Basecase.Local
public import MultipleRecurrence.Basecase.Shape
public import MultipleRecurrence.Analysis.SecondAlternativeDrop
public import MultipleRecurrence.Analysis.BohrRegular

/-! # Second alternative: potential drop

`second_alternative_drop`: for each `z = s + s'` the potential drop of
`potential_drop_of_second_moment` on the index set `L`, with the second moment of the smoothed
weight restricted from `ZMod N` to a translate of `L` (the `O(M²ζ)` boundary step, via
`regular_translation_bound`), then averaged over `(s, s')`. -/

@[expose] public section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]

namespace W58B

lemma avg_comm (A B : Finset (ZMod N)) (g : ZMod N → ZMod N → ℝ) :
    avg A (fun a => avg B (fun b => g a b)) = avg B (fun b => avg A (fun a => g a b)) := by
  simp only [avg, ← Finset.mul_sum]
  rw [Finset.sum_comm]; ring

lemma avg_le_const {S : Finset (ZMod N)} (hS : S.Nonempty) {f : ZMod N → ℝ} {c : ℝ}
    (h : ∀ s ∈ S, f s ≤ c) : avg S f ≤ c := by
  unfold avg
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 : ∑ s ∈ S, f s ≤ S.card * c := by
    calc ∑ s ∈ S, f s ≤ ∑ _s ∈ S, c := Finset.sum_le_sum h
      _ = S.card * c := by simp
  calc (S.card : ℝ)⁻¹ * ∑ s ∈ S, f s ≤ (S.card : ℝ)⁻¹ * (S.card * c) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    _ = c := by field_simp

lemma avg_cell (Ω : Finset (ZMod N)) (ω : ℝ) (x : ZMod N) (H : ZMod N → ℝ) :
    avg (cell Ω ω x) H = avg (bohrSet N Ω ω) (fun t => H (x + t)) := by
  unfold avg cell
  rw [Finset.card_image_of_injective _ (add_right_injective x),
    Finset.sum_image (fun a _ b _ h => add_left_cancel h)]

lemma locW_nonneg {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x) (x₀ : ZMod N) (L : Finset (ZMod N))
    (t : ZMod N) : 0 ≤ locW H x₀ L t := by
  unfold locW; split_ifs
  exacts [hH _, le_refl _]

lemma locW_le {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x) (x₀ : ZMod N) (L : Finset (ZMod N))
    (t : ZMod N) : locW H x₀ L t ≤ H (x₀ + t) := by
  unfold locW; split_ifs
  exacts [le_refl _, hH _]

lemma locW_le_one {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (x₀ : ZMod N)
    (L : Finset (ZMod N)) (t : ZMod N) : locW H x₀ L t ≤ 1 := by
  unfold locW; split_ifs
  exacts [(hH _).2, zero_le_one]

lemma locW_eq_zero {H : ZMod N → ℝ} {x₀ : ZMod N} {L : Finset (ZMod N)} {t : ZMod N}
    (ht : t ∉ L) : locW H x₀ L t = 0 := by
  unfold locW; simp [ht]

lemma sum_locW (H : ZMod N → ℝ) (x₀ : ZMod N) {L : Finset (ZMod N)} (hL : L.Nonempty) :
    ∑ y, locW H x₀ L y = L.card * locMean H x₀ L := by
  have hpos : (L.card : ℝ) ≠ 0 := by exact_mod_cast hL.card_pos.ne'
  unfold locMean avg
  rw [← Finset.sum_subset (Finset.subset_univ L) (fun y _ hy => locW_eq_zero hy)]
  field_simp

lemma sum_smoothW (H : ZMod N → ℝ) (x₀ : ZMod N) {L C : Finset (ZMod N)} (hC : C.Nonempty)
    (hL : L.Nonempty) : ∑ r, smoothW H x₀ L C r = L.card * locMean H x₀ L := by
  have hCpos : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  unfold smoothW avg
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h : ∀ t ∈ C, ∑ r, locW H x₀ L (r + t) = ∑ y, locW H x₀ L y := fun t _ =>
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun r => rfl)
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hCpos, one_mul, sum_locW H x₀ hL]

lemma smoothW_nonneg {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x) (x₀ : ZMod N) (L C : Finset (ZMod N))
    (r : ZMod N) : 0 ≤ smoothW H x₀ L C r := by
  unfold smoothW avg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun t _ => locW_nonneg hH x₀ L _)

lemma smoothW_le_avg_cell {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x) (x₀ : ZMod N)
    (L : Finset (ZMod N)) (Ω' : Finset (ZMod N)) (ω' : ℝ) (r : ZMod N) :
    smoothW H x₀ L (bohrSet N Ω' ω') r ≤ avg (cell Ω' ω' (x₀ + r)) H := by
  rw [avg_cell]
  unfold smoothW avg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc locW H x₀ L (r + t) ≤ H (x₀ + (r + t)) := locW_le hH x₀ L _
    _ = H (x₀ + r + t) := by rw [add_assoc]

lemma avg_locF (H : ZMod N → ℝ) (x₀ : ZMod N) (L C : Finset (ZMod N)) (x : ZMod N) :
    avg C (fun t => locF H x₀ L (x + t)) = smoothW H x₀ L C x / locMean H x₀ L := by
  unfold smoothW locF
  unfold avg
  rw [← Finset.sum_div]; ring

/-- The mass of a bounded smoothed function outside the window `E`. -/
lemma tail_bound {L C E : Finset (ZMod N)} (hL : L.Nonempty) (hC : C.Nonempty)
    {f X : ZMod N → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfL : ∀ x, x ∉ L → f x = 0)
    {u₀ K' β : ℝ} (hu₀ : 0 < u₀) (hK : 0 ≤ K')
    (hX : ∀ x, X x = (avg C fun t => f (x + t)) / u₀) (hXK : ∀ x, X x ≤ K')
    (hβ : ∀ t ∈ C, ((L \ E.image (· + t)).card : ℝ) ≤ β * L.card) :
    (L.card : ℝ)⁻¹ * ∑ x, X x ^ 2 ≤
      (L.card : ℝ)⁻¹ * ∑ x ∈ E, X x ^ 2 + K' * β / u₀ := by
  have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hX0 : ∀ x, 0 ≤ X x := fun x => by
    rw [hX]
    exact div_nonneg (mul_nonneg (inv_nonneg.mpr hCpos.le)
      (Finset.sum_nonneg fun t _ => hf0 _)) hu₀.le
  have h1 : ∑ x, X x ^ 2 = ∑ x ∈ E, X x ^ 2 + ∑ x ∈ Eᶜ, X x ^ 2 :=
    (Finset.sum_add_sum_compl E _).symm
  have h2 : ∑ x ∈ Eᶜ, X x ^ 2 ≤ K' * ∑ x ∈ Eᶜ, X x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := hXK x; have := hX0 x
    nlinarith
  have h3 : ∑ x ∈ Eᶜ, X x = (u₀⁻¹ * (C.card : ℝ)⁻¹) * ∑ t ∈ C, ∑ x ∈ Eᶜ, f (x + t) := by
    calc ∑ x ∈ Eᶜ, X x = ∑ x ∈ Eᶜ, (u₀⁻¹ * (C.card : ℝ)⁻¹) * ∑ t ∈ C, f (x + t) :=
          Finset.sum_congr rfl fun x _ => by rw [hX]; unfold avg; ring
      _ = (u₀⁻¹ * (C.card : ℝ)⁻¹) * ∑ x ∈ Eᶜ, ∑ t ∈ C, f (x + t) := by rw [← Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  have h4 : ∀ t ∈ C, ∑ x ∈ Eᶜ, f (x + t) ≤ β * L.card := by
    intro t ht
    have e1 : ∑ x ∈ Eᶜ.filter (fun x => x + t ∈ L), f (x + t) = ∑ x ∈ Eᶜ, f (x + t) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => by
        apply hfL
        intro hxL
        exact hn (Finset.mem_filter.mpr ⟨hx, hxL⟩)
    have e2 : ∑ x ∈ Eᶜ.filter (fun x => x + t ∈ L), f (x + t) ≤
        ((Eᶜ.filter (fun x => x + t ∈ L)).card : ℝ) := by
      calc _ ≤ ∑ _x ∈ Eᶜ.filter (fun x => x + t ∈ L), (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => hf1 _
        _ = _ := by simp
    have e3 : (Eᶜ.filter (fun x => x + t ∈ L)).card = (L \ E.image (· + t)).card := by
      refine Finset.card_nbij' (· + t) (· - t) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_compl] at ha
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_image, not_exists,
          not_and]
        exact ⟨ha.2, fun b hb hba => ha.1 (by rwa [← add_right_cancel hba])⟩
      · intro y hy
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_image, not_exists,
          not_and] at hy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_compl, sub_add_cancel]
        exact ⟨fun hE => hy.2 _ hE (sub_add_cancel y t), hy.1⟩
      · intro a _; simp
      · intro y _; simp
    calc ∑ x ∈ Eᶜ, f (x + t) ≤ _ := e1.symm.le.trans e2
      _ = _ := by rw [e3]
      _ ≤ _ := hβ t ht
  have h5 : ∑ t ∈ C, ∑ x ∈ Eᶜ, f (x + t) ≤ C.card * (β * L.card) := by
    calc _ ≤ ∑ _t ∈ C, β * (L.card : ℝ) := Finset.sum_le_sum h4
      _ = _ := by simp
  have h6 : ∑ x ∈ Eᶜ, X x ^ 2 ≤ K' * β * L.card / u₀ := by
    calc ∑ x ∈ Eᶜ, X x ^ 2 ≤ K' * ∑ x ∈ Eᶜ, X x := h2
      _ ≤ K' * ((u₀⁻¹ * (C.card : ℝ)⁻¹) * (C.card * (β * L.card))) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
            (mul_nonneg (inv_nonneg.mpr hu₀.le) (inv_nonneg.mpr hCpos.le))) hK
      _ = K' * β * L.card / u₀ := by field_simp
  rw [h1, mul_add]
  have : (L.card : ℝ)⁻¹ * ∑ x ∈ Eᶜ, X x ^ 2 ≤ K' * β / u₀ := by
    calc _ ≤ (L.card : ℝ)⁻¹ * (K' * β * L.card / u₀) :=
          mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr hLpos.le)
      _ = _ := by field_simp
  linarith

/-- Boundary count for a translate of `L` shifted by `e + t`. -/
lemma boundary_count (par : Par) {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty) {ωL : ℝ}
    (hωL0 : 0 < ωL) (hωL1 : ωL ≤ 1) (hreg : IsRegularBohr Creg N Ω ωL) {e t : ZMod N}
    (he : e ∈ bohrSet N Ω (1 / (Creg * Ω.card) * (par.ζ / 250) * ωL))
    (ht : t ∈ bohrSet N Ω (1 / (Creg * Ω.card) * (par.ζ / 100) * ωL)) :
    (((bohrSet N Ω ωL) \ (((bohrSet N Ω ωL).image (· + e)).image (· + t))).card : ℝ) ≤
      4 * (par.ζ / 50) * (bohrSet N Ω ωL).card := by
  have hDpos : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hCD : 0 < Creg * (Ω.card : ℝ) := mul_pos creg_pos hDpos
  have hζ0 := par.hζ0
  have hx : e + t ∈ bohrSet N Ω (1 / (Creg * Ω.card) * (par.ζ / 50) * ωL) := by
    refine BohrRegular.bohrSet_mono Ω ?_ (bohrSet_add_subset N Ω e he t ht)
    have : 0 ≤ 1 / (Creg * (Ω.card : ℝ)) * par.ζ * ωL := by positivity
    linarith
  have h := (regular_translation_bound Creg creg_pos N Ω hΩ ωL hωL0 hωL1 hreg).2 (par.ζ / 50)
    (by positivity) (by linarith [par.hζ1]) (e + t) hx
  have e1 : ((bohrSet N Ω ωL).image (· + e)).image (· + t) =
      (bohrSet N Ω ωL).image (· + (e + t)) := by
    rw [Finset.image_image]
    congr 1
    funext x
    simp [add_assoc]
  rw [e1]
  exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) h

lemma eps_bound (par : Par) {u₀ : ℝ} (hu₀ : c0 * par.κ ≤ u₀) :
    Kc / c0 * (4 * (par.ζ / 50)) / u₀ ≤ par.c₂ / 3 - par.c₂ / 5 := by
  obtain ⟨hM1, hc₂0, -⟩ := par_facts par
  have hκ0 := par.hκ0
  have hc00 : 0 < c0 := by unfold c0; norm_num
  have hu₀0 : 0 < u₀ := lt_of_lt_of_le (mul_pos hc00 hκ0) hu₀
  have hinv : u₀⁻¹ ≤ par.M := by
    rw [par.hM]; exact inv_anti₀ (mul_pos hc00 hκ0) hu₀
  have hδ0 : 0 < par.δ := by rw [par.hδ]; have := par.hε0; positivity
  have hR : 1 ≤ par.R₀ := by
    rw [par.hR₀]; exact Nat.ceil_pos.mpr (by positivity)
  have hj := par.hj
  have hexpo : 2 ≤ 2 * (2 * par.R₀ * par.j) := by nlinarith
  have hMpow : par.M ^ 2 ≤ par.M ^ (2 * (2 * par.R₀ * par.j)) :=
    pow_le_pow_right₀ hM1 hexpo
  have hζ0 := par.hζ0
  have h1 : par.M ^ 2 * par.ζ ≤ c3 * par.c₂ :=
    le_trans (mul_le_mul_of_nonneg_right hMpow hζ0.le) par.hζc
  have hKc : Kc / c0 = 8000 := by unfold Kc c0; norm_num
  have hc3 : c3 = 1 / 10000 := rfl
  rw [hKc, div_eq_mul_inv]
  have h2 : par.M ≤ par.M ^ 2 := by nlinarith
  have h3 : par.M * par.ζ ≤ par.M ^ 2 * par.ζ := mul_le_mul_of_nonneg_right h2 hζ0.le
  have h4 : 8000 * (4 * (par.ζ / 50)) * u₀⁻¹ ≤ 8000 * (4 * (par.ζ / 50)) * par.M :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  rw [hc3] at h1
  nlinarith

/-- The second moment of the smoothed weight on a translate `L + e` of the window. -/
lemma moment_lower (par : Par) {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty) {ωL : ℝ}
    (hωL0 : 0 < ωL) (hωL1 : ωL ≤ 1) (hreg : IsRegularBohr Creg N Ω ωL)
    {Ωc : Finset (ZMod N)} {ωc : ℝ} (hcpos : 0 < ωc)
    (hCsub : bohrSet N Ωc ωc ⊆ bohrSet N Ω (1 / (Creg * Ω.card) * (par.ζ / 100) * ωL))
    {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (x₀ : ZMod N)
    (hu₀ : c0 * par.κ ≤ locMean H x₀ (bohrSet N Ω ωL))
    (hXK : ∀ x, smoothW H x₀ (bohrSet N Ω ωL) (bohrSet N Ωc ωc) x ≤
      Kc / c0 * locMean H x₀ (bohrSet N Ω ωL))
    {e : ZMod N} (he : e ∈ bohrSet N Ω (1 / (Creg * Ω.card) * (par.ζ / 250) * ωL))
    (hsq : 1 + par.c₂ / 3 ≤ ((bohrSet N Ω ωL).card : ℝ)⁻¹ * ∑ x,
        (avg (bohrSet N Ωc ωc) fun t => locF H x₀ (bohrSet N Ω ωL) (x + t)) ^ 2) :
    1 + par.c₂ / 5 ≤ ((bohrSet N Ω ωL).card : ℝ)⁻¹ *
      ∑ x ∈ (bohrSet N Ω ωL).image (· + e),
        (smoothW H x₀ (bohrSet N Ω ωL) (bohrSet N Ωc ωc) x /
          locMean H x₀ (bohrSet N Ω ωL)) ^ 2 := by
  have hc00 : 0 < c0 := by unfold c0; norm_num
  have hL : (bohrSet N Ω ωL).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (BohrRegular.cardR_pos Ω hωL0.le))
  have hC : (bohrSet N Ωc ωc).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (BohrRegular.cardR_pos Ωc hcpos.le))
  have hu₀pos : 0 < locMean H x₀ (bohrSet N Ω ωL) :=
    lt_of_lt_of_le (mul_pos hc00 par.hκ0) hu₀
  have hK0 : 0 ≤ Kc / c0 := by unfold Kc c0; norm_num
  have tail : ((bohrSet N Ω ωL).card : ℝ)⁻¹ * ∑ x,
        (smoothW H x₀ (bohrSet N Ω ωL) (bohrSet N Ωc ωc) x /
          locMean H x₀ (bohrSet N Ω ωL)) ^ 2 ≤
      ((bohrSet N Ω ωL).card : ℝ)⁻¹ * ∑ x ∈ (bohrSet N Ω ωL).image (· + e),
        (smoothW H x₀ (bohrSet N Ω ωL) (bohrSet N Ωc ωc) x /
          locMean H x₀ (bohrSet N Ω ωL)) ^ 2 +
        Kc / c0 * (4 * (par.ζ / 50)) / locMean H x₀ (bohrSet N Ω ωL) :=
    tail_bound (L := bohrSet N Ω ωL) (C := bohrSet N Ωc ωc)
      (E := (bohrSet N Ω ωL).image (· + e)) hL hC (f := locW H x₀ (bohrSet N Ω ωL))
      (X := fun x => smoothW H x₀ (bohrSet N Ω ωL) (bohrSet N Ωc ωc) x /
        locMean H x₀ (bohrSet N Ω ωL))
      (fun x => locW_nonneg (fun y => (hH y).1) _ _ _)
      (fun x => locW_le_one hH _ _ _) (fun x hx => locW_eq_zero hx) hu₀pos hK0 (fun x => rfl)
      (fun x => (div_le_iff₀ hu₀pos).mpr (hXK x))
      (fun t ht => boundary_count par hΩ hωL0 hωL1 hreg he (hCsub ht))
  have hsq' : 1 + par.c₂ / 3 ≤ ((bohrSet N Ω ωL).card : ℝ)⁻¹ * ∑ x,
      (smoothW H x₀ (bohrSet N Ω ωL) (bohrSet N Ωc ωc) x /
        locMean H x₀ (bohrSet N Ω ωL)) ^ 2 := by
    simpa only [avg_locF] using hsq
  have := eps_bound par hu₀
  linarith

/-- Reflection `r ↦ z - r` of the (symmetric) window. -/
lemma sum_reflect (Ω : Finset (ZMod N)) (ω : ℝ) (z : ZMod N) (g : ZMod N → ℝ) :
    ∑ r ∈ bohrSet N Ω ω, g (z - r) = ∑ x ∈ (bohrSet N Ω ω).image (· + z), g x := by
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_equiv (Equiv.neg (ZMod N)) (fun r => ?_) (fun r _ => ?_)
  · exact ⟨fun h => BohrRegular.neg_mem_bohrSet Ω h, fun h => by
      simpa using BohrRegular.neg_mem_bohrSet Ω h⟩
  · simp [sub_eq_neg_add]

/-- The potential drop at a fixed `z = s + s'` (index set `L`). -/
lemma drop_at (L : Finset (ZMod N)) (hL : L.Nonempty) (U W : ZMod N → ℝ) (u₀ v₀ K' c : ℝ)
    (z : ZMod N) (hU0 : ∀ x, 0 ≤ U x) (hW0 : ∀ x, 0 ≤ W x) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hUK : ∀ r ∈ L, U r ≤ K' * u₀) (hWK : ∀ r ∈ L, W (z - r) ≤ K' * v₀) (hK : 1 ≤ K')
    (hc : 0 < c) (hm₁ : ∑ r ∈ L, U r ≤ L.card * u₀)
    (hm₂ : ∑ r ∈ L, W (z - r) ≤ L.card * v₀)
    (hsq : 1 + c ≤ (L.card : ℝ)⁻¹ * ∑ r ∈ L, (U r / u₀) ^ 2 ∨
      1 + c ≤ (L.card : ℝ)⁻¹ * ∑ r ∈ L, (W (z - r) / v₀) ^ 2) :
    avg L (fun r => (U r * W (z - r)) ^ CellPair.theta) ≤
      (1 - c / (4 * (1 + Real.sqrt K') ^ 2)) * (u₀ * v₀) ^ CellPair.theta := by
  have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hw1 : ∑ _i ∈ L, (L.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hLpos.ne']
  have hm₁' : ∑ r ∈ L, (L.card : ℝ)⁻¹ * (U r / u₀) ≤ 1 := by
    calc ∑ r ∈ L, (L.card : ℝ)⁻¹ * (U r / u₀)
        = ((L.card : ℝ)⁻¹ * u₀⁻¹) * ∑ r ∈ L, U r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ((L.card : ℝ)⁻¹ * u₀⁻¹) * (L.card * u₀) :=
          mul_le_mul_of_nonneg_left hm₁ (by positivity)
      _ = 1 := by field_simp
  have hm₂' : ∑ r ∈ L, (L.card : ℝ)⁻¹ * (W (z - r) / v₀) ≤ 1 := by
    calc ∑ r ∈ L, (L.card : ℝ)⁻¹ * (W (z - r) / v₀)
        = ((L.card : ℝ)⁻¹ * v₀⁻¹) * ∑ r ∈ L, W (z - r) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ((L.card : ℝ)⁻¹ * v₀⁻¹) * (L.card * v₀) :=
          mul_le_mul_of_nonneg_left hm₂ (by positivity)
      _ = 1 := by field_simp
  have key := potential_drop_of_second_moment L (fun _ => (L.card : ℝ)⁻¹)
    (fun r => U r / u₀) (fun r => W (z - r) / v₀)
    (fun _ _ => inv_nonneg.mpr hLpos.le) hw1
    (fun r _ => div_nonneg (hU0 r) hu₀.le) (fun r _ => div_nonneg (hW0 _) hv₀.le)
    (fun r hr => (div_le_iff₀ hu₀).mpr (hUK r hr))
    (fun r hr => (div_le_iff₀ hv₀).mpr (hWK r hr)) hK hc hm₁' hm₂'
    (by
      rcases hsq with h | h
      · left; simpa only [← Finset.mul_sum] using h
      · right; simpa only [← Finset.mul_sum] using h) hu₀ hv₀
  have ht : CellPair.theta = (1 : ℝ) / 4 := rfl
  rw [ht]
  have e : avg L (fun r => (U r * W (z - r)) ^ ((1 : ℝ) / 4)) =
      ∑ r ∈ L, (L.card : ℝ)⁻¹ *
        ((u₀ * (U r / u₀)) * (v₀ * (W (z - r) / v₀))) ^ ((1 : ℝ) / 4) := by
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : u₀ * (U r / u₀) = U r := mul_div_cancel₀ _ hu₀.ne'
    have h2 : v₀ * (W (z - r) / v₀) = W (z - r) := mul_div_cancel₀ _ hv₀.ne'
    rw [h1, h2]
  rw [e]
  exact key

/-- `dropFactor` is the constant of `potential_drop_of_second_moment` with `c = c₂/5`,
`K = Kc/c0`. -/
lemma dropFactor_eq (par : Par) :
    par.c₂ / 5 / (4 * (1 + Real.sqrt (Kc / c0)) ^ 2) = dropFactor par := by
  unfold dropFactor
  have : (0 : ℝ) < (1 + Real.sqrt (Kc / c0)) ^ 2 := by positivity
  field_simp
  ring

/-- The smoothed weight is bounded by `K' u₀` (no concentration on the permitted shape). -/
lemma smooth_le {Ωc : Finset (ZMod N)} {ωc : ℝ}
    {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x) (x₀ : ZMod N) (L : Finset (ZMod N)) {u : ℝ}
    (hcell : ∀ x, avg (cell Ωc ωc x) H ≤ Kc * u) {u₀ : ℝ} (hu₀ : c0 * u ≤ u₀) (x : ZMod N) :
    smoothW H x₀ L (bohrSet N Ωc ωc) x ≤ Kc / c0 * u₀ := by
  have hc00 : 0 < c0 := by unfold c0; norm_num
  have hKc : 0 < Kc := by unfold Kc; norm_num
  calc smoothW H x₀ L (bohrSet N Ωc ωc) x ≤ avg (cell Ωc ωc (x₀ + x)) H :=
        smoothW_le_avg_cell hH x₀ L Ωc ωc x
    _ ≤ Kc * u := hcell _
    _ = Kc / c0 * (c0 * u) := by field_simp
    _ ≤ Kc / c0 * u₀ := mul_le_mul_of_nonneg_left hu₀ (by positivity)

lemma smooth_sum_le {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x) (x₀ : ZMod N) {L C : Finset (ZMod N)}
    (hC : C.Nonempty) (hL : L.Nonempty) (z : ZMod N) :
    ∑ r ∈ L, smoothW H x₀ L C r ≤ L.card * locMean H x₀ L ∧
      ∑ r ∈ L, smoothW H x₀ L C (z - r) ≤ L.card * locMean H x₀ L := by
  constructor
  · rw [← sum_smoothW H x₀ hC hL]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun r _ _ => smoothW_nonneg hH x₀ L C r
  · rw [← sum_smoothW H x₀ hC hL]
    calc ∑ r ∈ L, smoothW H x₀ L C (z - r) ≤ ∑ r, smoothW H x₀ L C (z - r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun r _ _ => smoothW_nonneg hH x₀ L C _
      _ = ∑ r, smoothW H x₀ L C r :=
          Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun r => rfl)

end W58B

open W58B in
set_option linter.unusedVariables false in
/-- The potential drop for returning pairs (paper L1289-L1298): from the second moment of `P_C F`
(`F = F₁` or `F₂`), the boundary estimate `O(M²ζ)` by regularity of `L` (`DilAt` chain; this is
the remaining "O(M²ζ) boundary step" of the STATUS row), `U ≤ K u` from `NoConc`, `u₀ ≥ c₀ u`, and
`potential_drop_of_second_moment` with `K' = K/c₀`. -/
theorem second_alternative_drop (par : Par) (P : CellPair Creg N) {ωL ωS : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) (x₀ y₀ : ZMod N)
    (Ωc : Finset (ZMod N)) (ωc : ℝ) {A W A' W' : ℝ} (hC : PermittedAt par A' W' P.Ω ωS Ωc ωc)
    (hC' : PermittedAt par A W P.Ω P.ω Ωc ωc) (hnc : NoConc par A W P)
    (hu : par.κ ≤ P.u) (hv : par.κ ≤ P.v)
    (hu₀ : c0 * P.u ≤ locMean P.H₁ x₀ (bohrSet N P.Ω ωL))
    (hv₀ : c0 * P.v ≤ locMean P.H₂ y₀ (bohrSet N P.Ω ωL))
    (hsq : 1 + par.c₂ / 3 ≤ ((bohrSet N P.Ω ωL).card : ℝ)⁻¹ * ∑ x,
        (avg (bohrSet N Ωc ωc) fun t => locF P.H₁ x₀ (bohrSet N P.Ω ωL) (x + t)) ^ 2 ∨
      1 + par.c₂ / 3 ≤ ((bohrSet N P.Ω ωL).card : ℝ)⁻¹ * ∑ x,
        (avg (bohrSet N Ωc ωc) fun t => locF P.H₂ y₀ (bohrSet N P.Ω ωL) (x + t)) ^ 2) :
    avg (bohrSet N P.Ω ωL) (fun r => avg (bohrSet N P.Ω ωS) fun s =>
      avg (bohrSet N P.Ω ωS) fun s' =>
      (smoothW P.H₁ x₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) r *
        smoothW P.H₂ y₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) (s + s' - r)) ^ CellPair.theta) ≤
      (1 - dropFactor par) *
        (locMean P.H₁ x₀ (bohrSet N P.Ω ωL) * locMean P.H₂ y₀ (bohrSet N P.Ω ωL)) ^
          CellPair.theta := by
  obtain ⟨hωL0, hωL1, hregL, -, -⟩ := dil_facts par P.nonempty P.ω_pos P.ω_le hL
  obtain ⟨hωS0, hωS1, -, hωSle, -⟩ := dil_facts par P.nonempty hωL0 hωL1 hS
  obtain ⟨-, hωc0, -, -, hCsubS, -, -, -⟩ := hC
  have hc00 : 0 < c0 := by unfold c0; norm_num
  have hDpos : (0 : ℝ) < P.Ω.card := by exact_mod_cast P.nonempty.card_pos
  have hCD : 0 < Creg * (P.Ω.card : ℝ) := mul_pos creg_pos hDpos
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  have hτ0 : 0 < 1 / (Creg * (P.Ω.card : ℝ)) := by positivity
  have hτ1 : 1 / (Creg * (P.Ω.card : ℝ)) ≤ 1 := by
    have hC1 : (1 : ℝ) ≤ Creg := by rw [creg_eq]; norm_num
    have hD1 : (1 : ℝ) ≤ P.Ω.card := by exact_mod_cast P.nonempty.card_pos
    rw [div_le_one hCD]; exact one_le_mul_of_one_le_of_one_le hC1 hD1
  have hτζ : 0 ≤ 1 / (Creg * (P.Ω.card : ℝ)) * par.ζ := by positivity
  -- containment of the permitted shape in the window
  have hCsub : bohrSet N Ωc ωc ⊆
      bohrSet N P.Ω (1 / (Creg * P.Ω.card) * (par.ζ / 100) * ωL) := by
    refine hCsubS.trans (BohrRegular.bohrSet_mono P.Ω ?_)
    have hωSL : ωS ≤ ωL := by
      have := mul_le_mul hτ1 hζ1 hζ0.le zero_le_one
      nlinarith
    have : 0 ≤ 1 / (Creg * (P.Ω.card : ℝ)) * par.ζ := hτζ
    have e : 1 / (Creg * (P.Ω.card : ℝ)) * par.ζ / 100 * ωS =
        (1 / (Creg * (P.Ω.card : ℝ)) * par.ζ) / 100 * ωS := rfl
    have e2 : 1 / (Creg * (P.Ω.card : ℝ)) * (par.ζ / 100) * ωL =
        (1 / (Creg * (P.Ω.card : ℝ)) * par.ζ) / 100 * ωL := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hωSL (by positivity)
  have hH₁0 : ∀ x, 0 ≤ P.H₁ x := fun x => (P.H₁_mem x).1
  have hH₂0 : ∀ x, 0 ≤ P.H₂ x := fun x => (P.H₂_mem x).1
  have hUK : ∀ x, smoothW P.H₁ x₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) x ≤
      Kc / c0 * locMean P.H₁ x₀ (bohrSet N P.Ω ωL) :=
    smooth_le hH₁0 x₀ _ (fun x => (hnc Ωc ωc hC' x).1) hu₀
  have hWK : ∀ x, smoothW P.H₂ y₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) x ≤
      Kc / c0 * locMean P.H₂ y₀ (bohrSet N P.Ω ωL) :=
    smooth_le hH₂0 y₀ _ (fun x => (hnc Ωc ωc hC' x).2) hv₀
  have hu₀' : c0 * par.κ ≤ locMean P.H₁ x₀ (bohrSet N P.Ω ωL) :=
    (mul_le_mul_of_nonneg_left hu hc00.le).trans hu₀
  have hv₀' : c0 * par.κ ≤ locMean P.H₂ y₀ (bohrSet N P.Ω ωL) :=
    (mul_le_mul_of_nonneg_left hv hc00.le).trans hv₀
  have hu₀pos : 0 < locMean P.H₁ x₀ (bohrSet N P.Ω ωL) :=
    lt_of_lt_of_le (mul_pos hc00 par.hκ0) hu₀'
  have hv₀pos : 0 < locMean P.H₂ y₀ (bohrSet N P.Ω ωL) :=
    lt_of_lt_of_le (mul_pos hc00 par.hκ0) hv₀'
  have hLne : (bohrSet N P.Ω ωL).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (BohrRegular.cardR_pos P.Ω hωL0.le))
  have hCne : (bohrSet N Ωc ωc).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (BohrRegular.cardR_pos Ωc hωc0.le))
  have hSne : (bohrSet N P.Ω ωS).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (BohrRegular.cardR_pos P.Ω hωS0.le))
  have hK1 : (1 : ℝ) ≤ Kc / c0 := by unfold Kc c0; norm_num
  have hc5 : 0 < par.c₂ / 5 := by
    have := (par_facts par).2.1; positivity
  have hdrop : ∀ s ∈ bohrSet N P.Ω ωS, ∀ s' ∈ bohrSet N P.Ω ωS,
      avg (bohrSet N P.Ω ωL) (fun r => (smoothW P.H₁ x₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) r *
        smoothW P.H₂ y₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) (s + s' - r)) ^ CellPair.theta) ≤
      (1 - dropFactor par) *
        (locMean P.H₁ x₀ (bohrSet N P.Ω ωL) * locMean P.H₂ y₀ (bohrSet N P.Ω ωL)) ^
          CellPair.theta := by
    intro s hs s' hs'
    have hz : s + s' ∈ bohrSet N P.Ω (1 / (Creg * P.Ω.card) * (par.ζ / 250) * ωL) := by
      refine BohrRegular.bohrSet_mono P.Ω ?_ (bohrSet_add_subset N P.Ω s hs s' hs')
      linarith
    have h := drop_at (bohrSet N P.Ω ωL) hLne
      (smoothW P.H₁ x₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc))
      (smoothW P.H₂ y₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc))
      (locMean P.H₁ x₀ (bohrSet N P.Ω ωL)) (locMean P.H₂ y₀ (bohrSet N P.Ω ωL))
      (Kc / c0) (par.c₂ / 5) (s + s')
      (smoothW_nonneg hH₁0 x₀ _ _) (smoothW_nonneg hH₂0 y₀ _ _) hu₀pos hv₀pos
      (fun r _ => hUK r) (fun r _ => hWK _) hK1 hc5
      (smooth_sum_le hH₁0 x₀ hCne hLne (s + s')).1 (smooth_sum_le hH₂0 y₀ hCne hLne (s + s')).2
      (by
        rcases hsq with h | h
        · left
          have e0 : (bohrSet N P.Ω ωL).image (· + (0 : ZMod N)) = bohrSet N P.Ω ωL := by simp
          have := moment_lower par P.nonempty hωL0 hωL1 hregL hωc0 hCsub
            (fun x => P.H₁_mem x) x₀ hu₀' hUK (e := 0)
            (BohrRegular.bohrSet_mono P.Ω (by positivity)
              (BohrRegular.zero_mem_bohrSet P.Ω le_rfl)) h
          rwa [e0] at this
        · right
          have := moment_lower par P.nonempty hωL0 hωL1 hregL hωc0 hCsub
            (fun x => P.H₂_mem x) y₀ hv₀' hWK (e := s + s') hz h
          rwa [← sum_reflect] at this)
    rwa [dropFactor_eq] at h
  have e1 : avg (bohrSet N P.Ω ωL) (fun r => avg (bohrSet N P.Ω ωS) fun s =>
      avg (bohrSet N P.Ω ωS) fun s' =>
      (smoothW P.H₁ x₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) r *
        smoothW P.H₂ y₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) (s + s' - r)) ^ CellPair.theta) =
      avg (bohrSet N P.Ω ωS) fun s => avg (bohrSet N P.Ω ωS) fun s' =>
        avg (bohrSet N P.Ω ωL) (fun r =>
      (smoothW P.H₁ x₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) r *
        smoothW P.H₂ y₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) (s + s' - r)) ^ CellPair.theta) := by
    rw [avg_comm (bohrSet N P.Ω ωL) (bohrSet N P.Ω ωS)]
    congr 1
    funext s
    exact avg_comm (bohrSet N P.Ω ωL) (bohrSet N P.Ω ωS) _
  rw [e1]
  exact avg_le_const hSne fun s hs => avg_le_const hSne fun s' hs' => hdrop s hs s' hs'

end BasecaseSetup
end MultilinearJumps

end
