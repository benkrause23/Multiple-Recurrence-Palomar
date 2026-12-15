module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Basecase.Local
public import MultipleRecurrence.Analysis.BasecaseSetupFacts

/-! # The first alternative

`first_alternative`: if the localized convolution is `L^{2j}(ν)`-close to one and the torus bound
holds on `S`, then the localized integral is at most `η/10 (u₀v₀)^θ` plus twice the tail of `g`
(paper, "The first alternative"). Helpers live in `W55B.First`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]
namespace W55B
namespace First


lemma pt_good {f g0 ε V : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g0) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hV : |V - 1| ≤ 2 * (ε / 20)) :
    (f - (1 + ε) * g0) * V ≤ (1 + 2 * (ε / 20)) * (f - g0) := by
  rw [abs_le] at hV
  obtain ⟨h1, h2⟩ := hV
  rcases le_or_gt 0 (f - (1 + ε) * g0) with ha | ha
  · have : 0 ≤ (f - (1 + ε) * g0) * (1 + 2 * (ε / 20) - V) :=
      mul_nonneg ha (by linarith)
    nlinarith [mul_nonneg hε0.le hg]
  · have : 0 ≤ (-(f - (1 + ε) * g0)) * (V - (1 - 2 * (ε / 20))) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hε0.le hg, mul_nonneg hf hε0.le, mul_nonneg (mul_nonneg hg hε0.le) hε0.le]

lemma pt_bad {f g0 a V e1 e2 M ε : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g0) (hg1 : g0 ≤ e2) (hε0 : 0 < ε)
    (hε1 : ε < 1) (ha : a ≤ e1) (hV0 : 0 ≤ V) (hVM : V ≤ M) (he1 : 0 ≤ e1) (hM : 1 ≤ M)
    (he12 : e1 ≤ e2) :
    a * V - (1 + 2 * (ε / 20)) * (f - g0) ≤ 100 * e2 * (M + 1) := by
  have h1 : a * V ≤ e1 * M := by
    rcases le_or_gt a 0 with h | h
    · nlinarith [mul_nonneg he1 (by linarith : 0 ≤ M)]
    · nlinarith
  have h2 : -((1 + 2 * (ε / 20)) * (f - g0)) ≤ 2 * e2 := by
    nlinarith [mul_nonneg hε0.le hf, mul_nonneg hε0.le hg]
  have h3 : e1 * M ≤ e2 * M := by nlinarith
  have : 0 ≤ e2 := he1.trans he12
  nlinarith


omit [NeZero N] in
lemma avg_swap (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℝ) :
    avg A (fun x => avg B fun y => F x y) = avg B (fun y => avg A fun x => F x y) := by
  unfold avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [NeZero N] in
lemma avg_add (A : Finset (ZMod N)) (F G : ZMod N → ℝ) :
    avg A (fun x => F x + G x) = avg A F + avg A G := by
  unfold avg
  rw [Finset.sum_add_distrib, mul_add]

omit [NeZero N] in
lemma avg_const {A : Finset (ZMod N)} (hA : A.Nonempty) (c : ℝ) : avg A (fun _ => c) = c := by
  unfold avg
  have : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp [Finset.sum_const]
  field_simp

omit [NeZero N] in
lemma avg_avg_eq (S : Finset (ZMod N)) (F : ZMod N → ZMod N → ℝ) :
    avg S (fun s => avg S fun s' => F s s') = (S.card : ℝ)⁻¹ ^ 2 * ∑ s ∈ S, ∑ s' ∈ S, F s s' := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

omit [NeZero N] in
lemma locW_nonneg (H : ZMod N → ℝ) (hH : ∀ x, 0 ≤ H x) (x₀ : ZMod N) (L : Finset (ZMod N))
    (t : ZMod N) : 0 ≤ locW H x₀ L t := by
  unfold locW; split_ifs <;> simp [hH]

omit [NeZero N] in
lemma locW_le_one (H : ZMod N → ℝ) (hH : ∀ x, H x ≤ 1) (x₀ : ZMod N) (L : Finset (ZMod N))
    (t : ZMod N) : locW H x₀ L t ≤ 1 := by
  unfold locW; split_ifs <;> simp [hH]

lemma sum_locW (H : ZMod N → ℝ) (x₀ : ZMod N) (L : Finset (ZMod N)) (hL : L.Nonempty) :
    ∑ y, locW H x₀ L y = L.card * locMean H x₀ L := by
  have hc : (L.card : ℝ) ≠ 0 := by exact_mod_cast hL.card_pos.ne'
  unfold locMean avg
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  symm
  refine Finset.sum_subset (Finset.subset_univ L) (fun x _ hx => ?_)
  simp [locW, hx]



/-- The normalized localized convolution `V₀(t) = |L|⁻¹ ∑ₓ F₁(x) F₂(t - x)`. -/
noncomputable def Vf (H₁ H₂ : ZMod N → ℝ) (x₀ y₀ : ZMod N) (L : Finset (ZMod N))
    (t : ZMod N) : ℝ :=
  (L.card : ℝ)⁻¹ * ∑ x, (locW H₁ x₀ L x / locMean H₁ x₀ L) *
    (locW H₂ y₀ L (t - x) / locMean H₂ y₀ L)

lemma Vf_nonneg {H₁ H₂ : ZMod N → ℝ} (hH1 : ∀ x, 0 ≤ H₁ x) (hH2 : ∀ x, 0 ≤ H₂ x)
    (x₀ y₀ : ZMod N) (L : Finset (ZMod N)) (hu : 0 < locMean H₁ x₀ L) (hv : 0 < locMean H₂ y₀ L)
    (t : ZMod N) : 0 ≤ Vf H₁ H₂ x₀ y₀ L t := by
  unfold Vf
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
  have := locW_nonneg H₁ hH1 x₀ L x
  have := locW_nonneg H₂ hH2 y₀ L (t - x)
  positivity

lemma Vf_le {H₁ H₂ : ZMod N → ℝ} (hH1 : ∀ x, H₁ x ≤ 1) (hH2 : ∀ x, 0 ≤ H₂ x)
    (x₀ y₀ : ZMod N) (L : Finset (ZMod N)) (hL : L.Nonempty) {m : ℝ} (hm : 0 < m)
    (hu : m ≤ locMean H₁ x₀ L) (hv : 0 < locMean H₂ y₀ L) (t : ZMod N) :
    Vf H₁ H₂ x₀ y₀ L t ≤ m⁻¹ := by
  have hu0 : 0 < locMean H₁ x₀ L := lt_of_lt_of_le hm hu
  have hLc : (L.card : ℝ) ≠ 0 := by exact_mod_cast hL.card_pos.ne'
  unfold Vf
  have h1 : ∀ x, locW H₁ x₀ L x / locMean H₁ x₀ L ≤ m⁻¹ := by
    intro x
    rw [div_eq_mul_inv]
    calc locW H₁ x₀ L x * (locMean H₁ x₀ L)⁻¹ ≤ 1 * (locMean H₁ x₀ L)⁻¹ :=
          mul_le_mul_of_nonneg_right (locW_le_one _ hH1 _ _ _) (by positivity)
      _ ≤ m⁻¹ := by rw [one_mul]; exact inv_anti₀ hm hu
  have h2 : ∑ x, (locW H₁ x₀ L x / locMean H₁ x₀ L) *
        (locW H₂ y₀ L (t - x) / locMean H₂ y₀ L) ≤
      ∑ x, m⁻¹ * (locW H₂ y₀ L (t - x) / locMean H₂ y₀ L) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h1 x)
      (div_nonneg (locW_nonneg _ hH2 _ _ _) hv.le)
  have h3 : ∑ x, m⁻¹ * (locW H₂ y₀ L (t - x) / locMean H₂ y₀ L) = m⁻¹ * (L.card : ℝ) := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    have : ∑ x, locW H₂ y₀ L (t - x) = ∑ y, locW H₂ y₀ L y :=
      Fintype.sum_equiv (Equiv.subLeft t) _ _ (fun _ => rfl)
    rw [this, sum_locW _ _ _ hL]
    field_simp
  calc (L.card : ℝ)⁻¹ * ∑ x, (locW H₁ x₀ L x / locMean H₁ x₀ L) *
        (locW H₂ y₀ L (t - x) / locMean H₂ y₀ L)
      ≤ (L.card : ℝ)⁻¹ * (m⁻¹ * (L.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
    _ = m⁻¹ := by field_simp

lemma locI_eq (P : CellPair Creg N) (a : ZMod N → ℝ) (L S : Finset (ZMod N)) (hL : L.Nonempty)
    (x₀ y₀ : ZMod N) (hu : 0 < locMean P.H₁ x₀ L) (hv : 0 < locMean P.H₂ y₀ L) :
    locI P a L S x₀ y₀ = locMean P.H₁ x₀ L * locMean P.H₂ y₀ L *
      avg S (fun s => avg S fun s' => a (x₀ + y₀ + (s + s')) *
        Vf P.H₁ P.H₂ x₀ y₀ L (s + s')) := by
  have hA : ∀ t, avg L (fun r => locW P.H₁ x₀ L r * locW P.H₂ y₀ L (t - r)) =
      locMean P.H₁ x₀ L * locMean P.H₂ y₀ L * Vf P.H₁ P.H₂ x₀ y₀ L t := by
    intro t
    have hs : ∑ x ∈ L, locW P.H₁ x₀ L x * locW P.H₂ y₀ L (t - x) =
        ∑ x, locW P.H₁ x₀ L x * locW P.H₂ y₀ L (t - x) := by
      refine Finset.sum_subset (Finset.subset_univ L) (fun x _ hx => ?_)
      simp [locW, hx]
    have hsum : ∑ x, (locW P.H₁ x₀ L x / locMean P.H₁ x₀ L) *
        (locW P.H₂ y₀ L (t - x) / locMean P.H₂ y₀ L) =
        (locMean P.H₁ x₀ L * locMean P.H₂ y₀ L)⁻¹ *
          ∑ x, locW P.H₁ x₀ L x * locW P.H₂ y₀ L (t - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp
    have hLc : (L.card : ℝ) ≠ 0 := by exact_mod_cast hL.card_pos.ne'
    unfold avg Vf
    rw [hs, hsum]
    field_simp
  unfold locI
  rw [avg_swap]
  have : ∀ s, (avg L fun r => avg S fun s' => locW P.H₁ x₀ L r * locW P.H₂ y₀ L (s + s' - r) *
      a (x₀ + y₀ + (s + s'))) =
      locMean P.H₁ x₀ L * locMean P.H₂ y₀ L *
        avg S fun s' => a (x₀ + y₀ + (s + s')) * Vf P.H₁ P.H₂ x₀ y₀ L (s + s') := by
    intro s
    rw [avg_swap, ← Facts.avg_const_mul]
    congr 1; funext s'
    rw [Facts.avg_mul_const, hA]
    ring
  simp_rw [this]
  rw [Facts.avg_const_mul]

/-- Pointwise bound for the first alternative. -/
lemma pt_first {fz gz Vt ε δ ep eb M Eb a : ℝ} {j : ℕ} (ha : a = fz - (1 + ε) * min gz eb)
    (hf0 : 0 ≤ fz) (hg0 : 0 ≤ gz) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : δ = ε / 20)
    (haep : a ≤ ep) (hep : ep ≤ eb) (hep0 : 0 ≤ ep) (hV0 : 0 ≤ Vt) (hVM : Vt ≤ M) (hM1 : 1 ≤ M)
    (hEb : Eb = 100 * eb * (M + 1)) (heb : 0 < eb) :
    a * Vt ≤ (1 + 2 * δ) * ((fz - gz) + (gz - min gz eb)) +
      Eb / (2 * δ) ^ (2 * j) * |Vt - 1| ^ (2 * j) := by
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hg0' : 0 ≤ min gz eb := le_min hg0 heb.le
  have hrew : (fz - gz) + (gz - min gz eb) = fz - min gz eb := by ring
  rw [hrew]
  have hEb0 : 0 ≤ Eb := by rw [hEb]; positivity
  have hpen0 : 0 ≤ Eb / (2 * δ) ^ (2 * j) * |Vt - 1| ^ (2 * j) := by positivity
  by_cases hcase : |Vt - 1| ≤ 2 * δ
  · have := pt_good hf0 hg0' hε0 hε1 (by rwa [hδ] at hcase)
    rw [hδ] at hpen0 ⊢
    rw [ha]
    linarith
  · push Not at hcase
    have hb := pt_bad (a := a) (V := Vt) (e1 := ep) (e2 := eb) (M := M) (ε := ε) hf0 hg0'
      (min_le_right _ _) hε0 hε1 haep hV0 hVM hep0 hM1 hep
    have hpow : (2 * δ) ^ (2 * j) ≤ |Vt - 1| ^ (2 * j) :=
      pow_le_pow_left₀ (by positivity) hcase.le _
    have hge : Eb ≤ Eb / (2 * δ) ^ (2 * j) * |Vt - 1| ^ (2 * j) := by
      calc Eb = Eb / (2 * δ) ^ (2 * j) * (2 * δ) ^ (2 * j) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [hδ] at hge hpen0 ⊢
    have hb' : a * Vt - (1 + 2 * (ε / 20)) * (fz - min gz eb) ≤ Eb := by rw [hEb]; exact hb
    linarith

lemma avg_stage (S : Finset (ZMod N)) {X D Tl W : ZMod N → ZMod N → ℝ} {c K : ℝ}
    (h : ∀ s s', X s s' ≤ c * (D s s' + Tl s s') + K * W s s') :
    avg S (fun s => avg S fun s' => X s s') ≤
      c * (avg S (fun s => avg S fun s' => D s s') + avg S (fun s => avg S fun s' => Tl s s')) +
        K * avg S (fun s => avg S fun s' => W s s') := by
  refine le_trans (Facts.avg_mono _ fun s => Facts.avg_mono _ fun s' => h s s') (le_of_eq ?_)
  have h1 : ∀ s, avg S (fun s' => c * (D s s' + Tl s s') + K * W s s') =
      c * (avg S (D s) + avg S (Tl s)) + K * avg S (W s) := fun s => by
    rw [avg_add, Facts.avg_const_mul, avg_add, Facts.avg_const_mul]
  simp_rw [h1]
  simp only [avg_add, Facts.avg_const_mul]

lemma final_arith {x y T η δ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxy : x ≤ y) (hy0 : 0 ≤ y)
    (hT : 0 ≤ T) (hη : 0 < η) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 20) :
    x * ((1 + 2 * δ) * (η / 100 + T) + η / 100) ≤ η / 10 * y + 2 * T := by
  have e1 : x * ((1 + 2 * δ) * (η / 100)) ≤ y * (1.1 * (η / 100)) := by
    apply mul_le_mul hxy (by nlinarith) (by positivity) hy0
  have e2 : x * ((1 + 2 * δ) * T) ≤ 1 * (1.1 * T) := by
    apply mul_le_mul hx1 (by nlinarith) (by positivity) (by norm_num)
  have e3 : x * (η / 100) ≤ y * (η / 100) := mul_le_mul_of_nonneg_right hxy (by positivity)
  nlinarith

end First
end W55B

open W55B.First in
theorem first_alternative (par : Par) (P : CellPair Creg N) {f g : ZMod N → ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hf : ∀ z, f z ≤ Real.exp par.p) (hg0 : ∀ z, 0 ≤ g z)
    (L S : Finset (ZMod N)) (hL : L.Nonempty)
    (hS : S.Nonempty) (x₀ y₀ : ZMod N)
    (hu₀ : c0 * par.κ ≤ locMean P.H₁ x₀ L) (hv₀ : c0 * par.κ ≤ locMean P.H₂ y₀ L)
    (htor : ∀ z, avg S (fun s => f (z + s) - g (z + s)) ≤ par.η / 100)
    (hclose : ((S.card : ℝ)⁻¹) ^ 2 * ∑ s ∈ S, ∑ s' ∈ S,
      |(L.card : ℝ)⁻¹ * ∑ x, (locW P.H₁ x₀ L x / locMean P.H₁ x₀ L) *
        (locW P.H₂ y₀ L (s + s' - x) / locMean P.H₂ y₀ L) - 1| ^ (2 * par.j) ≤
        par.δ ^ (2 * par.j)) :
    locI P (truncA f g par.ε par.b) L S x₀ y₀ ≤
      par.η / 10 * (locMean P.H₁ x₀ L * locMean P.H₂ y₀ L) ^ CellPair.theta +
      2 * avg S (fun s => avg S fun s' => tailG g par.b (x₀ + y₀ + (s + s'))) := by
  have hc0 : (0 : ℝ) < c0 := by unfold c0; norm_num
  have hκ := par.hκ0
  have hcκ : 0 < c0 * par.κ := mul_pos hc0 hκ
  have hε0 := par.hε0
  have hε1 := par.hε1
  have hδ : par.δ = par.ε / 20 := par.hδ
  have hδ0 : 0 < par.δ := by rw [hδ]; positivity
  have hH1 : ∀ x, 0 ≤ P.H₁ x := fun x => (P.H₁_mem x).1
  have hH2 : ∀ x, 0 ≤ P.H₂ x := fun x => (P.H₂_mem x).1
  have hH1' : ∀ x, P.H₁ x ≤ 1 := fun x => (P.H₁_mem x).2
  have hH2' : ∀ x, P.H₂ x ≤ 1 := fun x => (P.H₂_mem x).2
  have hu0 : 0 < locMean P.H₁ x₀ L := lt_of_lt_of_le hcκ hu₀
  have hv0 : 0 < locMean P.H₂ y₀ L := lt_of_lt_of_le hcκ hv₀
  have hu1 : locMean P.H₁ x₀ L ≤ 1 :=
    Facts.avg_le_one hL fun t => locW_le_one _ hH1' _ _ _
  have hv1 : locMean P.H₂ y₀ L ≤ 1 :=
    Facts.avg_le_one hL fun t => locW_le_one _ hH2' _ _ _
  have hM : par.M = (c0 * par.κ)⁻¹ := par.hM
  have hVM : ∀ t, Vf P.H₁ P.H₂ x₀ y₀ L t ≤ par.M := fun t => by
    rw [hM]; exact Vf_le hH1' hH2 x₀ y₀ L hL hcκ hu₀ hv0 t
  have hV0 : ∀ t, 0 ≤ Vf P.H₁ P.H₂ x₀ y₀ L t := fun t => Vf_nonneg hH1 hH2 x₀ y₀ L hu0 hv0 t
  have hM1 : 1 ≤ par.M := by
    rw [hM]
    refine (one_le_inv₀ hcκ).2 ?_
    unfold c0
    nlinarith [par.hκ1]
  have hpb : par.p ≤ par.b := by have := par.hb; have := par.hp; linarith
  have hexp : Real.exp par.p ≤ Real.exp par.b := Real.exp_le_exp.2 hpb
  have hpt : ∀ s s', truncA f g par.ε par.b (x₀ + y₀ + (s + s')) *
      Vf P.H₁ P.H₂ x₀ y₀ L (s + s') ≤
      (1 + 2 * par.δ) * ((f (x₀ + y₀ + (s + s')) - g (x₀ + y₀ + (s + s'))) +
        tailG g par.b (x₀ + y₀ + (s + s'))) +
        (100 * Real.exp par.b * (par.M + 1)) / (2 * par.δ) ^ (2 * par.j) *
          |Vf P.H₁ P.H₂ x₀ y₀ L (s + s') - 1| ^ (2 * par.j) := fun s s' =>
    pt_first (a := truncA f g par.ε par.b (x₀ + y₀ + (s + s'))) rfl (hf0 _) (hg0 _) hε0 hε1 hδ
      (truncA_le (b := par.b) hε0.le hg0 hf _) hexp (Real.exp_pos _).le (hV0 _) (hVM _) hM1 rfl
      (Real.exp_pos _)
  have hstage := avg_stage S hpt
  have hT0 : 0 ≤ avg S (fun s => avg S fun s' => tailG g par.b (x₀ + y₀ + (s + s'))) :=
    Facts.avg_nonneg _ fun _ => Facts.avg_nonneg _ fun _ => tailG_nonneg _ _ _
  have hD : avg S (fun s => avg S fun s' => f (x₀ + y₀ + (s + s')) - g (x₀ + y₀ + (s + s'))) ≤
      par.η / 100 := by
    rw [avg_swap]
    calc _ ≤ avg S (fun _ => par.η / 100) := Facts.avg_mono _ fun s' => by
          have e : ∀ s, x₀ + y₀ + (s + s') = x₀ + y₀ + s' + s := fun s => by ring
          simp only [e]
          exact htor _
      _ = _ := avg_const hS _
  have hW : avg S (fun s => avg S fun s' =>
      |Vf P.H₁ P.H₂ x₀ y₀ L (s + s') - 1| ^ (2 * par.j)) ≤ par.δ ^ (2 * par.j) := by
    rw [avg_avg_eq]
    exact hclose
  have hK0 : 0 ≤ (100 * Real.exp par.b * (par.M + 1)) / (2 * par.δ) ^ (2 * par.j) := by positivity
  have hK : (100 * Real.exp par.b * (par.M + 1)) / (2 * par.δ) ^ (2 * par.j) *
      par.δ ^ (2 * par.j) ≤ par.η / 100 := by
    have h1 : (100 * Real.exp par.b * (par.M + 1)) / (2 * par.δ) ^ (2 * par.j) *
        par.δ ^ (2 * par.j) = 100 * Real.exp par.b * (par.M + 1) * (1 / 2 : ℝ) ^ (2 * par.j) := by
      rw [mul_pow, one_div, inv_pow]
      field_simp
    rw [h1]
    exact par.hjη
  have hAA : avg S (fun s => avg S fun s' =>
      truncA f g par.ε par.b (x₀ + y₀ + (s + s')) * Vf P.H₁ P.H₂ x₀ y₀ L (s + s')) ≤
      (1 + 2 * par.δ) * (par.η / 100 +
        avg S (fun s => avg S fun s' => tailG g par.b (x₀ + y₀ + (s + s')))) + par.η / 100 := by
    have h2 := mul_le_mul_of_nonneg_left hW hK0
    have h1 : 0 ≤ 1 + 2 * par.δ := by linarith
    have h3 := mul_le_mul_of_nonneg_left (add_le_add_left hD
      (avg S (fun s => avg S fun s' => tailG g par.b (x₀ + y₀ + (s + s'))))) h1
    linarith
  rw [locI_eq P _ L S hL x₀ y₀ hu0 hv0]
  have hx0 : 0 ≤ locMean P.H₁ x₀ L * locMean P.H₂ y₀ L := by positivity
  have hx1 : locMean P.H₁ x₀ L * locMean P.H₂ y₀ L ≤ 1 := by nlinarith
  have hxθ : locMean P.H₁ x₀ L * locMean P.H₂ y₀ L ≤
      (locMean P.H₁ x₀ L * locMean P.H₂ y₀ L) ^ CellPair.theta := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by positivity :
      0 < locMean P.H₁ x₀ L * locMean P.H₂ y₀ L) hx1
      (show CellPair.theta ≤ 1 by unfold CellPair.theta; norm_num)
    simpa using h
  have hy0 : 0 ≤ (locMean P.H₁ x₀ L * locMean P.H₂ y₀ L) ^ CellPair.theta :=
    Real.rpow_nonneg hx0 _
  have hδ1 : par.δ ≤ 1 / 20 := by rw [hδ]; linarith
  exact (mul_le_mul_of_nonneg_left hAA hx0).trans
    (final_arith hx0 hx1 hxθ hy0 hT0 par.hη0 hδ0.le hδ1)

end BasecaseSetup
end MultilinearJumps

end
