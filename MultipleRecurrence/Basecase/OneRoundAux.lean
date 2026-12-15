module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MultipleRecurrence.Basecase.SmallFragments
public import MultipleRecurrence.Basecase.SmallAccounting
public import MultipleRecurrence.Basecase.SmallDiscard
public import MultipleRecurrence.Basecase.RemovalRound
public import MultipleRecurrence.Basecase.Localization
public import MultipleRecurrence.Basecase.FirstAlt
public import MultipleRecurrence.Basecase.Sampling
public import MultipleRecurrence.Basecase.CapShape
public import MultipleRecurrence.Basecase.Drop
public import MultipleRecurrence.Basecase.Return
public import MultipleRecurrence.Basecase.MeasureBounds
public import MultipleRecurrence.Basecase.Choices
public import MultipleRecurrence.Analysis.LocalizedDichotomy

/-! # One round: auxiliary facts

Dilations, permitted shapes and the invariant `Adm` (existence of regular dilates, change of
base of a permitted shape, one step of `Adm`), bounds on the truncated function `a`, and facts on
the local means and the measures `centerNu`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
namespace W61A

variable {N : ℕ} [NeZero N]

/-! ### Dilations and permitted shapes -/

/-- Every width has a regular small dilate. -/
lemma exists_dilAt (par : Par) {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty) {ω₀ : ℝ} (h0 : 0 < ω₀)
    (h1 : ω₀ ≤ 1) : ∃ ω₁, DilAt par Ω ω₀ ω₁ := by
  obtain ⟨hτ1, hτ0⟩ := W55B.Measure.tau_le hΩ
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  obtain ⟨s, hs, hreg⟩ := BohrRegular.regular_dilate_aux N Ω hΩ ω₀
    (1 / (Creg * Ω.card) * par.ζ / 500) h0 h1 (by positivity) (by nlinarith)
  refine ⟨s * ω₀, s, ⟨?_, hs.2⟩, rfl, hreg⟩
  have := hs.1
  linarith

/-- The data of a dilation step: positivity, nesting, regularity and the logarithmic loss. -/
lemma dil_data (par : Par) {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty) {ω₀ ω₁ : ℝ} (hω0 : 0 < ω₀)
    (hω1 : ω₀ ≤ 1) (h : DilAt par Ω ω₀ ω₁) {Dmax : ℝ} (hD : (Ω.card : ℝ) ≤ Dmax) :
    0 < ω₁ ∧ ω₁ ≤ ω₀ ∧ IsRegularBohr Creg N Ω ω₁ ∧
      Real.log (ω₀ / ω₁) ≤ Real.log (2000 * Creg * Dmax / par.ζ) := by
  obtain ⟨hp0, -, hreg, hle, hge⟩ := W58B.dil_facts par hΩ hω0 hω1 h
  obtain ⟨hτ1, hτ0⟩ := W55B.Measure.tau_le hΩ
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  have hD1 : (1 : ℝ) ≤ Ω.card := by exact_mod_cast hΩ.card_pos
  have hC : (0 : ℝ) < Creg := W58B.creg_pos
  have hle1 : ω₁ ≤ ω₀ := by
    have h1 : 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 500 ≤ 1 := by
      have : 1 / (Creg * (Ω.card : ℝ)) * par.ζ ≤ 1 / 400 * 1 :=
        mul_le_mul hτ1 hζ1 hζ0.le (by norm_num)
      linarith
    calc ω₁ ≤ 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 500 * ω₀ := hle
      _ ≤ 1 * ω₀ := mul_le_mul_of_nonneg_right h1 hω0.le
      _ = ω₀ := one_mul _
  refine ⟨hp0, hle1, hreg, ?_⟩
  have hq : ω₀ / ω₁ ≤ 2000 * Creg * Dmax / par.ζ := by
    rw [div_le_div_iff₀ hp0 hζ0]
    have h2 : par.ζ * ω₀ ≤ 1000 * (Creg * Ω.card * ω₁) := by linarith
    have h3 : Creg * Ω.card * ω₁ ≤ Creg * Dmax * ω₁ := by
      have := mul_le_mul_of_nonneg_left hD hC.le
      exact mul_le_mul_of_nonneg_right this hp0.le
    nlinarith
  exact Real.log_le_log (div_pos hω0 hp0) hq

/-- A regular small dilate is a permitted shape (with the same frequencies). -/
lemma permitted_of_dil (par : Par) {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty) {ω₀ ω₁ : ℝ}
    (hω0 : 0 < ω₀) (hω1 : ω₀ ≤ 1) (h : DilAt par Ω ω₀ ω₁) {A W Dmax : ℝ} (hA : 0 ≤ A)
    (hD : (Ω.card : ℝ) ≤ Dmax) (hW : Real.log (2000 * Creg * Dmax / par.ζ) ≤ W) :
    PermittedAt par A W Ω ω₀ Ω ω₁ := by
  obtain ⟨hp0, hle1, hreg, hlog⟩ := dil_data par hΩ hω0 hω1 h hD
  obtain ⟨-, -, -, hle, -⟩ := W58B.dil_facts par hΩ hω0 hω1 h
  obtain ⟨hτ1, hτ0⟩ := W55B.Measure.tau_le hΩ
  have hζ0 := par.hζ0
  have hCpos : (0 : ℝ) < Creg := W58B.creg_pos
  have hDpos : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hX : 0 ≤ 1 / (Creg * (Ω.card : ℝ)) * par.ζ * ω₀ := by positivity
  refine ⟨hΩ, hp0, hle1.trans hω1, hreg, ?_, ?_, by linarith, hlog.trans hW⟩
  · intro x hx
    refine BohrRegular.bohrSet_mono Ω ?_ hx
    have e : 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 500 * ω₀ =
        1 / (Creg * (Ω.card : ℝ)) * par.ζ * ω₀ / 500 := by ring
    have e2 : 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 100 * ω₀ =
        1 / (Creg * (Ω.card : ℝ)) * par.ζ * ω₀ / 100 := by ring
    rw [e2]; rw [e] at hle; linarith
  · intro x hx
    refine BohrRegular.bohrSet_mono Ω ?_ (by unfold bohrPlus at hx; exact hx)
    have h5 : (1 + 1 / (Creg * (Ω.card : ℝ))) * ω₁ ≤ 2 * ω₁ := by
      have : 1 / (Creg * (Ω.card : ℝ)) ≤ 1 := by linarith
      nlinarith
    have e : 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 500 * ω₀ =
        1 / (Creg * (Ω.card : ℝ)) * par.ζ * ω₀ / 500 := by ring
    have e2 : 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 50 * ω₀ =
        1 / (Creg * (Ω.card : ℝ)) * par.ζ * ω₀ / 50 := by ring
    rw [e2]; rw [e] at hle; linarith

/-- Change of the base width of a permitted shape. -/
lemma permitted_rebase {par : Par} {Ω : Finset (ZMod N)} {ω₀ ω₁ : ℝ} {Ω' : Finset (ZMod N)}
    {ω' : ℝ} {A₁ A W₁ W V : ℝ} (h : PermittedAt par A₁ W₁ Ω ω₁ Ω' ω') (h1 : 0 < ω₁)
    (h0 : 0 < ω₀) (hle : ω₁ ≤ ω₀) (hlog : Real.log (ω₀ / ω₁) ≤ V) (hA : A₁ ≤ A)
    (hW : W₁ + V ≤ W) : PermittedAt par A W Ω ω₀ Ω' ω' := by
  obtain ⟨hne, hω'0, hω'1, hreg, hs1, hs2, hcard, hl⟩ := h
  have hC := W58B.creg_pos
  have hτ : 0 ≤ 1 / (Creg * (Ω.card : ℝ)) * par.ζ := by
    have := par.hζ0
    positivity
  refine ⟨hne, hω'0, hω'1, hreg, ?_, ?_, hcard.trans (by linarith), ?_⟩
  · intro x hx
    refine BohrRegular.bohrSet_mono Ω ?_ (hs1 hx)
    have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 100 by
      positivity)
    linarith
  · intro x hx
    refine BohrRegular.bohrSet_mono Ω ?_ (hs2 hx)
    have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 / (Creg * (Ω.card : ℝ)) * par.ζ / 50 by
      positivity)
    linarith
  · have e : ω₀ / ω' = (ω₀ / ω₁) * (ω₁ / ω') := by field_simp
    rw [e, Real.log_mul (div_pos h0 h1).ne' (div_pos h1 hω'0).ne']
    linarith

/-- One step of the invariant `Adm`. -/
lemma adm_succ {par : Par} {A W : ℝ} {r : ℕ} {P : CellPair Creg N} (hP : Adm A W r P)
    {Ω' : Finset (ZMod N)} {ω' : ℝ} (h : PermittedAt par A W P.Ω P.ω Ω' ω')
    {Q : CellPair Creg N} (hQΩ : Q.Ω = Ω') (hQω : Q.ω = ω') : Adm A W (r + 1) Q := by
  obtain ⟨-, hω'0, -, -, -, -, hcard, hl⟩ := h
  obtain ⟨h1, h2⟩ := hP
  unfold Adm
  rw [hQΩ, hQω]
  refine ⟨?_, ?_⟩
  · push_cast; linarith
  · have := P.ω_pos
    have e : 1 / ω' = (1 / P.ω) * (P.ω / ω') := by field_simp
    rw [e, Real.log_mul (by have := P.ω_pos; positivity) (div_pos P.ω_pos hω'0).ne']
    push_cast; linarith

/-! ### The truncated function -/

omit [NeZero N] in
lemma truncA_abs (par : Par) {f g : ZMod N → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hf : ∀ z, f z ≤ Real.exp par.p) (hg0 : ∀ z, 0 ≤ g z) (z : ZMod N) :
    |truncA f g par.ε par.b z| ≤ 3 * Real.exp par.b := by
  have hpb : Real.exp par.p ≤ Real.exp par.b :=
    Real.exp_le_exp.2 (by have := par.hp; have := par.hb; linarith)
  have hm0 : 0 ≤ min (g z) (Real.exp par.b) := le_min (hg0 z) (Real.exp_pos _).le
  have hm1 : min (g z) (Real.exp par.b) ≤ Real.exp par.b := min_le_right _ _
  have he := Real.exp_pos par.b
  have hε0 := par.hε0
  have hε1 := par.hε1
  unfold truncA
  rw [abs_le]
  have := hf0 z
  have := hf z
  constructor <;> nlinarith

omit [NeZero N] in
lemma truncA_le (par : Par) {f g : ZMod N → ℝ} (hf : ∀ z, f z ≤ Real.exp par.p)
    (hg0 : ∀ z, 0 ≤ g z) (z : ZMod N) : truncA f g par.ε par.b z ≤ Real.exp par.p := by
  have hm0 : 0 ≤ min (g z) (Real.exp par.b) := le_min (hg0 z) (Real.exp_pos _).le
  have hε0 := par.hε0
  unfold truncA
  have := hf z
  nlinarith

/-! ### Measures -/

omit [NeZero N] in
lemma unifMeas_nonneg (S : Finset (ZMod N)) (z : ZMod N) : 0 ≤ unifMeas S z := by
  unfold unifMeas; split_ifs
  exacts [inv_nonneg.2 (Nat.cast_nonneg _), le_rfl]

lemma conv_nonneg {F H : ZMod N → ℝ} (hF : ∀ z, 0 ≤ F z) (hH : ∀ z, 0 ≤ H z) (z : ZMod N) :
    0 ≤ conv F H z :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hF y) (hH _)

omit [NeZero N] in
lemma centerNu_nonneg (S : Finset (ZMod N)) (x₀ y₀ z : ZMod N) : 0 ≤ centerNu S x₀ y₀ z := by
  unfold centerNu
  refine SmallAux.avg_nonneg fun s => SmallAux.avg_nonneg fun s' => ?_
  unfold pointMass; split_ifs
  exacts [zero_le_one, le_rfl]

lemma sum_centerNu (S : Finset (ZMod N)) (G : ZMod N → ℝ) (x₀ y₀ : ZMod N) :
    ∑ z, G z * centerNu S x₀ y₀ z = avg S fun s => avg S fun s' => G (x₀ + y₀ + (s + s')) := by
  have key : ∀ z, G z * centerNu S x₀ y₀ z = (S.card : ℝ)⁻¹ * ∑ s ∈ S, (S.card : ℝ)⁻¹ *
      ∑ s' ∈ S, G z * pointMass (x₀ + y₀ + (s + s')) z := by
    intro z
    unfold centerNu avg
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun z _ => key z), ← Finset.mul_sum]
  unfold avg
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  unfold pointMass
  simp

/-! ### Local means -/

lemma locMean_nonneg {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x) (x₀ : ZMod N) (L : Finset (ZMod N)) :
    0 ≤ locMean H x₀ L :=
  SmallAux.avg_nonneg fun t => W58B.locW_nonneg hH x₀ L t

omit [NeZero N] in
lemma locMean_eq_avg {H : ZMod N → ℝ} (x₀ : ZMod N) (L : Finset (ZMod N)) :
    locMean H x₀ L = (L.card : ℝ)⁻¹ * ∑ t ∈ L, H (x₀ + t) := by
  unfold locMean avg
  congr 1
  exact Finset.sum_congr rfl fun t ht => by unfold locW; simp [ht]

lemma locMean_eq_avg_cell {H : ZMod N → ℝ} (x₀ : ZMod N) (Ω : Finset (ZMod N)) (ω : ℝ) :
    locMean H x₀ (bohrSet N Ω ω) = avg (cell Ω ω x₀) H := by
  rw [W58B.avg_cell, locMean_eq_avg]
  rfl

lemma locMean_le_K {par : Par} {A W : ℝ} {P : CellPair Creg N} (hnc : NoConc par A W P) {ωL : ℝ}
    (h : PermittedAt par A W P.Ω P.ω P.Ω ωL) (x₀ y₀ : ZMod N) :
    locMean P.H₁ x₀ (bohrSet N P.Ω ωL) ≤ Kc * P.u ∧
      locMean P.H₂ y₀ (bohrSet N P.Ω ωL) ≤ Kc * P.v := by
  rw [locMean_eq_avg_cell, locMean_eq_avg_cell]
  exact ⟨(hnc P.Ω ωL h x₀).1, (hnc P.Ω ωL h y₀).2⟩

lemma avg_locMean_le {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x) {E : Finset (ZMod N)}
    (hsupp : ∀ x, x ∉ E → H x = 0) {L : Finset (ZMod N)} (hL : L.Nonempty) :
    avg E (fun x₀ => locMean H x₀ L) ≤ avg E H := by
  have hLc : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hshift : ∀ t : ZMod N, ∑ x₀ ∈ E, H (x₀ + t) ≤ ∑ x ∈ E, H x := by
    intro t
    calc ∑ x₀ ∈ E, H (x₀ + t) ≤ ∑ x₀, H (x₀ + t) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hH _
      _ = ∑ x, H x := Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ => rfl
      _ = ∑ x ∈ E, H x :=
          (Finset.sum_subset (Finset.subset_univ E) fun x _ hx => hsupp x hx).symm
  unfold avg
  simp_rw [locMean_eq_avg]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  have h1 : ∑ t ∈ L, ∑ x₀ ∈ E, H (x₀ + t) ≤ L.card * ∑ x ∈ E, H x := by
    calc ∑ t ∈ L, ∑ x₀ ∈ E, H (x₀ + t) ≤ ∑ t ∈ L, ∑ x ∈ E, H x :=
          Finset.sum_le_sum fun t _ => hshift t
      _ = L.card * ∑ x ∈ E, H x := by rw [Finset.sum_const, nsmul_eq_mul]
  calc (L.card : ℝ)⁻¹ * ∑ t ∈ L, ∑ x₀ ∈ E, H (x₀ + t)
      ≤ (L.card : ℝ)⁻¹ * (L.card * ∑ x ∈ E, H x) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hLc.le)
    _ = ∑ x ∈ E, H x := by field_simp

lemma avg_locMean_pair (P : CellPair Creg N) {L : Finset (ZMod N)} (hL : L.Nonempty) :
    avg P.cell₁ (fun x₀ => locMean P.H₁ x₀ L) ≤ P.u ∧
      avg P.cell₂ (fun y₀ => locMean P.H₂ y₀ L) ≤ P.v :=
  ⟨avg_locMean_le (fun x => (P.H₁_mem x).1) P.H₁_supp hL,
    avg_locMean_le (fun x => (P.H₂_mem x).1) P.H₂_supp hL⟩

/-- The numerical gain of a small local mean: `(c₀ K)^θ ≤ 1/2`. -/
lemma small_pot {u v u₀ v₀ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀)
    (h : (u₀ < c0 * u ∧ v₀ ≤ Kc * v) ∨ (v₀ < c0 * v ∧ u₀ ≤ Kc * u)) :
    (u₀ * v₀) ^ CellPair.theta ≤ (u * v) ^ CellPair.theta / 2 := by
  have hprod : u₀ * v₀ ≤ (1 / 20) * (u * v) := by
    have e : c0 * Kc = 1 / 20 := by unfold c0 Kc; norm_num
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · calc u₀ * v₀ ≤ (c0 * u) * (Kc * v) :=
            mul_le_mul h1.le h2 hv₀ (by unfold c0; positivity)
        _ = (c0 * Kc) * (u * v) := by ring
        _ = _ := by rw [e]
    · calc u₀ * v₀ ≤ (Kc * u) * (c0 * v) :=
            mul_le_mul h2 h1.le hv₀ (by unfold Kc; positivity)
        _ = (c0 * Kc) * (u * v) := by ring
        _ = _ := by rw [e]
  have hθ : CellPair.theta = ((4 : ℕ) : ℝ)⁻¹ := by unfold CellPair.theta; norm_num
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  calc (u₀ * v₀) ^ CellPair.theta ≤ ((1 / 20) * (u * v)) ^ CellPair.theta :=
        Real.rpow_le_rpow (mul_nonneg hu₀ hv₀) hprod (by unfold CellPair.theta; norm_num)
    _ = (1 / 20 : ℝ) ^ CellPair.theta * (u * v) ^ CellPair.theta :=
        Real.mul_rpow (by norm_num) huv
    _ ≤ (1 / 2) * (u * v) ^ CellPair.theta := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg huv _)
        have h1 : (1 / 20 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
        calc (1 / 20 : ℝ) ^ CellPair.theta ≤ ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ CellPair.theta :=
              Real.rpow_le_rpow (by norm_num) h1 (by unfold CellPair.theta; norm_num)
          _ = 1 / 2 := by
              rw [hθ]; exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    _ = _ := by ring

/-! ### Fragments: monotonicity and the stopping round -/

lemma fragI_mono {r : Round Creg N} {a G₁ : ZMod N → ℝ} {I e e' : ℝ} (h : r.FragI a G₁ I e)
    (he : e ≤ e') : r.FragI a G₁ I e' := by
  unfold Round.FragI at *
  linarith

lemma fragP_mono {r : Round Creg N} {x x' : ℝ} (h : r.FragP x) (hx : x ≤ x') : r.FragP x' :=
  le_trans h hx

lemma fragL_mono {r : Round Creg N} {l l' : ZMod N → ℝ} (h : r.FragL l) (hl : ∀ z, l z ≤ l' z) :
    r.FragL l' := fun z => (h z).trans (hl z)

lemma stop_fragP (σ : ZMod N → ℝ) (hσ : ∀ z, 0 ≤ σ z) :
    (Round.stop (C := Creg) σ hσ).FragP 0 := by
  have e0 : ∑ ν : (Round.stop (C := Creg) σ hσ).ι, (Round.stop (C := Creg) σ hσ).b ν *
      ((Round.stop (C := Creg) σ hσ).child ν).Phi = 0 :=
    Finset.sum_eq_zero fun ν _ => PEmpty.elim ν
  unfold Round.FragP
  rw [e0]

lemma stop_fragL (σ : ZMod N → ℝ) (hσ : ∀ z, 0 ≤ σ z) {lam : ZMod N → ℝ}
    (h : ∀ z, σ z ≤ lam z) : (Round.stop (C := Creg) σ hσ).FragL lam := by
  intro z
  have e : (Round.stop (C := Creg) σ hσ).σ z = σ z := rfl
  have e0 : ∑ ν : (Round.stop (C := Creg) σ hσ).ι, (Round.stop (C := Creg) σ hσ).b ν *
      ((Round.stop (C := Creg) σ hσ).child ν).Lam z = 0 :=
    Finset.sum_eq_zero fun ν _ => PEmpty.elim ν
  rw [e, e0, add_zero]
  exact h z

end W61A
end BasecaseSetup
end MultilinearJumps

end
