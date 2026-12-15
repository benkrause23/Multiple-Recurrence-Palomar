module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.Tolerances
public import MultipleRecurrence.Paper.StoppedBranches
public import MultipleRecurrence.Paper.EnergyIncrement
public import MultipleRecurrence.Paper.Subdivision
public import MultipleRecurrence.Paper.SignCoeff

/-! # Discarded weight at stopped branches and the parameter choices of `signlem`
Step 2 of Lemma `oneincrease` (the discarded weight is at most `a₀ H`, and the size bound
`|g_i^A| ≤ B_i`), and the parameter choices in the proof of Lemma `signlem`. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace StoppedDiscard

/-- Union bound for nonnegative weights. -/
lemma union_bound {ι : Type*} [Fintype ι] (q : ι → Paper.Entry → Prop) [∀ i a, Decidable (q i a)]
    [∀ a, Decidable (∃ i, q i a)]
    (L : List Paper.Entry) (hw : ∀ a ∈ L, 0 ≤ a.weight) :
    ((L.filter fun a ↦ decide (∃ i, q i a)).map Paper.Entry.weight).sum ≤
      ∑ i, ((L.filter fun a ↦ decide (q i a)).map Paper.Entry.weight).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hw a (by simp)
    have ih' := ih fun b hb ↦ hw b (by simp [hb])
    have hnn : ∀ i, 0 ≤ ((L.filter fun a ↦ decide (q i a)).map Paper.Entry.weight).sum := by
      intro i
      apply List.sum_nonneg
      intro x hx
      simp only [List.mem_map, List.mem_filter] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact hw b (by simp [hb.1])
    have h1 : ∀ i, (((a :: L).filter fun a ↦ decide (q i a)).map Paper.Entry.weight).sum =
        (if q i a then a.weight else 0) +
          ((L.filter fun a ↦ decide (q i a)).map Paper.Entry.weight).sum := by
      intro i
      by_cases h : q i a <;> simp [h]
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    by_cases h : ∃ i, q i a
    · have : a.weight ≤ ∑ i, (if q i a then a.weight else 0) := by
        obtain ⟨i, hi⟩ := h
        calc a.weight = (if q i a then a.weight else 0) := by simp [hi]
          _ ≤ _ := Finset.single_le_sum (f := fun i ↦ if q i a then a.weight else 0)
              (fun j _ ↦ by split_ifs <;> linarith) (Finset.mem_univ i)
      simp only [List.filter_cons, h, decide_true, List.map_cons, List.sum_cons, ite_true]
      linarith
    · have : ∑ i, (if q i a then a.weight else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have : ¬ q i a := fun hq ↦ h ⟨i, hq⟩
        simp [this]
      simp only [List.filter_cons, h, decide_false]
      simp only [this, Bool.false_eq_true, ite_false]
      linarith

lemma sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma chain_count_succ {J : ℕ → Finset ℤ} (y : ℤ) (k : ℕ) :
    (((List.range (k + 1)).filter fun t ↦ decide (y ∈ J t)).length : ℝ) =
      (((List.range k).filter fun t ↦ decide (y ∈ J t)).length : ℝ) + if y ∈ J k then 1 else 0 := by
  rw [List.range_succ, List.filter_append]
  by_cases h : y ∈ J k <;> simp [h]

lemma signCoeff_inv_le (d : ℕ) {δ X : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hX4 : 4 ≤ X)
    (hu : δ⁻¹ ≤ X) :
    (signCoeff d δ)⁻¹ ≤ X ^ (((4 * 2 ^ d + d : ℕ)) : ℝ) := by
  obtain ⟨-, -, hs⟩ := signCoeff_bounds d hδ hδ1
  have h24 : 24 / δ = 24 * δ⁻¹ := by ring
  rw [h24] at hs
  have hX3 : 24 * δ⁻¹ ≤ X ^ 4 := by
    have h3 : (4 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX4 3
    have h4 : X ^ 4 = X * X ^ 3 := by ring
    have h5 : δ⁻¹ ≤ X := hu
    norm_num at h3
    nlinarith
  have h4d : (4 : ℝ) ^ d ≤ X ^ d := pow_le_pow_left₀ (by norm_num) (by linarith) d
  have h1 : (24 * δ⁻¹) ^ (2 ^ d) ≤ (X ^ 4) ^ (2 ^ d) :=
    pow_le_pow_left₀ (by positivity) hX3 _
  have hX0 : 0 < X := by linarith
  calc (signCoeff d δ)⁻¹ ≤ (24 * δ⁻¹) ^ (2 ^ d) * 4 ^ d := hs
    _ ≤ (X ^ 4) ^ (2 ^ d) * X ^ d := mul_le_mul h1 h4d (by positivity) (by positivity)
    _ = X ^ (((4 * 2 ^ d + d : ℕ)) : ℝ) := by
        rw [Real.rpow_natCast, pow_add, pow_mul]

/-- Basic facts about `X = 2 + p + δ⁻¹ + β⁻¹`. -/
lemma X_facts {p δ β : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    1 < δ⁻¹ ∧ 1 ≤ β⁻¹ ∧ 4 ≤ 2 + p + δ⁻¹ + β⁻¹ := by
  have hu : 1 < δ⁻¹ := (one_lt_inv₀ hδ).mpr hδ1
  have hw : 1 ≤ β⁻¹ := (one_le_inv₀ hβ).mpr hβ1
  exact ⟨hu, hw, by linarith⟩

lemma Q_bound {p δ β Q' C' : ℝ} (hC' : 0 ≤ C') (hp : 0 ≤ p) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hQ : Q' ≤ (2 + (2 * p + Real.log (1 / (δ ^ 2 / 3))) + (δ ^ 2 / 3)⁻¹ + β⁻¹) ^ C') :
    Q' ≤ (2 + p + δ⁻¹ + β⁻¹) ^ (4 * C') := by
  obtain ⟨hu, hw, hX4⟩ := X_facts hp hδ hδ1 hβ hβ1
  set u := δ⁻¹ with hudef
  set X := 2 + p + u + β⁻¹ with hXdef
  have hX0 : 0 < X := by linarith
  have hX2 : 16 ≤ X ^ 2 := by nlinarith
  have hXX : X ^ 4 = X ^ 2 * X ^ 2 := by ring
  have hu2 : u ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hδ2 : 0 < δ ^ 2 / 3 := by positivity
  have hinv : (δ ^ 2 / 3)⁻¹ = 3 * u ^ 2 := by
    rw [hudef]; field_simp
  have hinv1 : 1 / (δ ^ 2 / 3) = 3 * u ^ 2 := by rw [one_div, hinv]
  have hlog1 : 0 ≤ Real.log (1 / (δ ^ 2 / 3)) := by
    apply Real.log_nonneg
    rw [hinv1]; nlinarith
  have hlog2 : Real.log (1 / (δ ^ 2 / 3)) ≤ 3 * u ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / (δ ^ 2 / 3) by positivity)
    rw [hinv1] at this ⊢; linarith
  have hB0 : 0 ≤ 2 + (2 * p + Real.log (1 / (δ ^ 2 / 3))) + (δ ^ 2 / 3)⁻¹ + β⁻¹ := by
    rw [hinv]; nlinarith [sq_nonneg u]
  have hB : 2 + (2 * p + Real.log (1 / (δ ^ 2 / 3))) + (δ ^ 2 / 3)⁻¹ + β⁻¹ ≤ X ^ 4 := by
    rw [hinv, hXX]
    have h1 := mul_le_mul_of_nonneg_right hX2 (sq_nonneg X)
    have h2 : X ≤ X ^ 2 := by nlinarith
    have h3 : p ≤ X := by linarith
    have h4 : β⁻¹ ≤ X := by linarith
    linarith
  refine hQ.trans ?_
  calc _ ≤ (X ^ 4) ^ C' := Real.rpow_le_rpow hB0 hB hC'
    _ = X ^ (4 * C') := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num

lemma log_bound {p δ β : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    p + Real.log (12 / δ ^ 2) ≤ (2 + p + δ⁻¹ + β⁻¹) ^ (4 : ℕ) := by
  obtain ⟨hu, hw, hX4⟩ := X_facts hp hδ hδ1 hβ hβ1
  set u := δ⁻¹ with hudef
  set X := 2 + p + u + β⁻¹ with hXdef
  have hX2 : 16 ≤ X ^ 2 := by nlinarith
  have hXX : X ^ 4 = X ^ 2 * X ^ 2 := by ring
  have hu2 : u ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hinv2 : 12 / δ ^ 2 = 12 * u ^ 2 := by rw [hudef]; field_simp
  have hlog3 : Real.log (12 / δ ^ 2) ≤ 12 * u ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 12 / δ ^ 2 by positivity)
    rw [hinv2] at this ⊢; linarith
  rw [hXX]
  have h1 := mul_le_mul_of_nonneg_right hX2 (sq_nonneg X)
  have h2 : X ≤ X ^ 2 := by nlinarith
  have h3 : p ≤ X := by linarith
  linarith

end StoppedDiscard

variable {m : ℕ}

theorem discarded_weight_le (hm : 1 ≤ m) {C₀ a₀ : ℝ} (hC₀ : 1 ≤ C₀) (ha₀ : 0 < a₀)
    (ha₀1 : a₀ ≤ 1) (P : Finset ℤ) (L : List Paper.Entry)
    (hsite : Paper.SiteCondition P L) (hcenters : ∀ a ∈ L, a.center ∈ P)
    (hw : ∀ a ∈ L, 0 ≤ a.weight)
    (v : Fin m → ℤ → ℝ) (hv : ∀ i, ∀ y ∈ P, |v i y| ≤ 1)
    (n : Fin m → ℕ) (J : Fin m → ℕ → Finset ℤ) (D : Fin m → ℕ → ℤ → ℝ)
    (g : Fin m → ℕ → ℤ → ℝ)
    (hJ : ∀ i, ∀ t < n i, J i t ⊆ P)
    (hD : ∀ i, ∀ t < n i, ∀ y ∈ J i t, |D i t y| ≤ C₀)
    (hg0 : ∀ i, g i 0 = 0)
    (hgs : ∀ i, ∀ t < n i, g i (t + 1) =
      fun y ↦ g i t y + if y ∈ J i t then tolLam m C₀ a₀ (i + 1) * D i t y else 0)
    (hcorr : ∀ i, ∀ t < n i, tolA m C₀ a₀ (i + 1) * (J i t).card <
      ∑ y ∈ J i t, (v i y - g i t y) * D i t y) :
    ((L.filter fun a ↦ decide (∃ i : Fin m, tolT m C₀ a₀ (i + 1) + 1 ≤
        ((List.range (n i)).filter fun t ↦ decide (a.center ∈ J i t)).length)).map
      Paper.Entry.weight).sum ≤ a₀ * P.card := by
  obtain ⟨-, hspec, -, hsum, -⟩ := tolerances_spec hm hC₀ ha₀ ha₀1
  have hC : 0 < C₀ := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hper : ∀ i : Fin m, ((L.filter fun a ↦ decide (tolT m C₀ a₀ (i + 1) + 1 ≤
        ((List.range (n i)).filter fun t ↦ decide (a.center ∈ J i t)).length)).map
      Paper.Entry.weight).sum ≤
      C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 / tolT m C₀ a₀ (i + 1) * P.card := by
    intro i
    have hA := (hspec (i + 1) (by omega)).1
    have hT : 0 < tolT m C₀ a₀ (i + 1) := Nat.ceil_pos.mpr (by have := hA; positivity)
    have hTr : (0 : ℝ) < tolT m C₀ a₀ (i + 1) := by exact_mod_cast hT
    have h1 := stopped_branches_weight P L hsite hcenters hw
      ((List.range (n i)).map (J i)) (tolT m C₀ a₀ (i + 1))
    have hfilt : ∀ a : Paper.Entry,
        (((List.range (n i)).map (J i)).filter fun I ↦ decide (a.center ∈ I)).length =
          ((List.range (n i)).filter fun t ↦ decide (a.center ∈ J i t)).length := by
      intro a; rw [List.filter_map, List.length_map]; rfl
    simp only [hfilt] at h1
    have hs : (((List.range (n i)).map (J i)).map fun I ↦ (I.card : ℝ)).sum =
        ∑ t ∈ Finset.range (n i), ((J i t).card : ℝ) := by
      rw [List.map_map]
      exact StoppedDiscard.sum_map_range (fun t ↦ ((J i t).card : ℝ)) (n i)
    rw [hs] at h1
    have h2 := sum_update_sizes_le P (v i) (hv i) (a := tolA m C₀ a₀ (i + 1)) hA hC (n i)
      (J i) (D i) (hJ i) (hD i) (g i) (hg0 i) (hgs i) (hcorr i)
    refine h1.trans ?_
    have hc : 0 ≤ C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 * P.card := by positivity
    calc _ ≤ (C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 * P.card) / (tolT m C₀ a₀ (i + 1) + 1) :=
          by gcongr
      _ ≤ (C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 * P.card) / tolT m C₀ a₀ (i + 1) := by
          apply div_le_div_of_nonneg_left hc hTr (by linarith)
      _ = _ := by ring
  refine (StoppedDiscard.union_bound _ L hw).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ hper i).trans ?_
  rw [← Finset.sum_mul]
  have hconv : ∑ i : Fin m, C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 / tolT m C₀ a₀ (i + 1) =
      ∑ i ∈ Finset.Icc 1 m, C₀ ^ 2 / tolA m C₀ a₀ i ^ 2 / tolT m C₀ a₀ i := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 / tolT m C₀ a₀ (i + 1)) m]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [hconv]
  exact mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)

theorem chain_abs_le_tolB (hm : 1 ≤ m) {C₀ a₀ : ℝ} (hC₀ : 1 ≤ C₀) (ha₀ : 0 < a₀)
    (ha₀1 : a₀ ≤ 1) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) (J : ℕ → Finset ℤ) (D : ℕ → ℤ → ℝ)
    (g : ℕ → ℤ → ℝ) (hD : ∀ t < n, ∀ y ∈ J t, |D t y| ≤ C₀) (hg0 : g 0 = 0)
    (hgs : ∀ t < n, g (t + 1) =
      fun y ↦ g t y + if y ∈ J t then tolLam m C₀ a₀ i * D t y else 0)
    (y : ℤ) (hcount : ((List.range n).filter fun t ↦ decide (y ∈ J t)).length ≤
      tolT m C₀ a₀ i) :
    |g n y| ≤ tolB m C₀ a₀ i := by
  obtain ⟨-, hspec, -⟩ := tolerances_spec hm hC₀ ha₀ ha₀1
  have hA := (hspec i hi).1
  have hlam : 0 ≤ tolLam m C₀ a₀ i := by
    unfold tolLam; have : 0 < C₀ := by linarith
    positivity
  have key : ∀ k ≤ n, |g k y| ≤
      (((List.range k).filter fun t ↦ decide (y ∈ J t)).length : ℝ) * (tolLam m C₀ a₀ i * C₀) := by
    intro k
    induction k with
    | zero => intro _; simp [hg0]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [hgs k (by omega), StoppedDiscard.chain_count_succ]
      by_cases h : y ∈ J k
      · simp only [h, ite_true]
        have hDk := hD k (by omega) y h
        have : |tolLam m C₀ a₀ i * D k y| ≤ tolLam m C₀ a₀ i * C₀ := by
          rw [abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left hDk hlam
        calc |g k y + tolLam m C₀ a₀ i * D k y| ≤ |g k y| + |tolLam m C₀ a₀ i * D k y| :=
              abs_add_le _ _
          _ ≤ _ := by nlinarith
      · simpa [h] using ih'
  have := key n le_rfl
  have hc : (((List.range n).filter fun t ↦ decide (y ∈ J t)).length : ℝ) ≤ tolT m C₀ a₀ i := by
    exact_mod_cast hcount
  have h0 : 0 ≤ tolLam m C₀ a₀ i * C₀ := mul_nonneg hlam (by linarith)
  unfold tolB
  calc _ ≤ _ := this
    _ ≤ (tolT m C₀ a₀ i : ℝ) * (tolLam m C₀ a₀ i * C₀) := mul_le_mul_of_nonneg_right hc h0
    _ ≤ _ := by nlinarith

theorem signlem_parameter_choices (d : ℕ) (C' : ℝ) (hC' : 0 ≤ C') :
    ∃ C : ℝ, ∀ (p δ β Q' : ℝ), 0 ≤ p → 0 < δ → δ < 1 → 0 < β → β ≤ 1 →
      Q' ≤ (2 + (2 * p + Real.log (1 / (δ ^ 2 / 3))) + (δ ^ 2 / 3)⁻¹ + β⁻¹) ^ C' →
      ∃ q : ℝ, Q' + 2 ≤ q ∧ 4 * Real.exp (p - q) ≤ δ ^ 2 / 3 ∧
        q ≤ (2 + p + δ⁻¹ + β⁻¹) ^ C ∧
        (signCoeff d δ)⁻¹ ≤ (2 + p + δ⁻¹ + β⁻¹) ^ C := by
  refine ⟨4 * C' + 4 + 4 * 2 ^ d + d, ?_⟩
  intro p δ β Q' hp hδ hδ1 hβ hβ1 hQ
  obtain ⟨hu, hw, hX4⟩ := StoppedDiscard.X_facts hp hδ hδ1 hβ hβ1
  have hQ' := StoppedDiscard.Q_bound hC' hp hδ hδ1 hβ hβ1 hQ
  have hlog := StoppedDiscard.log_bound hp hδ hδ1 hβ hβ1
  have hsc := StoppedDiscard.signCoeff_inv_le d hδ hδ1 hX4
    (by linarith : δ⁻¹ ≤ 2 + p + δ⁻¹ + β⁻¹)
  generalize hXdef : 2 + p + δ⁻¹ + β⁻¹ = X at hX4 hQ' hlog hsc ⊢
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h2d : (0 : ℝ) ≤ 2 ^ d := by positivity
  have hd : (0 : ℝ) ≤ d := by positivity
  have hE : 1 ≤ X ^ (4 * C') := Real.one_le_rpow hX1 (by linarith)
  refine ⟨max (Q' + 2) (p + Real.log (12 / δ ^ 2)), le_max_left _ _, ?_, ?_, ?_⟩
  · have h1 : p - max (Q' + 2) (p + Real.log (12 / δ ^ 2)) ≤ -Real.log (12 / δ ^ 2) := by
      have := le_max_right (Q' + 2) (p + Real.log (12 / δ ^ 2)); linarith
    calc 4 * Real.exp (p - max (Q' + 2) (p + Real.log (12 / δ ^ 2)))
        ≤ 4 * Real.exp (-Real.log (12 / δ ^ 2)) := by gcongr
      _ = δ ^ 2 / 3 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp; norm_num
  · apply max_le
    · calc Q' + 2 ≤ X ^ (4 * C' + 1) := by
            have : X ^ (4 * C' + 1) = X ^ (4 * C') * X := by
              rw [Real.rpow_add hX0, Real.rpow_one]
            rw [this]
            have := mul_nonneg (sub_nonneg.mpr hX4) (by linarith : 0 ≤ X ^ (4 * C'))
            linarith
        _ ≤ X ^ (4 * C' + 4 + 4 * 2 ^ d + d) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    · calc p + Real.log (12 / δ ^ 2) ≤ X ^ (4 : ℕ) := hlog
        _ = X ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast X 4).symm
        _ ≤ X ^ (4 * C' + 4 + 4 * 2 ^ d + d) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  · refine hsc.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    push_cast; linarith

end MultilinearJumps

end
