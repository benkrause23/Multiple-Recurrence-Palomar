module

public import MultipleRecurrence.Analysis.Bohr
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Regular Bohr sets

A Bohr set `B(Ω, ω)` is *regular* if `|B_{(1+t)ω}| / |B_ω| - 1` is `O(D |t|)` for small `t`
(`D = |Ω|`).  We show that a regular dilate exists between `B_{aω/2}` and `B_{aω}`
(a one-dimensional covering argument for the monotone function `σ ↦ log |B(Ω, e^σ ω)|`), and
that for regular `B` a small Bohr translation moves `B` by a small symmetric difference
(Appendix A of the source, line 1120). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

/-- Regularity of a Bohr set (source line 1120), with explicit constant `C`. -/
def IsRegularBohr (C : ℝ) (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)) (ω : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1 / (C * Ω.card) →
    |((bohrSet N Ω ((1 + t) * ω)).card : ℝ) / (bohrSet N Ω ω).card - 1| ≤ C * Ω.card * |t|

namespace BohrRegular

variable {N : ℕ} [NeZero N]

lemma bohrSet_mono (Ω : Finset (ZMod N)) {r s : ℝ} (h : r ≤ s) :
    bohrSet N Ω r ⊆ bohrSet N Ω s := by
  intro x hx
  unfold bohrSet at hx ⊢
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, fun k hk ↦ (hx.2 k hk).trans h⟩

lemma zero_mem_bohrSet (Ω : Finset (ZMod N)) {r : ℝ} (hr : 0 ≤ r) :
    (0 : ZMod N) ∈ bohrSet N Ω r := by
  unfold bohrSet
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun k _ ↦ ?_⟩
  simp [zchar, hr]

lemma cardR_pos (Ω : Finset (ZMod N)) {r : ℝ} (hr : 0 ≤ r) :
    (0 : ℝ) < (bohrSet N Ω r).card := by
  exact_mod_cast Finset.card_pos.2 ⟨0, zero_mem_bohrSet Ω hr⟩

omit [NeZero N] in
lemma psi_zero : Bohr.psi (0 : ZMod N) = 1 := by simp [Bohr.psi]

lemma norm_one_sub_psi_neg (a : ZMod N) : ‖1 - Bohr.psi (-a)‖ = ‖1 - Bohr.psi a‖ := by
  have h : Bohr.psi (-a) * Bohr.psi a = 1 := by
    rw [← Bohr.psi_add, neg_add_cancel, psi_zero]
  have h2 : 1 - Bohr.psi (-a) = Bohr.psi (-a) * (Bohr.psi a - 1) := by
    linear_combination (-1 : ℂ) * h
  rw [h2, norm_mul, Bohr.norm_psi, one_mul, norm_sub_rev]

lemma neg_mem_bohrSet (Ω : Finset (ZMod N)) {r : ℝ} {x : ZMod N} (hx : x ∈ bohrSet N Ω r) :
    -x ∈ bohrSet N Ω r := by
  unfold bohrSet at hx ⊢
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _, fun k hk ↦ ?_⟩
  have := hx.2 k hk
  rw [Bohr.zchar_eq] at this ⊢
  rw [mul_neg, norm_one_sub_psi_neg]
  exact this

/-- Sum of increments of a monotone function over intervals with disjoint interiors. -/
lemma sum_increments_le {ι : Type*} (f : ℝ → ℝ) (hf : Monotone f)
    (a b : ι → ℝ) (u : Finset ι) (hab : ∀ i ∈ u, a i < b i)
    (hdisj : ∀ i ∈ u, ∀ j ∈ u, i ≠ j →
      Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) :
    ∀ A B : ℝ, A ≤ B → (∀ i ∈ u, A ≤ a i) → (∀ i ∈ u, b i ≤ B) →
      ∑ i ∈ u, (f (b i) - f (a i)) ≤ f B - f A := by
  classical
  revert hab hdisj
  refine Finset.induction_on_max_value b u ?_ ?_
  · intro _ _ A B hAB _ _
    simpa using hf hAB
  · intro i s hi hmax ih hab hdisj A B hAB hA hB
    have hab' : ∀ j ∈ s, a j < b j := fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    have hdisj' : ∀ j ∈ s, ∀ k ∈ s, j ≠ k →
        Disjoint (Set.Ioo (a j) (b j)) (Set.Ioo (a k) (b k)) := fun j hj k hk hjk ↦
      hdisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    have hle : ∀ j ∈ s, b j ≤ a i := by
      intro j hj
      by_contra hcon
      push Not at hcon
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      have hai := hab i (Finset.mem_insert_self _ _)
      have haj := hab j (Finset.mem_insert_of_mem hj)
      have hbj := hmax j hj
      have hm : max (a i) (a j) < b j := max_lt hcon haj
      have hp1 : max (a i) (a j) < (max (a i) (a j) + b j) / 2 := by linarith
      have hp2 : (max (a i) (a j) + b j) / 2 < b j := by linarith
      have h1 := le_max_left (a i) (a j)
      have h2 := le_max_right (a i) (a j)
      exact Set.disjoint_left.mp
        (hdisj i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hne)
        (show (max (a i) (a j) + b j) / 2 ∈ Set.Ioo (a i) (b i) from
          ⟨by linarith, by linarith⟩)
        (show (max (a i) (a j) + b j) / 2 ∈ Set.Ioo (a j) (b j) from ⟨by linarith, hp2⟩)
    have hAi : A ≤ a i := hA i (Finset.mem_insert_self _ _)
    have hbi := hab i (Finset.mem_insert_self _ _)
    have ih' := ih hab' hdisj' A (a i) hAi (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)) hle
    rw [Finset.sum_insert hi]
    have := hf (hB i (Finset.mem_insert_self _ _))
    have := hf hAB
    have := hf hbi.le
    linarith

/-- If every point of `[L0, L1]` were bad for a monotone `G`, the total increase would be
large (covering argument). -/
lemma exists_good_point (G : ℝ → ℝ) (hG : Monotone G) (L0 L1 δ K A B : ℝ) (hL : L0 < L1)
    (hδ : 0 < δ) (hK : 0 < K) (hA : A + δ ≤ L0) (hB : L1 + δ ≤ B)
    (hbound : 10 * (G B - G A) < K * (L1 - L0)) :
    ∃ σ ∈ Set.Icc L0 L1, ∀ u : ℝ, |u| ≤ δ → |G (σ + u) - G σ| ≤ K * |u| := by
  by_contra hcon
  push Not at hcon
  have key : ∀ σ ∈ Set.Icc L0 L1, ∃ r a b : ℝ, 0 < r ∧ r ≤ δ ∧ σ - r ≤ a ∧ b ≤ σ + r ∧
      b - a = r ∧ K * r < G b - G a := by
    intro σ hσ
    obtain ⟨u, hu1, hu2⟩ := hcon σ hσ
    rcases le_total 0 u with h0 | h0
    · have hpos : 0 < u := by
        rcases h0.eq_or_lt with h | h
        · subst h; simp at hu2
        · exact h
      rw [abs_of_nonneg h0] at hu1 hu2
      rw [abs_of_nonneg (sub_nonneg.2 (hG (by linarith)))] at hu2
      exact ⟨u, σ, σ + u, hpos, hu1, by linarith, le_refl _, by ring, hu2⟩
    · have hpos : 0 < -u := by
        rcases h0.eq_or_lt with h | h
        · subst h; simp at hu2
        · linarith
      rw [abs_of_nonpos h0] at hu1 hu2
      rw [abs_of_nonpos (sub_nonpos.2 (hG (by linarith)))] at hu2
      exact ⟨-u, σ + u, σ, hpos, hu1, by linarith, by linarith, by ring, by linarith⟩
  choose! r a b hspec using key
  obtain ⟨t, ht, hcov⟩ := (isCompact_Icc (a := L0) (b := L1)).elim_nhds_subcover
    (fun σ ↦ Metric.ball σ (r σ)) (fun σ hσ ↦ Metric.ball_mem_nhds σ (hspec σ hσ).1)
  obtain ⟨u, hut, hudisj, hucov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball (t := (t : Set ℝ))
      (x := fun s : ℝ ↦ s) (r := r) (R := δ)
      (fun σ hσ ↦ (hspec σ (ht σ hσ)).2.1) 5 (by norm_num)
  have hufin : u.Finite := t.finite_toSet.subset hut
  have hmem : ∀ x, x ∈ hufin.toFinset ↔ x ∈ u := fun x ↦ hufin.mem_toFinset
  have hbI : ∀ x ∈ hufin.toFinset, x ∈ Set.Icc L0 L1 := fun x hx ↦
    ht x (hut ((hmem x).1 hx))
  have hcover : Set.Icc L0 L1 ⊆ ⋃ x ∈ hufin.toFinset, Metric.ball x (5 * r x) := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 (hcov hy)
    obtain ⟨x, hxu, hsub⟩ := hucov c hc
    exact Set.mem_biUnion ((hmem x).2 hxu) (hsub hyc)
  have hvol : ENNReal.ofReal (L1 - L0) ≤
      ∑ x ∈ hufin.toFinset, ENNReal.ofReal (2 * (5 * r x)) := by
    calc ENNReal.ofReal (L1 - L0) = volume (Set.Icc L0 L1) := by rw [Real.volume_Icc]
      _ ≤ volume (⋃ x ∈ hufin.toFinset, Metric.ball x (5 * r x)) := measure_mono hcover
      _ ≤ ∑ x ∈ hufin.toFinset, volume (Metric.ball x (5 * r x)) :=
          measure_biUnion_finset_le _ _
      _ = _ := by simp only [Real.volume_ball]
  have hrpos : ∀ x ∈ hufin.toFinset, 0 < r x := fun x hx ↦ (hspec x (hbI x hx)).1
  have hsumnn : 0 ≤ ∑ x ∈ hufin.toFinset, 2 * (5 * r x) :=
    Finset.sum_nonneg fun x hx ↦ by have := hrpos x hx; positivity
  have hreal : L1 - L0 ≤ ∑ x ∈ hufin.toFinset, 2 * (5 * r x) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x hx ↦ by have := hrpos x hx; positivity)] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff hsumnn).1 hvol
  have hinc : ∑ x ∈ hufin.toFinset, (G (b x) - G (a x)) ≤ G B - G A := by
    refine sum_increments_le G hG a b hufin.toFinset (fun x hx ↦ ?_) (fun i hi j hj hij ↦ ?_)
      A B (by linarith) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hspec x (hbI x hx)
      linarith
    · obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6⟩ := hspec i (hbI i hi)
      obtain ⟨hj1, hj2, hj3, hj4, hj5, hj6⟩ := hspec j (hbI j hj)
      have h := hudisj ((hmem i).1 hi) ((hmem j).1 hj) hij
      simp only [Function.onFun, Real.ball_eq_Ioo] at h
      exact Disjoint.mono (Set.Ioo_subset_Ioo hi3 hi4) (Set.Ioo_subset_Ioo hj3 hj4) h
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hspec x (hbI x hx)
      have := (hbI x hx).1
      linarith
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hspec x (hbI x hx)
      have := (hbI x hx).2
      linarith
  have hlow : ∑ x ∈ hufin.toFinset, K * r x ≤ ∑ x ∈ hufin.toFinset, (G (b x) - G (a x)) :=
    Finset.sum_le_sum fun x hx ↦ (hspec x (hbI x hx)).2.2.2.2.2.le
  rw [← Finset.mul_sum] at hlow
  have h10 : ∑ x ∈ hufin.toFinset, 2 * (5 * r x) = 10 * ∑ x ∈ hufin.toFinset, r x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h10] at hreal
  nlinarith

lemma log_card_two_le (Ω : Finset (ZMod N)) (hΩ : Ω.Nonempty) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    Real.log ((bohrSet N Ω (2 * r)).card : ℝ) ≤
      Ω.card * Real.log 7 + Real.log ((bohrSet N Ω r).card : ℝ) := by
  have h := card_bohrSet_two_le N Ω hΩ hr0 hr1
  have e : bohrDoublingConst = 7 := rfl
  rw [e] at h
  calc _ ≤ Real.log (7 ^ Ω.card * ((bohrSet N Ω r).card : ℝ)) :=
        Real.log_le_log (cardR_pos Ω (by linarith)) h
    _ = _ := by
        rw [Real.log_mul (by positivity) (cardR_pos Ω hr0.le).ne', Real.log_pow]

lemma regular_dilate_aux (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)) (hΩ : Ω.Nonempty)
    (ω a : ℝ) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ s ∈ Set.Icc (a / 2) a, IsRegularBohr 400 N Ω (s * ω) := by
  have hD : (1 : ℝ) ≤ Ω.card := by exact_mod_cast hΩ.card_pos
  have hDpos : (0 : ℝ) < Ω.card := by linarith
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, ∀ σ, G σ =
      Real.log ((bohrSet N Ω (Real.exp σ * ω)).card : ℝ) := ⟨_, fun _ ↦ rfl⟩
  have hGmono : Monotone G := by
    intro σ τ h
    rw [hGdef, hGdef]
    have h1 : Real.exp σ * ω ≤ Real.exp τ * ω := by gcongr
    exact Real.log_le_log (cardR_pos Ω (by positivity))
      (by exact_mod_cast Finset.card_le_card (bohrSet_mono Ω h1))
  have hr0 : 0 < a / 4 * ω := by positivity
  have hr1 : a / 4 * ω ≤ 1 / 4 := by nlinarith
  have hinc : G (Real.log (2 * a)) - G (Real.log (a / 4)) ≤ 3 * Ω.card * Real.log 7 := by
    have e1 : Real.exp (Real.log (a / 4)) * ω = a / 4 * ω := by
      rw [Real.exp_log (by positivity)]
    have e2 : Real.exp (Real.log (2 * a)) * ω = 2 * (2 * (2 * (a / 4 * ω))) := by
      rw [Real.exp_log (by positivity)]; ring
    have h1 := log_card_two_le Ω hΩ hr0 (by linarith)
    have h2 := log_card_two_le Ω hΩ (r := 2 * (a / 4 * ω)) (by positivity) (by linarith)
    have h3 := log_card_two_le Ω hΩ (r := 2 * (2 * (a / 4 * ω))) (by positivity) (by linarith)
    rw [hGdef, hGdef, e1, e2]
    linarith
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl7 : Real.log 7 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hA : Real.log (a / 2) = Real.log (a / 4) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
  have hC : Real.log a = Real.log (a / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
  have hB : Real.log (2 * a) = Real.log a + Real.log 2 := by
    rw [← Real.log_mul ha0.ne' (by norm_num)]; congr 1; ring
  have m1 : (Ω.card : ℝ) * Real.log 7 < Ω.card * 2 := mul_lt_mul_of_pos_left hl7 hDpos
  have m2 : (Ω.card : ℝ) * 0.6931471803 < Ω.card * Real.log 2 :=
    mul_lt_mul_of_pos_left hl2 hDpos
  obtain ⟨σ, hσ, hgood⟩ := exists_good_point G hGmono (Real.log (a / 2)) (Real.log a) (1 / 100)
    (100 * Ω.card) (Real.log (a / 4)) (Real.log (2 * a)) (by linarith) (by norm_num)
    (by positivity) (by linarith) (by linarith) (by nlinarith)
  refine ⟨Real.exp σ, ⟨?_, ?_⟩, ?_⟩
  · have := Real.exp_le_exp.2 hσ.1
    rwa [Real.exp_log (by positivity)] at this
  · have := Real.exp_le_exp.2 hσ.2
    rwa [Real.exp_log ha0] at this
  · unfold IsRegularBohr
    intro t ht
    have hD400 : (400 : ℝ) * Ω.card * |t| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (400 : ℝ) * Ω.card)
      rwa [mul_one_div_cancel (by positivity)] at this
    have htsmall : |t| ≤ 1 / 400 := by
      nlinarith [abs_nonneg t, mul_nonneg (sub_nonneg.2 hD) (abs_nonneg t)]
    have ht1 : 0 < 1 + t := by have := neg_abs_le t; linarith
    have hu_abs : |Real.log (1 + t)| ≤ 2 * |t| := by
      rw [abs_le]
      constructor
      · have h1 := Real.one_sub_inv_le_log_of_pos ht1
        have h2 : (1 + t)⁻¹ ≤ 1 + 2 * |t| := by
          rw [← one_div, div_le_iff₀ ht1]
          have h3 := neg_abs_le t
          nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) (by linarith : 0 ≤ t + |t|)]
        linarith
      · have := Real.log_le_sub_one_of_pos ht1
        have := le_abs_self t
        have := abs_nonneg t
        linarith
    have hx := hgood (Real.log (1 + t)) (by linarith)
    have hexp : Real.exp (σ + Real.log (1 + t)) * ω = (1 + t) * (Real.exp σ * ω) := by
      rw [Real.exp_add, Real.exp_log ht1]; ring
    have hY : 0 < ((bohrSet N Ω (Real.exp σ * ω)).card : ℝ) := cardR_pos Ω (by positivity)
    have hX : 0 < ((bohrSet N Ω ((1 + t) * (Real.exp σ * ω))).card : ℝ) :=
      cardR_pos Ω (by have := Real.exp_pos σ; positivity)
    rw [hGdef, hGdef, hexp, ← Real.log_div hX.ne' hY.ne'] at hx
    have hqpos := div_pos hX hY
    have hx2 : |Real.log (((bohrSet N Ω ((1 + t) * (Real.exp σ * ω))).card : ℝ) /
        (bohrSet N Ω (Real.exp σ * ω)).card)| ≤ 100 * Ω.card * (2 * |t|) :=
      hx.trans (by gcongr)
    have hΔ : |Real.log (((bohrSet N Ω ((1 + t) * (Real.exp σ * ω))).card : ℝ) /
        (bohrSet N Ω (Real.exp σ * ω)).card)| ≤ 1 := by linarith
    have := Real.abs_exp_sub_one_le hΔ
    rw [Real.exp_log hqpos] at this
    nlinarith

end BohrRegular

theorem exists_regular_dilate : ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)), Ω.Nonempty →
      ∀ ω a : ℝ, 0 < ω → ω ≤ 1 → 0 < a → a ≤ 1 →
        ∃ s ∈ Set.Icc (a / 2) a, IsRegularBohr C N Ω (s * ω) := by
  refine ⟨400, by norm_num, ?_⟩
  intro N _ Ω hΩ ω a hω0 hω1 ha0 ha1
  exact BohrRegular.regular_dilate_aux N Ω hΩ ω a hω0 hω1 ha0 ha1

theorem regular_translation_bound (C : ℝ) (hC : 0 < C) (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (hΩ : Ω.Nonempty) (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr C N Ω ω) :
    ((bohrSet N Ω ((1 + 1 / (C * Ω.card)) * ω)).card : ℝ) ≤ 2 * (bohrSet N Ω ω).card ∧
    ∀ t : ℝ, 0 < t → t < 1 → ∀ x ∈ bohrSet N Ω (1 / (C * Ω.card) * t * ω),
      (((bohrSet N Ω ω) \ ((bohrSet N Ω ω).image (· + x))).card : ℝ) +
        (((bohrSet N Ω ω).image (· + x)) \ (bohrSet N Ω ω)).card ≤
        4 * t * (bohrSet N Ω ω).card := by
  have _ := hω1
  have hD : (1 : ℝ) ≤ Ω.card := by exact_mod_cast hΩ.card_pos
  have hCD : 0 < C * (Ω.card : ℝ) := by positivity
  have hτCD : C * (Ω.card : ℝ) * (1 / (C * (Ω.card : ℝ))) = 1 := by
    rw [mul_one_div_cancel hCD.ne']
  have hn : 0 < ((bohrSet N Ω ω).card : ℝ) := BohrRegular.cardR_pos Ω hω0.le
  generalize hτ : 1 / (C * (Ω.card : ℝ)) = τ at hreg hτCD ⊢
  have hτpos : 0 < τ := by rw [← hτ]; positivity
  constructor
  · have h := hreg τ (by rw [abs_of_pos hτpos, hτ])
    rw [abs_of_pos hτpos, hτCD] at h
    have h2 := (abs_le.mp h).2
    have h3 : ((bohrSet N Ω ((1 + τ) * ω)).card : ℝ) / (bohrSet N Ω ω).card ≤ 2 := by linarith
    exact (div_le_iff₀ hn).mp h3
  · intro t ht0 ht1 x hx
    have hτt : 0 < τ * t := mul_pos hτpos ht0
    have hB1 : bohrSet N Ω ((1 - τ * t) * ω) ⊆
        bohrSet N Ω ω ∩ (bohrSet N Ω ω).image (· + x) := by
      intro y hy
      rw [Finset.mem_inter]
      refine ⟨BohrRegular.bohrSet_mono Ω (by nlinarith) hy, ?_⟩
      rw [Finset.mem_image]
      refine ⟨y - x, ?_, by simp⟩
      have := bohrSet_add_subset N Ω y hy (-x) (BohrRegular.neg_mem_bohrSet Ω hx)
      have e : (1 - τ * t) * ω + τ * t * ω = ω := by ring
      rw [e] at this
      simpa [sub_eq_add_neg] using this
    have h := hreg (-(τ * t)) (by
      rw [abs_neg, abs_of_pos hτt, ← hτ]
      have : τ * t ≤ τ := mul_le_of_le_one_right hτpos.le ht1.le
      rwa [hτ])
    rw [abs_neg, abs_of_pos hτt] at h
    have e3 : C * (Ω.card : ℝ) * (τ * t) = t := by rw [← mul_assoc, hτCD, one_mul]
    rw [e3, show 1 + -(τ * t) = 1 - τ * t by ring] at h
    have h4 := (abs_le.mp h).1
    have h5 : (1 - t) * ((bohrSet N Ω ω).card : ℝ) ≤
        (bohrSet N Ω ((1 - τ * t) * ω)).card := by
      have : 1 - t ≤ ((bohrSet N Ω ((1 - τ * t) * ω)).card : ℝ) / (bohrSet N Ω ω).card := by
        linarith
      exact (le_div_iff₀ hn).mp this
    have hcard' : ((bohrSet N Ω ω).image (· + x)).card = (bohrSet N Ω ω).card :=
      Finset.card_image_of_injective _ (add_left_injective x)
    have e1 := Finset.card_sdiff_add_card_inter (bohrSet N Ω ω) ((bohrSet N Ω ω).image (· + x))
    have e2 := Finset.card_sdiff_add_card_inter ((bohrSet N Ω ω).image (· + x)) (bohrSet N Ω ω)
    rw [Finset.inter_comm, hcard'] at e2
    have hsub := Finset.card_le_card hB1
    have e1' : (((bohrSet N Ω ω) \ ((bohrSet N Ω ω).image (· + x))).card : ℝ) +
        ((bohrSet N Ω ω ∩ (bohrSet N Ω ω).image (· + x)).card : ℝ) =
        (bohrSet N Ω ω).card := by exact_mod_cast e1
    have e2' : ((((bohrSet N Ω ω).image (· + x)) \ (bohrSet N Ω ω)).card : ℝ) +
        ((bohrSet N Ω ω ∩ (bohrSet N Ω ω).image (· + x)).card : ℝ) =
        (bohrSet N Ω ω).card := by exact_mod_cast e2
    have hsub' : ((bohrSet N Ω ((1 - τ * t) * ω)).card : ℝ) ≤
        (bohrSet N Ω ω ∩ (bohrSet N Ω ω).image (· + x)).card := by exact_mod_cast hsub
    nlinarith

end MultilinearJumps

end
