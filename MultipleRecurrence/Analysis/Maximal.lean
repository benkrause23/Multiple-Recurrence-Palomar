module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The discrete Hardy-Littlewood maximal inequality

For a finitely supported `G : ℤ → ℝ`, the discrete maximal function
`maximalFn G x = sup_{J ∋ x} E_{y ∈ J} |G y|` (supremum over finite integer intervals) satisfies
the weak type `(1,1)` bound `#{𝓜G > λ} ≤ 3 ‖G‖₁ / λ` (a one-dimensional Vitali covering argument)
and the strong type `(u,u)` bound `∑ (𝓜G)^u ≲_u ∑ |G|^u` for `u > 1` (layer cake formula applied to
the weak bound at height `λ/2` for the truncation `G 1_{|G| > λ/2}`). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

/-- The discrete maximal function `𝓜G(x) = sup_{J ∋ x} E_{y ∈ J} |G(y)|`, the supremum over
all finite integer intervals `J = [a, b]` with `a ≤ x ≤ b` (source, Lemma `reads`). -/
noncomputable def maximalFn (G : ℤ → ℝ) (x : ℤ) : ℝ≥0∞ :=
  ⨆ (a : ℤ) (b : ℤ) (_ : a ≤ x ∧ x ≤ b),
    (∑ y ∈ Finset.Icc a b, ‖G y‖ₑ) / ((Finset.Icc a b).card : ℝ≥0∞)

namespace Maximal

lemma tsum_enorm_ne_top (G : ℤ → ℝ) (hG : (Function.support G).Finite) :
    ∑' x, ‖G x‖ₑ ≠ ⊤ := by
  rw [tsum_eq_sum (s := hG.toFinset) (fun x hx => by
    simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx
    simp [hx])]
  exact (ENNReal.sum_lt_top.2 fun _ _ => enorm_lt_top).ne

lemma sum_Icc_le_tsum (f : ℤ → ℝ≥0∞) (a b : ℤ) : ∑ y ∈ Finset.Icc a b, f y ≤ ∑' y, f y :=
  ENNReal.sum_le_tsum _

lemma maximalFn_le_of_forall {G H : ℤ → ℝ} {c : ℝ≥0∞} (h : ∀ y, ‖G y‖ₑ ≤ ‖H y‖ₑ + c) (x : ℤ) :
    maximalFn G x ≤ maximalFn H x + c := by
  unfold maximalFn
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  have hcard : ((Finset.Icc a b).card : ℝ≥0∞) ≠ 0 := by
    have : 0 < (Finset.Icc a b).card := by
      rw [Finset.card_pos]; exact ⟨x, Finset.mem_Icc.2 hab⟩
    exact_mod_cast this.ne'
  have hcard' : ((Finset.Icc a b).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (∑ y ∈ Finset.Icc a b, ‖G y‖ₑ) / ((Finset.Icc a b).card : ℝ≥0∞)
      ≤ (∑ y ∈ Finset.Icc a b, (‖H y‖ₑ + c)) / ((Finset.Icc a b).card : ℝ≥0∞) := by
        gcongr with y hy; exact h y
    _ = (∑ y ∈ Finset.Icc a b, ‖H y‖ₑ) / ((Finset.Icc a b).card : ℝ≥0∞) + c := by
        have hc : ((Finset.Icc a b).card : ℝ≥0∞) * c / ((Finset.Icc a b).card : ℝ≥0∞) = c := by
          rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hcard hcard', one_mul]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ENNReal.add_div, hc]
    _ ≤ maximalFn H x + c := by
        gcongr
        exact le_iSup₂_of_le a b (le_iSup_of_le hab le_rfl)

/-- Intervals with large average. -/
def bigSet (G : ℤ → ℝ) (lam : ℝ≥0∞) : Set (ℤ × ℤ) :=
  {p | p.1 ≤ p.2 ∧ lam * ((Finset.Icc p.1 p.2).card : ℝ≥0∞) < ∑ y ∈ Finset.Icc p.1 p.2, ‖G y‖ₑ}

lemma card_le_of_mem_bigSet {G : ℤ → ℝ} (hN : ∑' x, ‖G x‖ₑ ≠ ⊤) {lam : ℝ} (hlam : 0 < lam)
    {p : ℤ × ℤ} (hp : p ∈ bigSet G (ENNReal.ofReal lam)) :
    ((Finset.Icc p.1 p.2).card : ℝ) ≤ (∑' x, ‖G x‖ₑ).toReal / lam := by
  have h1 := hp.2.le.trans (sum_Icc_le_tsum (fun y => ‖G y‖ₑ) p.1 p.2)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hlam.le,
    ENNReal.ofReal_le_iff_le_toReal hN] at h1
  rw [le_div_iff₀ hlam]; linarith

lemma exists_bigSet_of_lt {G : ℤ → ℝ} {lam : ℝ≥0∞} {x : ℤ} (h : lam < maximalFn G x) :
    ∃ p ∈ bigSet G lam, p.1 ≤ x ∧ x ≤ p.2 := by
  unfold maximalFn at h
  simp only [lt_iSup_iff] at h
  obtain ⟨a, b, hab, h⟩ := h
  have hpos : 0 < (Finset.Icc a b).card := by
    rw [Finset.card_pos]; exact ⟨x, Finset.mem_Icc.2 hab⟩
  have hc : ((Finset.Icc a b).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc) (Or.inl (ENNReal.natCast_ne_top _))] at h
  exact ⟨(a, b), ⟨hab.1.trans hab.2, h⟩, hab.1, hab.2⟩

/-- The interval set `[p.1, p.2]` as a `Set ℤ`. -/
def ivl (p : ℤ × ℤ) : Set ℤ := ↑(Finset.Icc p.1 p.2)

lemma exists_disjoint_cover {G : ℤ → ℝ} (hN : ∑' x, ‖G x‖ₑ ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) :
    ∃ u ⊆ bigSet G (ENNReal.ofReal lam), u.PairwiseDisjoint ivl ∧
      ∀ p ∈ bigSet G (ENNReal.ofReal lam), ∃ q ∈ u, (ivl p ∩ ivl q).Nonempty ∧
        (Finset.Icc p.1 p.2).card ≤ (Finset.Icc q.1 q.2).card := by
  set R : ℝ := (∑' x, ‖G x‖ₑ).toReal / lam with hR
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨u, hu, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    ivl (bigSet G (ENNReal.ofReal lam)) (fun p => ((Finset.Icc p.1 p.2).card : ℝ))
    (1 + 1 / (R + 1)) (by have : 0 < 1 / (R + 1) := by positivity
                          linarith)
    (fun p _ => by positivity) R (fun p hp => card_le_of_mem_bigSet hN hlam hp)
    (fun p hp => by
      have : 0 < (Finset.Icc p.1 p.2).card := by
        rw [Finset.card_pos]; exact ⟨p.1, Finset.mem_Icc.2 ⟨le_rfl, hp.1⟩⟩
      exact ⟨p.1, by simp [ivl, hp.1]⟩)
  refine ⟨u, hu, hdisj, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq, hle⟩ := hcov p hp
  refine ⟨q, hq, hpq, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have h1 : (((Finset.Icc q.1 q.2).card : ℕ) : ℝ) + 1 ≤ ((Finset.Icc p.1 p.2).card : ℝ) := by
    exact_mod_cast hcon
  have h2 : ((Finset.Icc q.1 q.2).card : ℝ) ≤ R := card_le_of_mem_bigSet hN hlam (hu hq)
  have h3 : ((Finset.Icc q.1 q.2).card : ℝ) / (R + 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h4 : (1 + 1 / (R + 1)) * ((Finset.Icc q.1 q.2).card : ℝ) =
      ((Finset.Icc q.1 q.2).card : ℝ) + ((Finset.Icc q.1 q.2).card : ℝ) / (R + 1) := by ring
  linarith

lemma tsum_sum_Icc_le (f : ℤ → ℝ≥0∞) {u : Set (ℤ × ℤ)} (hdisj : u.PairwiseDisjoint ivl) :
    ∑' q : u, ∑ y ∈ Finset.Icc q.1.1 q.1.2, f y ≤ ∑' y, f y := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← Finset.sum_biUnion]
  · exact ENNReal.sum_le_tsum _
  · intro p hp q hq hpq
    have := hdisj p.2 q.2 (fun h => hpq (Subtype.ext h))
    simpa [ivl, Function.onFun, ← Finset.disjoint_coe] using this

lemma count_enlarge (q : ℤ × ℤ) (hq : q.1 ≤ q.2) :
    Measure.count (((Finset.Icc (q.1 - ((Finset.Icc q.1 q.2).card : ℤ))
      (q.2 + ((Finset.Icc q.1 q.2).card : ℤ))) : Finset ℤ) : Set ℤ) =
      3 * ((Finset.Icc q.1 q.2).card : ℝ≥0∞) := by
  rw [Measure.count_apply_finset]
  have : (Finset.Icc (q.1 - ((Finset.Icc q.1 q.2).card : ℤ))
      (q.2 + ((Finset.Icc q.1 q.2).card : ℤ))).card = 3 * (Finset.Icc q.1 q.2).card := by
    simp only [Int.card_Icc]; omega
  rw [this]; push_cast; ring


end Maximal

open _root_.MultilinearJumps.Maximal in
/-- Weak type (1,1). -/
theorem encard_maximalFn_gt_le (G : ℤ → ℝ) (hG : (Function.support G).Finite) {lam : ℝ}
    (hlam : 0 < lam) :
    (({x : ℤ | ENNReal.ofReal lam < maximalFn G x}.encard : ℕ∞) : ℝ≥0∞) ≤
      ENNReal.ofReal (3 / lam) * ∑' x, ‖G x‖ₑ := by
  have hN := tsum_enorm_ne_top G hG
  obtain ⟨u, hu, hdisj, hcov⟩ := exists_disjoint_cover hN hlam
  have hl0 : ENNReal.ofReal lam ≠ 0 := by simpa using hlam
  have hlt : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {x : ℤ | ENNReal.ofReal lam < maximalFn G x} ⊆
      ⋃ q ∈ u, (((Finset.Icc (q.1 - ((Finset.Icc q.1 q.2).card : ℤ))
      (q.2 + ((Finset.Icc q.1 q.2).card : ℤ))) : Finset ℤ) : Set ℤ) := by
    intro x hx
    obtain ⟨p, hp, hpx1, hpx2⟩ := exists_bigSet_of_lt hx
    obtain ⟨q, hq, ⟨z, hz1, hz2⟩, hle⟩ := hcov p hp
    simp only [ivl, Finset.coe_Icc, Set.mem_Icc] at hz1 hz2
    simp only [Set.mem_iUnion, Finset.coe_Icc, Set.mem_Icc]
    refine ⟨q, hq, ?_⟩
    simp only [Int.card_Icc] at hle ⊢
    have := hp.1
    omega
  rw [← Measure.count_apply (MeasurableSet.of_discrete)]
  calc Measure.count {x : ℤ | ENNReal.ofReal lam < maximalFn G x}
      ≤ Measure.count (⋃ q ∈ u, (((Finset.Icc (q.1 - ((Finset.Icc q.1 q.2).card : ℤ))
      (q.2 + ((Finset.Icc q.1 q.2).card : ℤ))) : Finset ℤ) : Set ℤ)) := measure_mono hsub
    _ ≤ ∑' q : u, Measure.count (((Finset.Icc (q.1.1 - ((Finset.Icc q.1.1 q.1.2).card : ℤ))
      (q.1.2 + ((Finset.Icc q.1.1 q.1.2).card : ℤ))) : Finset ℤ) : Set ℤ) :=
        measure_biUnion_le _ (Set.to_countable u) _
    _ ≤ ∑' q : u, ENNReal.ofReal (3 / lam) * ∑ y ∈ Finset.Icc q.1.1 q.1.2, ‖G y‖ₑ := by
        refine ENNReal.tsum_le_tsum fun q => ?_
        have hq := hu q.2
        rw [count_enlarge q.1 hq.1]
        have h3 : ENNReal.ofReal (3 / lam) = 3 * (ENNReal.ofReal lam)⁻¹ := by
          rw [ENNReal.ofReal_div_of_pos hlam, div_eq_mul_inv]
          norm_num
        have h4 : ((Finset.Icc q.1.1 q.1.2).card : ℝ≥0∞) =
            (ENNReal.ofReal lam)⁻¹ *
              (ENNReal.ofReal lam * ((Finset.Icc q.1.1 q.1.2).card : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hl0 hlt, one_mul]
        rw [h3]
        calc 3 * ((Finset.Icc q.1.1 q.1.2).card : ℝ≥0∞)
            = 3 * ((ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam *
              ((Finset.Icc q.1.1 q.1.2).card : ℝ≥0∞))) := by rw [← h4]
          _ ≤ 3 * ((ENNReal.ofReal lam)⁻¹ * ∑ y ∈ Finset.Icc q.1.1 q.1.2, ‖G y‖ₑ) := by
            gcongr; exact hq.2.le
          _ = _ := by rw [mul_assoc]
    _ = ENNReal.ofReal (3 / lam) * ∑' q : u, ∑ y ∈ Finset.Icc q.1.1 q.1.2, ‖G y‖ₑ :=
        ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr; exact tsum_sum_Icc_le _ hdisj

namespace Maximal

lemma maximalFn_le_tsum (G : ℤ → ℝ) (x : ℤ) : maximalFn G x ≤ ∑' y, ‖G y‖ₑ := by
  unfold maximalFn
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  have hpos : 0 < (Finset.Icc a b).card := by
    rw [Finset.card_pos]; exact ⟨x, Finset.mem_Icc.2 hab⟩
  have h1 : (1 : ℝ≥0∞) ≤ ((Finset.Icc a b).card : ℝ≥0∞) := by exact_mod_cast hpos
  refine ENNReal.div_le_of_le_mul ?_
  exact (sum_Icc_le_tsum (fun y => ‖G y‖ₑ) a b).trans (le_mul_of_one_le_right zero_le h1)

lemma maximalFn_ne_top (G : ℤ → ℝ) (hG : (Function.support G).Finite) (x : ℤ) :
    maximalFn G x ≠ ⊤ :=
  ne_top_of_le_ne_top (tsum_enorm_ne_top G hG) (maximalFn_le_tsum G x)

lemma lintegral_Ioo_rpow {r s c : ℝ} (hr : -1 < r) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (c * t ^ r) =
      ENNReal.ofReal (c * s ^ (r + 1) / (r + 1)) := by
  have hint : IntervalIntegrable (fun t : ℝ => c * t ^ r) MeasureTheory.volume 0 s :=
    (intervalIntegral.intervalIntegrable_rpow' hr).const_mul c
  have hint' : IntegrableOn (fun t : ℝ => c * t ^ r) (Set.Ioo 0 s) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs] at hint
    exact hint.mono_set Set.Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 s)] fun t : ℝ => c * t ^ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg hc (Real.rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint' hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hr)]
  congr 1
  rw [Real.zero_rpow (by linarith)]
  ring

lemma lintegral_ite_Ioi {u a : ℝ} (hu : 1 < u) (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioi (0:ℝ), (if t / 2 < a then ENNReal.ofReal (6 * t ^ (u - 2)) else 0) =
      ENNReal.ofReal (6 * (2 * a) ^ (u - 1) / (u - 1)) := by
  have h1 : ∀ t : ℝ, (if t / 2 < a then ENNReal.ofReal (6 * t ^ (u - 2)) else 0) =
      (Set.Iio (2 * a)).indicator (fun t => ENNReal.ofReal (6 * t ^ (u - 2))) t := by
    intro t
    by_cases h : t / 2 < a
    · simp only [h, ↓reduceIte]; rw [Set.indicator_of_mem]; simp only [Set.mem_Iio]; linarith
    · simp only [h, ↓reduceIte]; rw [Set.indicator_of_notMem]; simp only [Set.mem_Iio]; linarith
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have : Set.Iio (2 * a) ∩ Set.Ioi 0 = Set.Ioo 0 (2 * a) := by
    ext t; simp [and_comm]
  rw [this]
  have := lintegral_Ioo_rpow (r := u - 2) (s := 2 * a) (c := 6) (by linarith) (by linarith)
    (by norm_num)
  rw [this]; congr 2 <;> ring_nf

lemma key_term {u : ℝ} (hu : 1 < u) (z : ℝ) :
    ENNReal.ofReal u * (‖z‖ₑ * ENNReal.ofReal (6 * (2 * |z|) ^ (u - 1) / (u - 1))) =
      ENNReal.ofReal (6 * u * 2 ^ (u - 1) / (u - 1)) * ‖z‖ₑ ^ u := by
  have hu0 : 0 < u := by linarith
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg z) hu0.le,
    ← ENNReal.ofReal_mul (abs_nonneg z), ← ENNReal.ofReal_mul hu0.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rcases eq_or_ne |z| 0 with h | h
  · rw [h]; simp [Real.zero_rpow hu0.ne']
  · have h2 : |z| ^ u = |z| ^ (u - 1) * |z| := by
      rw [Real.rpow_sub_one h]; field_simp
    rw [h2, Real.mul_rpow (by norm_num) (abs_nonneg z)]
    have : u - 1 ≠ 0 := by linarith
    field_simp

lemma weak_pointwise (G : ℤ → ℝ) (hG : (Function.support G).Finite) {t : ℝ} (ht : 0 < t) :
    Measure.count {a : ℤ | t < (maximalFn G a).toReal} ≤
      ENNReal.ofReal (6 / t) * ∑' y, (if t / 2 < |G y| then ‖G y‖ₑ else 0) := by
  set Gt : ℤ → ℝ := fun y => if t / 2 < |G y| then G y else 0 with hGt
  have hsupp : (Function.support Gt).Finite := by
    refine hG.subset fun y hy => ?_
    simp only [Function.mem_support, hGt] at hy ⊢
    intro h0; apply hy; simp [h0]
  have hw := encard_maximalFn_gt_le Gt hsupp (half_pos ht)
  have hsub : {a : ℤ | t < (maximalFn G a).toReal} ⊆
      {x : ℤ | ENNReal.ofReal (t / 2) < maximalFn Gt x} := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [← ENNReal.ofReal_lt_iff_lt_toReal ht.le (maximalFn_ne_top G hG a)] at ha
    by_contra hcon
    rw [not_lt] at hcon
    have hle := maximalFn_le_of_forall (G := G) (H := Gt) (c := ENNReal.ofReal (t / 2)) (fun y => by
      by_cases hy : t / 2 < |G y|
      · simp only [hGt, hy, ↓reduceIte]; exact le_self_add
      · simp only [hGt, hy, ↓reduceIte]
        rw [Real.enorm_eq_ofReal_abs, enorm_zero, zero_add]
        exact ENNReal.ofReal_le_ofReal (not_lt.1 hy)) a
    have h2 : maximalFn G a ≤ ENNReal.ofReal t := by
      refine hle.trans ((add_le_add_left hcon _).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply le_of_eq; congr 1; ring
    exact absurd ha (not_lt.2 h2)
  have h3 : ∑' y, ‖Gt y‖ₑ = ∑' y, (if t / 2 < |G y| then ‖G y‖ₑ else 0) := by
    congr 1; funext y; by_cases hy : t / 2 < |G y| <;> simp [hGt, hy]
  have h4 : ENNReal.ofReal (3 / (t / 2)) = ENNReal.ofReal (6 / t) := by
    congr 1; field_simp; norm_num
  rw [h3, h4] at hw
  calc Measure.count {a : ℤ | t < (maximalFn G a).toReal}
      ≤ Measure.count {x : ℤ | ENNReal.ofReal (t / 2) < maximalFn Gt x} := measure_mono hsub
    _ = _ := Measure.count_apply MeasurableSet.of_discrete
    _ ≤ _ := hw

/-- The integrand after the weak bound. -/
noncomputable def hTerm (G : ℤ → ℝ) (u : ℝ) (y : ℤ) (t : ℝ) : ℝ≥0∞ :=
  ‖G y‖ₑ * (if t / 2 < |G y| then ENNReal.ofReal (6 * t ^ (u - 2)) else 0)

lemma hTerm_measurable (G : ℤ → ℝ) (u : ℝ) (y : ℤ) : Measurable (hTerm G u y) := by
  unfold hTerm
  refine measurable_const.mul (Measurable.ite ?_ ?_ measurable_const)
  · exact measurableSet_lt (measurable_id.div_const 2) measurable_const
  · fun_prop

lemma pointwise_bound (G : ℤ → ℝ) (hG : (Function.support G).Finite) {u t : ℝ} (ht : 0 < t) :
    Measure.count {a : ℤ | t < (maximalFn G a).toReal} * ENNReal.ofReal (t ^ (u - 1)) ≤
      ∑' y, hTerm G u y t := by
  refine (mul_le_mul_left (weak_pointwise G hG ht) _).trans ?_
  rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine le_of_eq (tsum_congr fun y => ?_)
  unfold hTerm
  by_cases hy : t / 2 < |G y|
  · simp only [hy, ↓reduceIte]
    have h1 : 6 * t ^ (u - 2) = 6 / t * t ^ (u - 1) := by
      rw [show u - 2 = (u - 1) - 1 by ring, Real.rpow_sub_one ht.ne']; ring
    rw [h1, ENNReal.ofReal_mul (by positivity)]; ring
  · simp [hy]

end Maximal

/-- The constant `6u·2^{u−1}/(u−1)` of the strong `(u,u)` bound, from the weak `(1,1)` bound at
height `λ/2` and the layer-cake formula; it depends only on `u`. -/
noncomputable def maximalConst (u : ℝ) : ℝ := 6 * u * 2 ^ (u - 1) / (u - 1)

open _root_.MultilinearJumps.Maximal in
/-- Strong type (u,u), `u > 1`. -/
theorem tsum_maximalFn_rpow_le (G : ℤ → ℝ) (hG : (Function.support G).Finite) {u : ℝ}
    (hu : 1 < u) :
    ∑' x, maximalFn G x ^ u ≤ ENNReal.ofReal (maximalConst u) * ∑' x, ‖G x‖ₑ ^ u := by
  have hu0 : 0 < u := by linarith
  set F : ℤ → ℝ := fun x => (maximalFn G x).toReal with hF
  have hFnn : 0 ≤ᵐ[Measure.count] F := Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg
  have hFm : AEMeasurable F Measure.count := Measurable.of_discrete.aemeasurable
  have hlay := lintegral_rpow_eq_lintegral_meas_lt_mul Measure.count hFnn hFm hu0
  have hLHS : ∑' x, maximalFn G x ^ u = ∫⁻ ω, ENNReal.ofReal (F ω ^ u) ∂Measure.count := by
    rw [lintegral_count]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hu0.le,
      ENNReal.ofReal_toReal (maximalFn_ne_top G hG x)]
  rw [hLHS, hlay]
  calc ENNReal.ofReal u * ∫⁻ t in Set.Ioi 0, Measure.count {a : ℤ | t < F a} *
        ENNReal.ofReal (t ^ (u - 1))
      ≤ ENNReal.ofReal u * ∫⁻ t in Set.Ioi (0:ℝ), ∑' y, hTerm G u y t := by
        exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi
          (fun t ht => pointwise_bound G hG ht)) _
    _ = ENNReal.ofReal u * ∑' y, ∫⁻ t in Set.Ioi (0:ℝ), hTerm G u y t := by
        rw [lintegral_tsum fun y => (hTerm_measurable G u y).aemeasurable]
    _ = ENNReal.ofReal u * ∑' y, ‖G y‖ₑ * ENNReal.ofReal (6 * (2 * |G y|) ^ (u - 1) / (u - 1)) := by
        congr 1
        refine tsum_congr fun y => ?_
        unfold hTerm
        rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_ite_Ioi hu (abs_nonneg _)]
    _ = ENNReal.ofReal (maximalConst u) * ∑' x, ‖G x‖ₑ ^ u := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => key_term hu (G y)

end MultilinearJumps

end
