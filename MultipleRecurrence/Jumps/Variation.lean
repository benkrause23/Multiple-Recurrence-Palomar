module

public import MultipleRecurrence.Defs
public import MultipleRecurrence.Jumps.Measurability
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # From the jump bound to the `L²` bound on the `r`-variation
The variation inequality `V^r(z)^r ≤ 2^r ∑_j 2^{-jr} J_{2^{-j}}(z)`, the moment bound for a
`ℕ∞`-valued function with a polynomial tail, and the resulting `L²` bound on the `r`-variation. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace Variation

/-- Chains with `k` increments above height `lam` give `k ≤ jumpCount lam z`. -/
lemma card_le_jumpCount {z : ℕ → ℂ} {lam : ℝ} {l : ℕ} {N : Fin (l + 1) → ℕ}
    (hN : StrictMono N) (hpos : ∀ j, 0 < N j) (s : Finset (Fin l))
    (hs : ∀ i ∈ s, lam < ‖z (N i.succ) - z (N i.castSucc)‖) :
    (s.card : ℕ∞) ≤ jumpCount lam z := by
  classical
  unfold jumpCount
  refine le_iSup₂_of_le s.card ?_ le_rfl
  let e := s.orderEmbOfFin rfl
  let idx : ℕ → ℕ := fun t => if h : t < s.card then (e ⟨t, h⟩ : ℕ) else 0
  let N' : ℕ → ℕ := fun n => if h : n < l + 1 then N ⟨n, h⟩ else 0
  have hN'c : ∀ i : Fin l, N' i = N i.castSucc := fun i => by
    have h := i.2.trans (Nat.lt_succ_self l)
    simp only [N', h, ↓reduceDIte]; rfl
  have hN's : ∀ i : Fin l, N' (i + 1) = N i.succ := fun i => by
    have h := Nat.succ_lt_succ i.2
    simp only [N', h, ↓reduceDIte]; rfl
  have hidx : ∀ t (h : t < s.card), idx t = (e ⟨t, h⟩ : ℕ) := fun t h => by simp [idx, h]
  refine ⟨fun t => N' (idx t), fun t => N' (idx t + 1), ?_, ?_⟩
  · intro j hj
    dsimp only
    rw [hidx j hj]
    have := hs (e ⟨j, hj⟩) (Finset.orderEmbOfFin_mem _ _ _)
    rw [hN'c, hN's]
    refine ⟨hpos _, hN (by simp [Fin.lt_def]), this⟩
  · intro j hj
    have hj' : j < s.card := by omega
    dsimp only
    rw [hidx j hj', hidx (j + 1) hj, hN's, hN'c]
    apply hN.monotone
    have : e ⟨j, hj'⟩ < e ⟨j + 1, hj⟩ := e.strictMono (by simp [Fin.lt_def])
    simp [Fin.le_def, Fin.lt_def]

private lemma ofReal_lam (j : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹) = ((2 : ℝ≥0∞) ^ j)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

/-- A single increment is controlled by the sum over heights below it. -/
lemma incr_le {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal x ^ r ≤ 2 ^ r *
      ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r * (if ((2 : ℝ) ^ j)⁻¹ < x then 1 else 0) := by
  classical
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp [ENNReal.zero_rpow_of_pos hr]
  have hex : ∃ j : ℕ, ((2 : ℝ) ^ j)⁻¹ < x := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hxpos (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨j, by simpa [one_div, inv_pow] using hj⟩
  set j0 := Nat.find hex with hj0
  have hlt : ((2 : ℝ) ^ j0)⁻¹ < x := Nat.find_spec hex
  have hle : x ≤ 2 * ((2 : ℝ) ^ j0)⁻¹ := by
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · rw [h0]; simpa using hx2
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have := Nat.find_min hex (show m < j0 by omega)
      rw [hm, pow_succ]
      rw [not_lt] at this
      have h2 : (2 : ℝ) * (((2 : ℝ) ^ m * 2))⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
        field_simp
      rw [h2]; exact this
  calc ENNReal.ofReal x ^ r ≤ (2 * ((2 : ℝ≥0∞) ^ j0)⁻¹) ^ r := by
        apply ENNReal.rpow_le_rpow _ hr.le
        calc ENNReal.ofReal x ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ j0)⁻¹) :=
            ENNReal.ofReal_le_ofReal hle
          _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num), ofReal_lam]; simp
    _ = 2 ^ r * (((2 : ℝ≥0∞) ^ j0)⁻¹ ^ r * (if ((2 : ℝ) ^ j0)⁻¹ < x then 1 else 0)) := by
        simp only [hlt, ↓reduceIte, mul_one]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    _ ≤ _ := by
        gcongr
        exact ENNReal.le_tsum (f := fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r *
          (if ((2 : ℝ) ^ j)⁻¹ < x then 1 else 0)) j0

/-- The `r`-th power sum of the increments of one chain is at most
`2^r ∑_j 2^{-jr} J_{2^{-j}}(z)`. -/
lemma chain_le {z : ℕ → ℂ} (hz : ∀ N, 1 ≤ N → ‖z N‖ ≤ 1) {r : ℝ} (hr : 0 < r) {l : ℕ}
    {N : Fin (l + 1) → ℕ} (hN : StrictMono N) (hpos : ∀ j, 0 < N j) :
    (∑ j : Fin l, ‖z (N j.succ) - z (N j.castSucc)‖ₑ ^ r) ≤
      2 ^ r * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r *
        (jumpCount ((2 : ℝ) ^ j)⁻¹ z : ℝ≥0∞) := by
  classical
  have hb : ∀ i : Fin l, ‖z (N i.succ) - z (N i.castSucc)‖ ≤ 2 := fun i => by
    calc _ ≤ ‖z (N i.succ)‖ + ‖z (N i.castSucc)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hz _ (hpos _)) (hz _ (hpos _))
      _ = 2 := by norm_num
  calc (∑ j : Fin l, ‖z (N j.succ) - z (N j.castSucc)‖ₑ ^ r)
      ≤ ∑ i : Fin l, 2 ^ r * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r *
          (if ((2 : ℝ) ^ j)⁻¹ < ‖z (N i.succ) - z (N i.castSucc)‖ then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← ofReal_norm]
        exact incr_le (norm_nonneg _) (hb i) hr
    _ = 2 ^ r * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r *
          ((Finset.univ.filter fun i : Fin l =>
            ((2 : ℝ) ^ j)⁻¹ < ‖z (N i.succ) - z (N i.castSucc)‖).card : ℝ≥0∞) := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        congr 1
        refine tsum_congr fun j => ?_
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ ≤ _ := by
        gcongr with j
        have := card_le_jumpCount (z := z) (lam := ((2 : ℝ) ^ j)⁻¹) hN hpos
          (Finset.univ.filter fun i : Fin l =>
            ((2 : ℝ) ^ j)⁻¹ < ‖z (N i.succ) - z (N i.castSucc)‖) (by simp)
        have h2 := ENat.toENNReal_le.mpr this
        simpa using h2

/-- Increment of the telescoping bound `(k+1)^q - k^q ≤ (k+1)^(q-1)`. -/
lemma rpow_succ_sub_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (k : ℕ) :
    ((k : ℝ) + 1) ^ q - (k : ℝ) ^ q ≤ ((k : ℝ) + 1) ^ (q - 1) := by
  have hm : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hle : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm]; linarith
  have h1 : ((k : ℝ) / ((k : ℝ) + 1)) ^ (1 : ℝ) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ q :=
    Real.rpow_le_rpow_of_exponent_ge' (by positivity) hle hq0.le hq1
  rw [Real.rpow_one, Real.div_rpow hk0 hm.le, le_div_iff₀ (by positivity)] at h1
  rw [Real.rpow_sub_one hm.ne']
  have h2 : ((k : ℝ) + 1) ^ q - (k : ℝ) / ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ q =
      ((k : ℝ) + 1) ^ q / ((k : ℝ) + 1) := by
    field_simp; ring
  linarith

/-- The `q`-th power of a `ℕ∞`-valued quantity is bounded by a layer-cake sum. -/
lemma rpow_le_tsum {q : ℝ} (hq0 : 0 < q) (w : ℕ∞) :
    (w : ℝ≥0∞) ^ q ≤ ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) *
      (if ((k + 1 : ℕ) : ℕ∞) ≤ w then 1 else 0) := by
  classical
  set T := ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) *
      (if ((k + 1 : ℕ) : ℕ∞) ≤ w then 1 else 0) with hT
  have key : ∀ n : ℕ, (n : ℕ∞) ≤ w → ENNReal.ofReal ((n : ℝ) ^ q) ≤ T := by
    intro n hn
    have hsum : ∑ k ∈ Finset.range n, ENNReal.ofReal (((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) =
        ENNReal.ofReal ((n : ℝ) ^ q) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        have := Finset.sum_range_sub (fun k : ℕ => ((k : ℝ)) ^ q) n
        simpa [Real.zero_rpow hq0.ne'] using this
      · intro k _
        rw [sub_nonneg]
        exact Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) hq0.le
    rw [← hsum]
    refine (Finset.sum_le_sum fun k hk => ?_).trans (ENNReal.sum_le_tsum (Finset.range n))
    have hk' : ((k + 1 : ℕ) : ℕ∞) ≤ w := (Nat.cast_le.mpr (Finset.mem_range.mp hk)).trans hn
    simp only [hk', ↓reduceIte, mul_one]
    exact le_rfl
  induction w using ENat.recTopCoe with
  | coe n =>
    have := key n le_rfl
    rwa [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg
      (Nat.cast_nonneg n) hq0.le]
  | top =>
    rw [ENat.toENNReal_top, ENNReal.top_rpow_of_pos hq0]
    refine top_le_iff.mpr (ENNReal.eq_top_of_forall_nnreal_le fun t => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge ((t : ℝ) ^ q⁻¹)
    refine le_trans ?_ (key n le_top)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    calc (t : ℝ) = ((t : ℝ) ^ q⁻¹) ^ q := (Real.rpow_inv_rpow t.2 hq0.ne').symm
      _ ≤ (n : ℝ) ^ q := Real.rpow_le_rpow (by positivity) hn hq0.le

end Variation

/-- Graph node `main#variation-inequality`. -/
theorem rVariation_rpow_le {z : ℕ → ℂ} (hz : ∀ N, 1 ≤ N → ‖z N‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    rVariation r z ^ r ≤
      2 ^ r * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r * (jumpCount ((2 : ℝ) ^ j)⁻¹ z : ℝ≥0∞) := by
  set R : ℝ≥0∞ := 2 ^ r * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r *
    (jumpCount ((2 : ℝ) ^ j)⁻¹ z : ℝ≥0∞) with hR
  have h1 : rVariation r z ≤ R ^ (1 / r) := by
    unfold rVariation
    refine iSup_le fun l => iSup_le fun N => iSup_le fun hN => iSup_le fun hpos => ?_
    exact ENNReal.rpow_le_rpow (Variation.chain_le hz hr hN hpos) (by positivity)
  calc rVariation r z ^ r ≤ (R ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow h1 hr.le
    _ = R := by
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]

/-- The constant in the moment bound: `∑_{k ≥ 1} k^(q-1-c)`, a finite real number when
`q < c` (`Variation.summable_moment`), which is the only case in which it is used. For `q ≥ c`
the series diverges and `tsum` gives the junk value `0`. -/
noncomputable def jumpMomentConst (c q : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (q - 1 - c)

namespace Variation

lemma summable_moment {c q : ℝ} (hqc : q < c) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ (q - 1 - c) := by
  have := (Real.summable_nat_rpow (p := q - 1 - c)).mpr (by linarith)
  simpa using (summable_nat_add_iff 1).mpr this

end Variation

/-- Graph node `main#jump-moment`, in abstract form (layer cake). -/
theorem lintegral_rpow_le_of_tail {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {w : X → ℕ∞} (hw : Measurable w) {B c q : ℝ} (hq : 0 < q) (hqc : q < c) (hc1 : c ≤ 1)
    (htail : ∀ k : ℕ, 1 ≤ k → μ {y | (k : ℕ∞) ≤ w y} ≤ ENNReal.ofReal (B * (k : ℝ) ^ (-c))) :
    ∫⁻ y, (w y : ℝ≥0∞) ^ q ∂μ ≤ ENNReal.ofReal (jumpMomentConst c q * B) := by
  classical
  have hq1 : q ≤ 1 := by linarith
  have hset : ∀ k : ℕ, MeasurableSet {y | ((k + 1 : ℕ) : ℕ∞) ≤ w y} := fun k =>
    hw (MeasurableSet.of_discrete : MeasurableSet {n : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ n})
  have h1 : ∫⁻ y, (w y : ℝ≥0∞) ^ q ∂μ ≤
      ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) *
        μ {y | ((k + 1 : ℕ) : ℕ∞) ≤ w y} := by
    calc ∫⁻ y, (w y : ℝ≥0∞) ^ q ∂μ
        ≤ ∫⁻ y, ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) *
            ({y | ((k + 1 : ℕ) : ℕ∞) ≤ w y}.indicator 1 y) ∂μ := by
          refine lintegral_mono fun y => ?_
          refine (Variation.rpow_le_tsum hq (w y)).trans (le_of_eq ?_)
          refine tsum_congr fun k => ?_
          simp [Set.indicator_apply]
      _ = ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) *
            μ {y | ((k + 1 : ℕ) : ℕ∞) ≤ w y} := by
          rw [lintegral_tsum fun k =>
            ((measurable_one.indicator (hset k)).const_mul _).aemeasurable]
          refine tsum_congr fun k => ?_
          rw [lintegral_const_mul _ (measurable_one.indicator (hset k)),
            lintegral_indicator_one (hset k)]
  refine h1.trans ?_
  rcases le_or_gt B 0 with hB | hB
  · have : ∀ k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) *
        μ {y | ((k + 1 : ℕ) : ℕ∞) ≤ w y} = 0 := by
      intro k
      have h := htail (k + 1) (by omega)
      have hz : ENNReal.ofReal (B * ((k + 1 : ℕ) : ℝ) ^ (-c)) = 0 := by
        rw [ENNReal.ofReal_eq_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hB (by positivity)
      rw [hz, nonpos_iff_eq_zero] at h
      rw [h, mul_zero]
    simp only [this, tsum_zero, zero_le]
  · have hsum := Variation.summable_moment hqc
    calc ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) *
          μ {y | ((k + 1 : ℕ) : ℕ∞) ≤ w y}
        ≤ ∑' k : ℕ, ENNReal.ofReal (B * ((k : ℝ) + 1) ^ (q - 1 - c)) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          have hm : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h := htail (k + 1) (by omega)
          rw [show (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 by push_cast; ring] at h
          calc ENNReal.ofReal (((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) *
                μ {y | ((k + 1 : ℕ) : ℕ∞) ≤ w y}
              ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ (q - 1)) *
                ENNReal.ofReal (B * ((k : ℝ) + 1) ^ (-c)) := by
                gcongr
                exact Variation.rpow_succ_sub_le hq hq1 k
            _ = ENNReal.ofReal (B * ((k : ℝ) + 1) ^ (q - 1 - c)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have : q - 1 - c = (q - 1) + (-c) := by ring
                rw [this, Real.rpow_add hm]
                ring
      _ = ENNReal.ofReal (∑' k : ℕ, B * ((k : ℝ) + 1) ^ (q - 1 - c)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.mul_left B)]
      _ = ENNReal.ofReal (jumpMomentConst c q * B) := by
          rw [tsum_mul_left, jumpMomentConst, mul_comm]

namespace Variation

lemma tsum_rpow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (f : ℕ → ℝ≥0∞) :
    (∑' j, f j) ^ q ≤ ∑' j, f j ^ q := by
  have hfin : ∀ s : Finset ℕ, (∑ j ∈ s, f j) ^ q ≤ ∑ j ∈ s, f j ^ q := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hq0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1).trans (by gcongr)
  have h2 : ∑' j, f j ≤ (∑' j, f j ^ q) ^ (1 / q) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    calc ∑ j ∈ s, f j = ((∑ j ∈ s, f j) ^ q) ^ (1 / q) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow ((hfin s).trans (ENNReal.sum_le_tsum s))
          (by positivity)
  calc (∑' j, f j) ^ q ≤ ((∑' j, f j ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow h2 hq0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

lemma pointwise_le {r q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hrq : r * q = 2)
    {V : ℝ≥0∞} {J : ℕ → ℝ≥0∞}
    (hV : V ^ r ≤ 2 ^ r * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r * J j) :
    V ^ (2 : ℝ) ≤ 4 * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ (2 : ℝ) * J j ^ q := by
  calc V ^ (2 : ℝ) = (V ^ r) ^ q := by rw [← ENNReal.rpow_mul, hrq]
    _ ≤ (2 ^ r * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r * J j) ^ q :=
        ENNReal.rpow_le_rpow hV hq0.le
    _ = 4 * (∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ r * J j) ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, hrq]
        norm_num
    _ ≤ 4 * ∑' j : ℕ, (((2 : ℝ≥0∞) ^ j)⁻¹ ^ r * J j) ^ q := by
        gcongr
        exact tsum_rpow_le hq0 hq1 _
    _ = _ := by
        congr 1
        refine tsum_congr fun j => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, hrq]

end Variation

/-- A constant depending only on `C`, `c` and `r`. -/
noncomputable def variationConst (C c r : ℝ) : ℝ :=
  Real.sqrt (8 * (jumpMomentConst c (2 / r) * max C 0))

lemma jumpMomentConst_nonneg (c q : ℝ) : 0 ≤ jumpMomentConst c q :=
  tsum_nonneg fun k => by positivity

namespace Variation

/-- The integrated form of the variation bound: `∫ V^r(z)² ≤ 8 · M · max C 0`. -/
theorem lintegral_rVariation_sq_le {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {z : X → ℕ → ℂ} (hz : ∀ y N, 1 ≤ N → ‖z y N‖ ≤ 1)
    (hmeas : ∀ lam : ℝ, Measurable fun y ↦ jumpCount lam (z y))
    {C c r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 2 / c < r)
    (hjump : ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
      μ {y | (k : ℕ∞) ≤ jumpCount lam (z y)} ≤ ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) :
    ∫⁻ y, (rVariation r (z y)) ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (8 * (jumpMomentConst c (2 / r) * max C 0)) := by
  have hr0 : 0 < r := lt_trans (by positivity) hr
  set q : ℝ := 2 / r with hq
  have hq0 : 0 < q := by positivity
  have hrq : r * q = 2 := by rw [hq]; field_simp
  have hqc : q < c := by
    rw [hq, div_lt_iff₀ hr0]
    rw [div_lt_iff₀ hc] at hr
    linarith
  have hq1 : q ≤ 1 := hqc.le.trans hc1
  set M := jumpMomentConst c q with hM
  have hM0 : 0 ≤ M := jumpMomentConst_nonneg c q
  set t : ℝ := M * max C 0 with ht
  have ht0 : 0 ≤ t := mul_nonneg hM0 (le_max_right _ _)
  -- moment bound for each height
  have hmom : ∀ j : ℕ, ∫⁻ y, (jumpCount ((2 : ℝ) ^ j)⁻¹ (z y) : ℝ≥0∞) ^ q ∂μ ≤
      ENNReal.ofReal (M * (C * (((2 : ℝ) ^ j)⁻¹)⁻¹)) := by
    intro j
    have hlam : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
    have hlam2 : ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      calc ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
        _ ≤ 2 := by norm_num
    exact lintegral_rpow_le_of_tail μ (hmeas _) hq0 hqc hc1
      (fun k hk => hjump _ k hlam hlam2 hk)
  have hterm : ∀ j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ (2 : ℝ) *
      ENNReal.ofReal (M * (C * (((2 : ℝ) ^ j)⁻¹)⁻¹)) ≤ ENNReal.ofReal (t * (1 / 2) ^ j) := by
    intro j
    have h2 : ((2 : ℝ≥0∞) ^ j)⁻¹ ^ (2 : ℝ) = ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ 2) := by
      rw [← ofReal_lam, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      norm_cast
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h3 : (((2 : ℝ) ^ j)⁻¹) ^ 2 * (2 : ℝ) ^ j = (1 / 2) ^ j := by
      have h5 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
      have h6 : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp
      linarith
    have h4 : (((2 : ℝ) ^ j)⁻¹) ^ 2 * (M * (C * (((2 : ℝ) ^ j)⁻¹)⁻¹)) = M * C * (1 / 2) ^ j := by
      rw [← h3, inv_inv]; ring
    rw [h4, ht]
    have : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    have : M * C ≤ M * max C 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hM0
    nlinarith
  calc ∫⁻ y, (rVariation r (z y)) ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ y, 4 * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ (2 : ℝ) *
          (jumpCount ((2 : ℝ) ^ j)⁻¹ (z y) : ℝ≥0∞) ^ q ∂μ := by
        refine lintegral_mono fun y => ?_
        exact pointwise_le hq0 hq1 hrq (rVariation_rpow_le (hz y) hr0)
    _ = 4 * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ ^ (2 : ℝ) *
          ∫⁻ y, (jumpCount ((2 : ℝ) ^ j)⁻¹ (z y) : ℝ≥0∞) ^ q ∂μ := by
        have hm : ∀ j : ℕ, Measurable fun y =>
            (jumpCount ((2 : ℝ) ^ j)⁻¹ (z y) : ℝ≥0∞) ^ q := fun j =>
          (Measurable.of_discrete (f := fun n : ℕ∞ => (n : ℝ≥0∞) ^ q)).comp (hmeas _)
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_tsum fun j => ((hm j).const_mul _).aemeasurable]
        congr 1
        refine tsum_congr fun j => ?_
        rw [lintegral_const_mul _ (hm j)]
    _ ≤ 4 * ∑' j : ℕ, ENNReal.ofReal (t * (1 / 2) ^ j) := by
        gcongr with j
        exact (mul_le_mul_right (hmom j) _).trans (hterm j)
    _ = ENNReal.ofReal (8 * t) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ht0 (by positivity))
          (summable_geometric_two.mul_left t), tsum_mul_left, tsum_geometric_two,
          show 8 * t = 4 * (t * 2) by ring, ENNReal.ofReal_mul (p := 4) (by norm_num),
          ENNReal.ofReal_ofNat]

/-- Under the extra hypothesis that the variation is a.e. strongly measurable, the `L²` bound
follows. Without it, `eLpNorm` is `⊤` by Mathlib's convention. -/
theorem eLpNorm_rVariation_le {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {z : X → ℕ → ℂ} (hz : ∀ y N, 1 ≤ N → ‖z y N‖ ≤ 1)
    (hmeas : ∀ lam : ℝ, Measurable fun y ↦ jumpCount lam (z y))
    {C c r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 2 / c < r)
    (hjump : ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
      μ {y | (k : ℕ∞) ≤ jumpCount lam (z y)} ≤ ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c)))
    (hV : AEStronglyMeasurable (fun y ↦ rVariation r (z y)) μ) :
    eLpNorm (fun y ↦ rVariation r (z y)) 2 μ ≤ ENNReal.ofReal (variationConst C c r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hV]
  have h := lintegral_rVariation_sq_le μ hz hmeas hc hc1 hr hjump
  simp only [enorm_eq_self, ENNReal.toReal_ofNat]
  calc (∫⁻ y, rVariation r (z y) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (8 * (jumpMomentConst c (2 / r) * max C 0))) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal (variationConst C c r) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by
          have := jumpMomentConst_nonneg c (2 / r)
          positivity) (by norm_num), variationConst, Real.sqrt_eq_rpow]

end Variation

/-- Graph node `main#variation-integration`: the jump bound at heights `2^{-j}` gives the `L²`
bound on the `r`-variation for `r > 2/c`. The coordinates `y ↦ z y N` are assumed measurable
(a formalization obligation, met by the multilinear averages): without some measurability,
`eLpNorm` of a non-measurable function is `⊤` by Mathlib's convention, and the bound fails.
Measurability of the jump counts alone is insufficient. -/
theorem eLpNorm_rVariation_le_of_jump_bound {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {z : X → ℕ → ℂ} (hz : ∀ y N, 1 ≤ N → ‖z y N‖ ≤ 1)
    (hmeas : ∀ N, Measurable fun y ↦ z y N)
    {C c r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 2 / c < r)
    (hjump : ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
      μ {y | (k : ℕ∞) ≤ jumpCount lam (z y)} ≤ ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) :
    eLpNorm (fun y ↦ rVariation r (z y)) 2 μ ≤ ENNReal.ofReal (variationConst C c r) :=
  Variation.eLpNorm_rVariation_le μ hz (fun lam ↦ measurable_jumpCount hmeas lam) hc hc1 hr
    hjump (measurable_rVariation hmeas r).aestronglyMeasurable

end MultilinearJumps

end
