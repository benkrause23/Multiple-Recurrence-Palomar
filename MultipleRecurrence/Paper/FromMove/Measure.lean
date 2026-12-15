module

public import MultipleRecurrence.Paper.FromMove.Defs
public import MultipleRecurrence.Paper.FromMove.MeasureCore
public import MultipleRecurrence.Paper.Basic
public import MultipleRecurrence.Defs
public import MultipleRecurrence.Jumps.Measurability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The measure-theoretic half of Theorem 1.1 from Proposition 2.2

Source lines 158–186. The deterministic counting facts are hypotheses `hret` and `hcount`;
`hmove` is Proposition 2.2. We prove the real-input jump inequality for invertible `T`
(integer powers) and, for positive slopes, for any measure-preserving map (iterates). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

variable {m : ℕ}

namespace FromMoveMeasure

open Classical in
/-- Retention lower bound (hypothesis `hret`). -/
def RetLower (b : Fin m → ℤ) : Prop :=
  ∀ {K R u v : ℕ}, 16 * Paper.bStar b * R ≤ 2 ^ K → 1 ≤ u → u < v → v ≤ R →
    (3 / 4 : ℝ) * 2 ^ K ≤
      (((Finset.Icc 1 (2 ^ K : ℤ)).filter fun x ↦ Paper.Retained b x (u, v)).card : ℝ)

/-- The conclusion of Proposition 2.2 with `C₀ = 32 b_*` and exponent `C`. -/
def MoveConcl (b : Fin m → ℤ) (C : ℝ) : Prop :=
  ∀ P : Finset ℤ, Paper.IsDyadicRoot P →
    ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ P, |v i y| ≤ 1) →
    ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b (32 * (Paper.bStar b : ℝ)) P) →
    Paper.SiteCondition P L → Paper.HostsOrdered L →
    ∀ η : ℝ, 0 < η → η < 1 / 2 →
    ∃ fates : List Paper.Fate, fates.length = L.length ∧
      (∀ p ∈ L.zip fates, p.2.IsAllowed b (32 * (Paper.bStar b : ℝ)) P p.1) ∧
      Paper.totalCost b v L fates ≤ η * P.card ∧
      Paper.HostsOrdered (Paper.applyFates b L fates) ∧
      (∑ I ∈ Paper.occupiedHosts (Paper.applyFates b L fates), (I.card : ℝ)) ≤
        (2 + η⁻¹) ^ C * P.card

open Classical in
/-- The conclusion of the counting hypothesis `hcount`, for the exponent `C`. -/
def CountConcl (b : Fin m → ℤ) (C : ℝ) : Prop :=
  ∀ {K R k : ℕ}, 16 * Paper.bStar b * R ≤ 2 ^ K → 1 ≤ k → ∀ {lam η : ℝ},
    0 < lam → lam ≤ 2 → 0 < η → η < 1 / 2 →
    ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ Finset.Icc 1 (2 ^ K : ℤ), |v i y| ≤ 1) →
    ∀ S : Finset ℤ, S ⊆ Finset.Icc 1 (2 ^ K : ℤ) → ∀ p : ℤ → Fin k → ℕ × ℕ,
    (∀ x ∈ S, ∀ j, 1 ≤ (p x j).1 ∧ (p x j).1 < (p x j).2 ∧ (p x j).2 ≤ R) →
    (∀ x ∈ S, ∀ j j' : Fin k, j < j' → (p x j).2 ≤ (p x j').1) →
    (∀ x ∈ S, ∀ j, Paper.Retained b x (p x j) →
      lam < |Paper.intAverage b v (p x j).2 x - Paper.intAverage b v (p x j).1 x|) →
    (((S ×ˢ (Finset.univ : Finset (Fin k))).filter
        fun xj ↦ Paper.Retained b xj.1 (p xj.1 xj.2)).card : ℝ) ≤
      8 * k * η * 2 ^ K / lam +
        (3 + 4 * lam⁻¹ * Real.log (32 * Paper.bStar b)) * (2 + η⁻¹) ^ C * 2 ^ K

lemma moveConcl_mono {b : Fin m → ℤ} {C C' : ℝ} (h : MoveConcl b C) (hCC : C ≤ C') :
    MoveConcl b C' := by
  intro P hP v hv L hL hS hH η hη0 hη1
  obtain ⟨fates, h1, h2, h3, h4, h5⟩ := h P hP v hv L hL hS hH η hη0 hη1
  refine ⟨fates, h1, h2, h3, h4, h5.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Real.rpow_le_rpow_of_exponent_le ?_ hCC
  have : 0 < η⁻¹ := inv_pos.2 hη0
  linarith

/-- The final constant. -/
noncomputable def finalC (b : Fin m → ℤ) (C : ℝ) : ℝ :=
  (4 / 3) * (2 + (6 + 4 * Real.log (32 * Paper.bStar b)) * (6 : ℝ) ^ C)

section witness

variable {X : Type u}

/-- A list of `k` pairs of lengths is valid for bound `R`. -/
def Valid (k R : ℕ) (w : Fin k → ℕ × ℕ) : Prop :=
  (∀ j, 1 ≤ (w j).1 ∧ (w j).1 < (w j).2 ∧ (w j).2 ≤ R) ∧
    ∀ j j' : Fin k, j < j' → (w j).2 ≤ (w j').1

/-- The points where the list `w` witnesses `k` jumps of height `lam`. -/
def good (Z : ℕ → X → ℂ) (lam : ℝ) (k R : ℕ) (w : Fin k → ℕ × ℕ) : Set X :=
  {y | Valid k R w ∧ ∀ j, lam < ‖Z (w j).2 y - Z (w j).1 y‖}

/-- The set `D_R` of points with `k` jumps of height `lam` with lengths at most `R`. -/
def witSet (Z : ℕ → X → ℂ) (lam : ℝ) (k R : ℕ) : Set X :=
  ⋃ w, good Z lam k R w

lemma good_measurable [MeasurableSpace X] {Z : ℕ → X → ℂ} (hZ : ∀ N, Measurable (Z N))
    (lam : ℝ) (k R : ℕ)
    (w : Fin k → ℕ × ℕ) : MeasurableSet (good Z lam k R w) := by
  by_cases h : Valid k R w
  · have : good Z lam k R w = ⋂ j, {y | lam < ‖Z (w j).2 y - Z (w j).1 y‖} := by
      ext y
      simp [good, h]
    rw [this]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const (((hZ _).sub (hZ _)).norm)
  · have : good Z lam k R w = ∅ := by
      ext y
      simp [good, h]
    rw [this]
    exact MeasurableSet.empty

lemma witSet_measurable [MeasurableSpace X] {Z : ℕ → X → ℂ} (hZ : ∀ N, Measurable (Z N))
    (lam : ℝ) (k R : ℕ) :
    MeasurableSet (witSet Z lam k R) :=
  MeasurableSet.iUnion fun w ↦ good_measurable hZ lam k R w

lemma witSet_mono (Z : ℕ → X → ℂ) (lam : ℝ) (k : ℕ) : Monotone (witSet Z lam k) := by
  intro R R' hRR y hy
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hy
  refine Set.mem_iUnion.2 ⟨w, ?_, hw.2⟩
  refine ⟨fun j ↦ ⟨(hw.1.1 j).1, (hw.1.1 j).2.1, (hw.1.1 j).2.2.trans hRR⟩, hw.1.2⟩

lemma chain_le {k : ℕ} {u v : ℕ → ℕ} (hlt : ∀ j < k, u j < v j)
    (hc : ∀ j, j + 1 < k → v j ≤ u (j + 1)) :
    ∀ j j', j < j' → j' < k → v j ≤ u j' := by
  intro j j' hjj hj'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjj
  clear hjj
  induction d with
  | zero => exact hc j (by omega)
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := hlt (j + d + 1) (by omega)
    have h3 := hc (j + d + 1) (by omega)
    have : j + (d + 1) + 1 = j + d + 1 + 1 := by omega
    rw [this]
    omega

/-- A jump count at least `k ≥ 1` yields a witnessing family of `k` jumps. -/
lemma exists_witness {z : ℕ → ℂ} {lam : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h : (k : ℕ∞) ≤ jumpCount lam z) :
    ∃ u v : ℕ → ℕ, (∀ j < k, 0 < u j ∧ u j < v j ∧ lam < ‖z (v j) - z (u j)‖) ∧
      ∀ j, j + 1 < k → v j ≤ u (j + 1) := by
  by_contra hcon
  have hle : jumpCount lam z ≤ ((k - 1 : ℕ) : ℕ∞) := by
    unfold jumpCount
    refine iSup_le fun k' ↦ iSup_le fun hk' ↦ ?_
    obtain ⟨u, v, h1, h2⟩ := hk'
    have : k' < k := by
      by_contra hge
      exact hcon ⟨u, v, fun j hj ↦ h1 j (by omega), fun j hj ↦ h2 j (by omega)⟩
    exact_mod_cast (by omega : k' ≤ k - 1)
  have := h.trans hle
  have h2 : k ≤ k - 1 := by exact_mod_cast this
  omega

lemma mem_witSet {Z : ℕ → X → ℂ} {lam : ℝ} {k : ℕ} (hk : 1 ≤ k) {y : X}
    (h : (k : ℕ∞) ≤ jumpCount lam (fun N ↦ Z N y)) : ∃ R, y ∈ witSet Z lam k R := by
  obtain ⟨u, v, h1, h2⟩ := exists_witness hk h
  refine ⟨(Finset.range k).sup v, ?_⟩
  have hc := chain_le (fun j hj ↦ (h1 j hj).2.1) h2
  refine Set.mem_iUnion.2 ⟨fun j ↦ (u j, v j), ?_, ?_⟩
  · refine ⟨fun j ↦ ⟨(h1 j j.2).1, (h1 j j.2).2.1, ?_⟩, fun j j' hjj ↦ hc j j' hjj j'.2⟩
    exact Finset.le_sup (f := v) (Finset.mem_range.2 j.2)
  · exact fun j ↦ (h1 j j.2).2.2

lemma arith_final {a q lam L M k H Pw : ℝ} (hlam : 0 < lam) (hlam2 : lam ≤ 2) (hL : 0 ≤ L)
    (hk : 0 < k) (hH : 0 < H) (hPw0 : 0 ≤ Pw) (hPw : Pw ≤ M * k * q)
    (h : 3 / 4 * k * H * a ≤ 8 * k * (q / 4) * H / lam + (3 + 4 * lam⁻¹ * L) * Pw * H) :
    a ≤ (4 / 3) * (2 + (6 + 4 * L) * M) * lam⁻¹ * q := by
  have hi : (2 : ℝ)⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam hlam2
  have hi0 : 0 < lam⁻¹ := inv_pos.2 hlam
  have hB : 3 + 4 * lam⁻¹ * L ≤ (6 + 4 * L) * lam⁻¹ := by nlinarith
  have hB0 : 0 ≤ 3 + 4 * lam⁻¹ * L := by positivity
  have h1 : (3 + 4 * lam⁻¹ * L) * Pw ≤ ((6 + 4 * L) * lam⁻¹) * (M * k * q) :=
    mul_le_mul hB hPw hPw0 (by positivity)
  have h2 : (3 + 4 * lam⁻¹ * L) * Pw * H ≤ ((6 + 4 * L) * lam⁻¹) * (M * k * q) * H :=
    mul_le_mul_of_nonneg_right h1 hH.le
  have h3 : k * H * (3 / 4 * a) ≤ k * H * (2 * q * lam⁻¹ + (6 + 4 * L) * lam⁻¹ * M * q) := by
    have e : 8 * k * (q / 4) * H / lam + ((6 + 4 * L) * lam⁻¹) * (M * k * q) * H =
        k * H * (2 * q * lam⁻¹ + (6 + 4 * L) * lam⁻¹ * M * q) := by
      rw [div_eq_mul_inv]; ring
    nlinarith
  have h4 := le_of_mul_le_mul_left h3 (by positivity)
  nlinarith

open Classical in
/-- The bound for the measure of `D_R`, from the counting hypotheses. -/
lemma witSet_bound (b : Fin m → ℤ) (hb1 : 1 ≤ Paper.bStar b) (hret : RetLower b) {C : ℝ}
    (hC : 0 ≤ C) (hcnt : CountConcl b C)
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (φ : ℤ → X → X) (hφ : ∀ x, 1 ≤ x → MeasurePreserving (φ x) μ μ)
    (Z : ℕ → X → ℂ) (hZ : ∀ N, Measurable (Z N)) (f : Fin m → X → ℂ)
    (hf1 : ∀ i y, ‖f i y‖ ≤ 1)
    (hrel : ∀ y x N, 1 ≤ x →
      Z N (φ x y) = ((Paper.intAverage b (fun i t ↦ (f i (φ t y)).re) N x : ℝ) : ℂ))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) {k : ℕ} (hk : 1 ≤ k) (R : ℕ) :
    μ (witSet Z lam k R) ≤
      ENNReal.ofReal (finalC b C * lam⁻¹ * (k : ℝ) ^ (-(1 / (C + 1)))) := by
  obtain ⟨s, e, t, ht, hse, hs⟩ := exists_selection (good Z lam k R)
    (good_measurable hZ lam k R)
  set D := witSet Z lam k R with hDdef
  have hD : MeasurableSet D := witSet_measurable hZ lam k R
  have hgood : ∀ z ∈ D, Valid k R (s z) ∧ ∀ j, lam < ‖Z (s z j).2 z - Z (s z j).1 z‖ :=
    fun z hz ↦ hs z (Set.mem_iUnion.1 hz)
  have hpj : ∀ j, Measurable fun z ↦ s z j := by
    intro j
    have : (fun z ↦ s z j) = (fun n ↦ e n j) ∘ t := by funext z; simp [hse]
    rw [this]
    exact (measurable_from_nat (f := fun n ↦ e n j)).comp ht
  set K := Nat.clog 2 (16 * Paper.bStar b * R) with hKdef
  have hK : 16 * Paper.bStar b * R ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set c : ℝ := 1 / (C + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  set q : ℝ := (k : ℝ) ^ (-c) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hkpos _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)
  set η : ℝ := q / 4 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 2 := by rw [hη]; linarith
  set Bd : ℝ := 8 * k * η * 2 ^ K / lam +
    (3 + 4 * lam⁻¹ * Real.log (32 * Paper.bStar b)) * (2 + η⁻¹) ^ C * 2 ^ K with hBd
  have hup : ∀ y, ((((((Finset.Icc (1 : ℤ) (2 ^ K : ℤ)).filter fun x ↦ φ x y ∈ D) ×ˢ
        (Finset.univ : Finset (Fin k))).filter
          fun xj ↦ Paper.Retained b xj.1 (s (φ xj.1 y) xj.2)).card : ℕ) : ℝ) ≤ Bd := by
    intro y
    refine hcnt hK hk hlam0 hlam2 hη0 hη1 (fun i t ↦ (f i (φ t y)).re) ?_
      ((Finset.Icc (1 : ℤ) (2 ^ K : ℤ)).filter fun x ↦ φ x y ∈ D) (Finset.filter_subset _ _)
      (fun x j ↦ s (φ x y) j) ?_ ?_ ?_
    · intro i t _
      exact (Complex.abs_re_le_norm _).trans (hf1 _ _)
    · intro x hx j
      rw [Finset.mem_filter] at hx
      exact (hgood _ hx.2).1.1 j
    · intro x hx j j' hjj
      rw [Finset.mem_filter] at hx
      exact (hgood _ hx.2).1.2 j j' hjj
    · intro x hx j _
      rw [Finset.mem_filter] at hx
      have h1x : 1 ≤ x := (Finset.mem_Icc.1 hx.1).1
      have := (hgood _ hx.2).2 j
      rw [hrel y x _ h1x, hrel y x _ h1x, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at this
      exact this
  have hmain := transfer φ (Finset.Icc (1 : ℤ) (2 ^ K : ℤ)) ((2 : ℝ) ^ K) (by positivity) k
    (fun x hx ↦ hφ x (Finset.mem_Icc.1 hx).1) D hD (fun z j ↦ s z j) hpj (Paper.Retained b)
    (fun z hz j ↦ by
      have hv := (hgood z hz).1.1 j
      have := hret hK hv.1 hv.2.1 hv.2.2
      simpa using this) Bd hup
  have hPw : (2 + η⁻¹) ^ C ≤ (6 : ℝ) ^ C * k * q := by
    have h1 : 2 + η⁻¹ ≤ 6 * q⁻¹ := by
      have : η⁻¹ = 4 * q⁻¹ := by rw [hη]; field_simp
      have h1' : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).2 hq1
      rw [this]; linarith
    have h2 : q⁻¹ = (k : ℝ) ^ c := by
      rw [hq, Real.rpow_neg hkpos.le, inv_inv]
    calc (2 + η⁻¹) ^ C ≤ (6 * q⁻¹) ^ C :=
          Real.rpow_le_rpow (by positivity) h1 hC
      _ = (6 : ℝ) ^ C * ((k : ℝ) * q) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), h2, ← Real.rpow_mul hkpos.le]
          have : c * C = 1 + -c := by rw [hc]; field_simp; ring
          rw [this, Real.rpow_add hkpos, Real.rpow_one]
      _ = _ := by ring
  have hfin := arith_final (a := (μ D).toReal) (q := q) (lam := lam)
    (L := Real.log (32 * Paper.bStar b)) (M := (6 : ℝ) ^ C) (k := k) (H := (2 : ℝ) ^ K)
    (Pw := (2 + η⁻¹) ^ C) hlam0 hlam2
    (Real.log_nonneg (by
      have : (1 : ℝ) ≤ Paper.bStar b := by exact_mod_cast hb1
      linarith)) hkpos (by positivity) (by positivity) hPw (by simpa [Bd] using hmain)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ D)]
  refine ENNReal.ofReal_le_ofReal ?_
  convert hfin using 1
  unfold finalC
  ring

/-- The jump bound for a family of maps `φ x = T^x` and the averages `Z`. -/
lemma core_bound (b : Fin m → ℤ) (hb1 : 1 ≤ Paper.bStar b) (hret : RetLower b) {C : ℝ}
    (hC : 0 ≤ C) (hcnt : CountConcl b C)
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (φ : ℤ → X → X) (hφ : ∀ x, 1 ≤ x → MeasurePreserving (φ x) μ μ)
    (Z : ℕ → X → ℂ) (hZ : ∀ N, Measurable (Z N)) (f : Fin m → X → ℂ)
    (hf1 : ∀ i y, ‖f i y‖ ≤ 1)
    (hrel : ∀ y x N, 1 ≤ x →
      Z N (φ x y) = ((Paper.intAverage b (fun i t ↦ (f i (φ t y)).re) N x : ℝ) : ℂ))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) {k : ℕ} (hk : 1 ≤ k) :
    μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ Z N y)} ≤
      ENNReal.ofReal (finalC b C * lam⁻¹ * (k : ℝ) ^ (-(1 / (C + 1)))) := by
  have hsub : {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ Z N y)} ⊆ ⋃ R, witSet Z lam k R := by
    intro y hy
    obtain ⟨R, hR⟩ := mem_witSet hk hy
    exact Set.mem_iUnion.2 ⟨R, hR⟩
  calc μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ Z N y)} ≤ μ (⋃ R, witSet Z lam k R) :=
        measure_mono hsub
    _ = ⨆ R, μ (witSet Z lam k R) := (witSet_mono Z lam k).measure_iUnion
    _ ≤ _ := iSup_le fun R ↦
        witSet_bound b hb1 hret hC hcnt μ φ hφ Z hZ f hf1 hrel hlam0 hlam2 hk R

end witness

section relations

variable {X : Type u} [MeasurableSpace X]

omit [MeasurableSpace X] in
lemma re_cast {f : Fin m → X → ℂ} (hf0 : ∀ i y, (f i y).im = 0) (i : Fin m) (w : X) :
    (((f i w).re : ℝ) : ℂ) = f i w :=
  Complex.ext (by simp) (by simp [hf0 i w])

lemma rel_equiv (T : X ≃ᵐ X) (b : Fin m → ℤ) (f : Fin m → X → ℂ)
    (hf0 : ∀ i y, (f i y).im = 0) (y : X) (x : ℤ) (N : ℕ) :
    multilinearAverage T b f N ((T.toEquiv ^ x) y) =
      ((Paper.intAverage b (fun i t ↦ (f i ((T.toEquiv ^ t) y)).re) N x : ℝ) : ℂ) := by
  unfold multilinearAverage Paper.intAverage
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [re_cast hf0]
  congr 1
  rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]

omit [MeasurableSpace X] in
lemma rel_iter (T : X → X) (b : Fin m → ℤ) (hb : ∀ i, 0 < b i) (f : Fin m → X → ℂ)
    (hf0 : ∀ i y, (f i y).im = 0) (y : X) (x : ℤ) (hx : 0 ≤ x) (N : ℕ) :
    multilinearAverageIter T b f N (T^[x.toNat] y) =
      ((Paper.intAverage b (fun i t ↦ (f i (T^[t.toNat] y)).re) N x : ℝ) : ℂ) := by
  unfold multilinearAverageIter Paper.intAverage
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [re_cast hf0]
  congr 1
  rw [← Function.iterate_add_apply]
  have hpos : 0 ≤ b i * (n : ℤ) := mul_nonneg (hb i).le (Nat.cast_nonneg n)
  have : (b i * (n : ℤ)).toNat + x.toNat = (x + b i * n).toNat := by
    generalize b i * (n : ℤ) = t at *
    omega
  rw [this]

lemma mp_zpow {μ : Measure X} {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (x : ℤ)
    (hx : 1 ≤ x) : MeasurePreserving (⇑(T.toEquiv ^ x)) μ μ := by
  lift x to ℕ using (by omega)
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  exact hT.iterate x

end relations

end FromMoveMeasure

open FromMoveMeasure

open Classical in
theorem real_jump_bound_of_count (hm : 2 ≤ m) (b : Fin m → ℤ) (hb : Function.Injective b)
    (hb0 : ∀ i, b i ≠ 0)
    (hmove : ∀ C₀ : ℝ, 8 * (Paper.bStar b : ℝ) ≤ C₀ →
      ∃ C : ℝ, ∀ P : Finset ℤ, Paper.IsDyadicRoot P →
        ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ P, |v i y| ≤ 1) →
        ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b C₀ P) → Paper.SiteCondition P L →
        Paper.HostsOrdered L →
        ∀ η : ℝ, 0 < η → η < 1 / 2 →
        ∃ fates : List Paper.Fate, fates.length = L.length ∧
          (∀ p ∈ L.zip fates, p.2.IsAllowed b C₀ P p.1) ∧
          Paper.totalCost b v L fates ≤ η * P.card ∧
          Paper.HostsOrdered (Paper.applyFates b L fates) ∧
          (∑ I ∈ Paper.occupiedHosts (Paper.applyFates b L fates), (I.card : ℝ)) ≤
            (2 + η⁻¹) ^ C * P.card)
    (hret : ∀ {K R u v : ℕ}, 16 * Paper.bStar b * R ≤ 2 ^ K → 1 ≤ u → u < v → v ≤ R →
      (3 / 4 : ℝ) * 2 ^ K ≤
        (((Finset.Icc 1 (2 ^ K : ℤ)).filter fun x ↦ Paper.Retained b x (u, v)).card : ℝ))
    (hcount : ∀ (C : ℝ),
      (∀ P : Finset ℤ, Paper.IsDyadicRoot P →
        ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ P, |v i y| ≤ 1) →
        ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b (32 * (Paper.bStar b : ℝ)) P) →
        Paper.SiteCondition P L → Paper.HostsOrdered L →
        ∀ η : ℝ, 0 < η → η < 1 / 2 →
        ∃ fates : List Paper.Fate, fates.length = L.length ∧
          (∀ p ∈ L.zip fates, p.2.IsAllowed b (32 * (Paper.bStar b : ℝ)) P p.1) ∧
          Paper.totalCost b v L fates ≤ η * P.card ∧
          Paper.HostsOrdered (Paper.applyFates b L fates) ∧
          (∑ I ∈ Paper.occupiedHosts (Paper.applyFates b L fates), (I.card : ℝ)) ≤
            (2 + η⁻¹) ^ C * P.card) →
      ∀ {K R k : ℕ}, 16 * Paper.bStar b * R ≤ 2 ^ K → 1 ≤ k → ∀ {lam η : ℝ},
      0 < lam → lam ≤ 2 → 0 < η → η < 1 / 2 →
      ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ Finset.Icc 1 (2 ^ K : ℤ), |v i y| ≤ 1) →
      ∀ S : Finset ℤ, S ⊆ Finset.Icc 1 (2 ^ K : ℤ) → ∀ p : ℤ → Fin k → ℕ × ℕ,
      (∀ x ∈ S, ∀ j, 1 ≤ (p x j).1 ∧ (p x j).1 < (p x j).2 ∧ (p x j).2 ≤ R) →
      (∀ x ∈ S, ∀ j j' : Fin k, j < j' → (p x j).2 ≤ (p x j').1) →
      (∀ x ∈ S, ∀ j, Paper.Retained b x (p x j) →
        lam < |Paper.intAverage b v (p x j).2 x - Paper.intAverage b v (p x j).1 x|) →
      (((S ×ˢ (Finset.univ : Finset (Fin k))).filter
          fun xj ↦ Paper.Retained b xj.1 (p xj.1 xj.2)).card : ℝ) ≤
        8 * k * η * 2 ^ K / lam +
          (3 + 4 * lam⁻¹ * Real.log (32 * Paper.bStar b)) * (2 + η⁻¹) ^ C * 2 ^ K) :
    ∃ C c : ℝ, 0 < c ∧ c ≤ 1 ∧
      (∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : X ≃ᵐ X), MeasurePreserving T μ μ →
          ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
          (∀ i y, (f i y).im = 0) →
          ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
            μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverage T b f N y)} ≤
              ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) ∧
      ((∀ i, 0 < b i) →
        ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : X → X), MeasurePreserving T μ μ →
          ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
          (∀ i y, (f i y).im = 0) →
          ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
            μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverageIter T b f N y)} ≤
              ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c))) := by
  have _hb := hb
  have hb1 : 1 ≤ Paper.bStar b := by
    let i0 : Fin m := ⟨0, by omega⟩
    have h1 : 1 ≤ (b i0).natAbs := Int.natAbs_pos.2 (hb0 i0)
    exact h1.trans (Finset.le_sup (f := fun i ↦ (b i).natAbs) (Finset.mem_univ i0))
  obtain ⟨C, hC⟩ := hmove (32 * (Paper.bStar b : ℝ)) (by
    have : (0 : ℝ) ≤ Paper.bStar b := Nat.cast_nonneg _
    linarith)
  have hmoveC : MoveConcl b (max C 0) := moveConcl_mono hC (le_max_left _ _)
  have hcnt : CountConcl b (max C 0) := hcount (max C 0) hmoveC
  have hret' : RetLower b := hret
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨finalC b (max C 0), 1 / (max C 0 + 1), by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · intro X _ μ _ T hT f hf hf1 hf0 lam k hl0 hl2 hk
    exact core_bound b hb1 hret' hC0 hcnt μ (fun x ↦ ⇑(T.toEquiv ^ x))
      (fun x hx ↦ mp_zpow hT x hx) (fun N ↦ multilinearAverage T b f N)
      (fun N ↦ measurable_multilinearAverage T b hf N) f hf1
      (fun y x N _ ↦ rel_equiv T b f hf0 y x N) hl0 hl2 hk
  · intro hbpos X _ μ _ T hT f hf hf1 hf0 lam k hl0 hl2 hk
    exact core_bound b hb1 hret' hC0 hcnt μ (fun x ↦ T^[x.toNat])
      (fun x _ ↦ hT.iterate _) (fun N ↦ multilinearAverageIter T b f N)
      (fun N ↦ measurable_multilinearAverageIter hT.measurable b hf N) f hf1
      (fun y x N hx ↦ rel_iter T b hbpos f hf0 y x (by omega) N) hl0 hl2 hk

end MultilinearJumps

end
