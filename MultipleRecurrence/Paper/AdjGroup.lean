module

public import MultipleRecurrence.Paper.AdjArc

/-! # Groups of centers and the cutoff errors (Proposition `adj`)
Centers are grouped by residue modulo `|b_i|` and by the two endpoints of the arithmetic segment
`{x, x + b_i N_x}` rounded down to multiples of `H / M0`. Away from the endpoints the indicator
of the constraints of the signed adjoint equals the product of a congruence test and a ramp. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace AdjProof

/-- The group of a center `x` with length `Nx`. -/
def grpOf (bi lo H : ℤ) (M0 : ℕ) (x : ℤ) (Nx : ℕ) : ℕ × ℕ × ℕ :=
  ((x % (bi.natAbs : ℤ)).toNat, ((min x (x + bi * Nx) - lo) * M0 / H).toNat,
    ((max x (x + bi * Nx) - lo) * M0 / H).toNat)

/-- The test attached to a group. -/
noncomputable def grpTest (bi lo H : ℤ) (M0 : ℕ) (γ : ℕ × ℕ × ℕ) (y : ℤ) : ℝ :=
  congT bi.natAbs γ.1 y * rampT lo H M0 γ.2.1 γ.2.2 y

/-- The indicator of the constraints of the signed adjoint. -/
noncomputable def kappa (bi x : ℤ) (Nx : ℕ) (y : ℤ) : ℝ :=
  if bi ∣ y - x ∧ 1 ≤ (y - x) / bi ∧ (y - x) / bi ≤ Nx then 1 else 0

lemma kappa_mem (bi x : ℤ) (Nx : ℕ) (y : ℤ) : 0 ≤ kappa bi x Nx y ∧ kappa bi x Nx y ≤ 1 := by
  unfold kappa; split_ifs <;> simp

lemma grpTest_mem (bi lo H : ℤ) (M0 : ℕ) (γ : ℕ × ℕ × ℕ) (y : ℤ) :
    0 ≤ grpTest bi lo H M0 γ y ∧ grpTest bi lo H M0 γ y ≤ 1 := by
  unfold grpTest
  have h1 := congT_mem_Icc bi.natAbs γ.1 y
  have h2 := rampT_mem_Icc lo H M0 γ.2.1 γ.2.2 y
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩

lemma grp_bounds {lo H : ℤ} {M0 : ℕ} (hH : 0 < H) (hM : 0 < M0) {e : ℤ} (h1 : lo ≤ e)
    (h2 : e ≤ lo + H - 1) :
    (((e - lo) * M0 / H).toNat : ℤ) * H ≤ (e - lo) * M0 ∧
    (e - lo) * M0 < ((((e - lo) * M0 / H).toNat : ℤ) + 1) * H ∧
    ((e - lo) * M0 / H).toNat < M0 := by
  have hq0 : 0 ≤ (e - lo) * M0 / H := Int.ediv_nonneg (by positivity) hH.le
  have hq : ((((e - lo) * M0 / H).toNat : ℕ) : ℤ) = (e - lo) * M0 / H := Int.toNat_of_nonneg hq0
  rw [hq]
  refine ⟨Int.ediv_mul_le _ hH.ne', Int.lt_ediv_add_one_mul_self _ hH, ?_⟩
  have : (e - lo) * M0 / H < M0 := by
    apply Int.ediv_lt_of_lt_mul hH
    nlinarith
  omega

lemma kappa_outside {bi x : ℤ} {Nx : ℕ} (hbi : bi ≠ 0) (hN : 0 < Nx) {y : ℤ}
    (h : y < min x (x + bi * Nx) ∨ max x (x + bi * Nx) < y) : kappa bi x Nx y = 0 := by
  unfold kappa
  rw [ite_eq_right_iff]
  rintro ⟨⟨t, ht⟩, h1, h2⟩
  have htq : (y - x) / bi = t := by rw [ht]; exact Int.mul_ediv_cancel_left _ hbi
  rw [htq] at h1 h2
  have hN' : (0 : ℤ) < Nx := by exact_mod_cast hN
  rcases lt_or_gt_of_ne hbi with hb | hb
  · have e1 : bi * t ≥ bi * Nx := by nlinarith
    have e2 : bi * t ≤ bi * 1 := by nlinarith
    omega
  · have e1 : bi * t ≤ bi * Nx := by nlinarith
    have e2 : bi * t ≥ bi * 1 := by nlinarith
    omega

lemma kappa_inside {bi x : ℤ} {Nx : ℕ} (hbi : bi ≠ 0) (hN : 0 < Nx) {y : ℤ}
    (h1 : min x (x + bi * Nx) < y) (h2 : y < max x (x + bi * Nx)) :
    kappa bi x Nx y = if bi ∣ y - x then 1 else 0 := by
  unfold kappa
  have hN' : (0 : ℤ) < Nx := by exact_mod_cast hN
  by_cases hd : bi ∣ y - x
  · simp only [hd, true_and, ↓reduceIte]
    obtain ⟨t, ht⟩ := hd
    have htq : (y - x) / bi = t := by rw [ht]; exact Int.mul_ediv_cancel_left _ hbi
    rw [htq]
    rcases lt_or_gt_of_ne hbi with hb | hb
    · have hlt : bi * Nx < 0 := by nlinarith
      have hmin : min x (x + bi * Nx) = x + bi * Nx := by omega
      have hmax : max x (x + bi * Nx) = x := by omega
      rw [hmin] at h1; rw [hmax] at h2
      have ht1 : 1 ≤ t := by
        by_contra hc
        have : t ≤ 0 := by omega
        have := mul_nonneg_of_nonpos_of_nonpos hb.le this
        omega
      have ht2 : t ≤ Nx := by
        by_contra hc
        have h3 : (Nx : ℤ) + 1 ≤ t := by omega
        have := mul_le_mul_of_nonpos_left h3 hb.le
        nlinarith
      simp [ht1, ht2]
    · have hlt : 0 < bi * Nx := by positivity
      have hmin : min x (x + bi * Nx) = x := by omega
      have hmax : max x (x + bi * Nx) = x + bi * Nx := by omega
      rw [hmin] at h1; rw [hmax] at h2
      have ht1 : 1 ≤ t := by
        by_contra hc
        have : t ≤ 0 := by omega
        have := mul_nonpos_of_nonneg_of_nonpos hb.le this
        omega
      have ht2 : t ≤ Nx := by
        by_contra hc
        have h3 : (Nx : ℤ) + 1 ≤ t := by omega
        have := mul_le_mul_of_nonneg_left h3 hb.le
        nlinarith
      simp [ht1, ht2]
  · simp [hd]

lemma ramp_far {lo H : ℤ} {M0 a a' : ℕ} (hH : 0 < H) (hM : 0 < M0) (ha : a < M0) (ha' : a' < M0)
    {e1 e2 y : ℤ} (hy1 : lo ≤ y) (hy2 : y ≤ lo + H - 1) (he12 : e1 ≤ e2)
    (ha1 : (a : ℤ) * H ≤ (e1 - lo) * M0) (ha2 : (e1 - lo) * M0 < ((a : ℤ) + 1) * H)
    (hb1 : (a' : ℤ) * H ≤ (e2 - lo) * M0) (hb2 : (e2 - lo) * M0 < ((a' : ℤ) + 1) * H)
    (far1 : 2 * H ≤ |(y - lo) * M0 - (e1 - lo) * M0|)
    (far2 : 2 * H ≤ |(y - lo) * M0 - (e2 - lo) * M0|) :
    rampT lo H M0 a a' y = if e1 < y ∧ y < e2 then 1 else 0 := by
  have hMi : (0 : ℤ) < M0 := by exact_mod_cast hM
  have e1' : ((a : ℤ) + 1) * H = a * H + H := by ring
  have e2' : ((a' : ℤ) + 1) * H = a' * H + H := by ring
  rcases lt_trichotomy y e1 with h | h | h
  · have : (y - lo) * M0 < (e1 - lo) * M0 := by nlinarith
    have hz : rampT lo H M0 a a' y = 0 := by
      refine rampT_zero hH hM ha ha' hy1 hy2 (Or.inl ?_)
      rw [abs_of_neg (by omega)] at far1
      omega
    rw [hz]; simp only [show ¬ (e1 < y ∧ y < e2) from fun h' => by omega, ↓reduceIte]
  · exfalso
    subst h
    simp at far1
    omega
  rcases lt_trichotomy y e2 with h' | h' | h'
  · have h1 : (e1 - lo) * M0 < (y - lo) * M0 := by nlinarith
    have h2 : (y - lo) * M0 < (e2 - lo) * M0 := by nlinarith
    rw [abs_of_pos (by omega)] at far1
    rw [abs_of_neg (by omega)] at far2
    rw [rampT_one hH hM ha ha' hy1 hy2 (by omega) (by omega)]
    simp [h, h']
  · exfalso
    subst h'
    simp at far2
    omega
  · have : (e2 - lo) * M0 < (y - lo) * M0 := by nlinarith
    rw [abs_of_pos (by omega)] at far2
    have hz : rampT lo H M0 a a' y = 0 := by
      refine rampT_zero hH hM ha ha' hy1 hy2 (Or.inr ?_)
      omega
    rw [hz]; simp only [show ¬ (e1 < y ∧ y < e2) from fun h'' => by omega, ↓reduceIte]

lemma congT_grp {bi : ℤ} (hbi : bi ≠ 0) (x y : ℤ) :
    congT bi.natAbs (x % (bi.natAbs : ℤ)).toNat y = if bi ∣ y - x then 1 else 0 := by
  have hB : 0 < bi.natAbs := Int.natAbs_pos.2 hbi
  rw [congT_eq hB]
  have hnn : (((x % (bi.natAbs : ℤ)).toNat : ℕ) : ℤ) = x % (bi.natAbs : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hB.ne'))
  rw [hnn]
  have : y - x % (bi.natAbs : ℤ) = (y - x) + (bi.natAbs : ℤ) * (x / (bi.natAbs : ℤ)) := by
    have := Int.emod_add_mul_ediv x (bi.natAbs : ℤ)
    linarith
  have hiff : ((bi.natAbs : ℤ) ∣ y - x % (bi.natAbs : ℤ)) ↔ bi ∣ y - x := by
    rw [this, dvd_add_left (dvd_mul_right _ _), Int.natAbs_dvd]
  simp only [hiff]

lemma kappa_eq_grpTest_of_far {bi lo H : ℤ} {M0 : ℕ} (hbi : bi ≠ 0) (hH : 0 < H) (hM : 0 < M0)
    {x : ℤ} {Nx : ℕ} (hN : 0 < Nx) (hx : lo ≤ x ∧ x ≤ lo + H - 1)
    (hx' : lo ≤ x + bi * Nx ∧ x + bi * Nx ≤ lo + H - 1) {y : ℤ} (hy : lo ≤ y ∧ y ≤ lo + H - 1)
    (far1 : 2 * H ≤ |y - x| * M0) (far2 : 2 * H ≤ |y - (x + bi * Nx)| * M0) :
    kappa bi x Nx y = grpTest bi lo H M0 (grpOf bi lo H M0 x Nx) y := by
  have hmin1 : lo ≤ min x (x + bi * Nx) := le_min hx.1 hx'.1
  have hmin2 : min x (x + bi * Nx) ≤ lo + H - 1 := (min_le_left _ _).trans hx.2
  have hmax1 : lo ≤ max x (x + bi * Nx) := hx.1.trans (le_max_left _ _)
  have hmax2 : max x (x + bi * Nx) ≤ lo + H - 1 := max_le hx.2 hx'.2
  obtain ⟨ha1, ha2, ha⟩ := grp_bounds hH hM hmin1 hmin2
  obtain ⟨hb1, hb2, hb⟩ := grp_bounds hH hM hmax1 hmax2
  have hMnn : (0 : ℤ) ≤ M0 := Nat.cast_nonneg M0
  have f1 : 2 * H ≤ |(y - lo) * M0 - (x - lo) * M0| := by
    have : (y - lo) * (M0 : ℤ) - (x - lo) * M0 = (y - x) * M0 := by ring
    rw [this, abs_mul, abs_of_nonneg hMnn]; exact far1
  have f2 : 2 * H ≤ |(y - lo) * M0 - (x + bi * Nx - lo) * M0| := by
    have : (y - lo) * (M0 : ℤ) - (x + bi * Nx - lo) * M0 = (y - (x + bi * Nx)) * M0 := by ring
    rw [this, abs_mul, abs_of_nonneg hMnn]; exact far2
  have hfar : 2 * H ≤ |(y - lo) * M0 - (min x (x + bi * Nx) - lo) * M0| ∧
      2 * H ≤ |(y - lo) * M0 - (max x (x + bi * Nx) - lo) * M0| := by
    rcases le_total x (x + bi * Nx) with h | h
    · rw [min_eq_left h, max_eq_right h]; exact ⟨f1, f2⟩
    · rw [min_eq_right h, max_eq_left h]; exact ⟨f2, f1⟩
  have hyx : y ≠ x := by
    intro h; subst h; simp at far1; omega
  have hyx' : y ≠ x + bi * Nx := by
    intro h; rw [h] at far2; simp at far2; omega
  unfold grpTest grpOf
  simp only
  rw [congT_grp hbi, ramp_far hH hM ha hb hy.1 hy.2 min_le_max ha1 ha2 hb1 hb2 hfar.1 hfar.2]
  by_cases hin : min x (x + bi * Nx) < y ∧ y < max x (x + bi * Nx)
  · rw [kappa_inside hbi hN hin.1 hin.2]
    simp [hin]
  · rw [kappa_outside hbi hN (by omega)]
    simp only [hin, ↓reduceIte, mul_zero]

lemma card_near_le (c H : ℤ) {M0 : ℕ} (hM : 0 < M0) (hH : 0 < H) (I : Finset ℤ) :
    ((I.filter (fun y => |y - c| * M0 < 2 * H)).card : ℝ) ≤ 4 * (H : ℝ) / M0 + 1 := by
  have hMi : (0 : ℤ) < M0 := by exact_mod_cast hM
  set k : ℤ := (2 * H - 1) / M0 with hk
  have hk0 : 0 ≤ k := Int.ediv_nonneg (by omega) hMi.le
  have hkM : k * M0 ≤ 2 * H - 1 := Int.ediv_mul_le _ hMi.ne'
  have hsub : I.filter (fun y => |y - c| * M0 < 2 * H) ⊆ Finset.Icc (c - k) (c + k) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have h1 : |y - c| * M0 ≤ 2 * H - 1 := by omega
    have h2 : |y - c| ≤ k := (Int.le_ediv_iff_mul_le hMi).2 h1
    rw [Finset.mem_Icc]
    constructor <;> cases abs_cases (y - c) <;> omega
  have hcard : (Finset.Icc (c - k) (c + k)).card = (2 * k + 1).toNat := by
    rw [Int.card_Icc]; congr 1; ring
  refine ((Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_)
  rw [hcard]
  have h3 : ((((2 * k + 1).toNat : ℕ) : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  have h4 : (k : ℝ) * M0 ≤ 2 * H - 1 := by exact_mod_cast hkM
  have hMr : (0 : ℝ) < M0 := by exact_mod_cast hM
  have h5 : (k : ℝ) ≤ (2 * H - 1) / M0 := by rw [le_div_iff₀ hMr]; exact h4
  have h6 : (2 * (H : ℝ) - 1) / M0 ≤ 2 * H / M0 := by gcongr; linarith
  have : (((2 * k + 1).toNat : ℕ) : ℝ) = ((((2 * k + 1).toNat : ℕ) : ℤ) : ℝ) := by norm_cast
  rw [this, h3]
  push_cast
  have : 4 * (H : ℝ) / M0 = 2 * (2 * H / M0) := by ring
  rw [this]
  linarith

end AdjProof

end MultilinearJumps

end
