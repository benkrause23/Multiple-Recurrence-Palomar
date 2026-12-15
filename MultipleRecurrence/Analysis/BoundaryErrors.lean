module

public import MultipleRecurrence.Analysis.BohrRegular

/-! # Boundary errors for the localized convolution

For a regular Bohr set `L` and a function `F` supported on `L` with `0 ≤ F ≤ M` and mean one on
`L`, translating by a small Bohr element changes `|L|⁻¹ ∑ 1_L(x) F(u - x)` and the
autocorrelation `|L|⁻¹ ∑ F(x + u) F(x)` only by `O(Mζ)` (Appendix A, Lemma `basecase`). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace BoundaryErrors

variable {N : ℕ} [NeZero N]

/-- Indicator of a finset as a real function. -/
private noncomputable def ind (L : Finset (ZMod N)) (x : ZMod N) : ℝ := if x ∈ L then 1 else 0

private lemma sum_ind (L : Finset (ZMod N)) : ∑ x, ind L x = L.card := by
  classical
  simp [ind]

omit [NeZero N] in
private lemma ind_nonneg (L : Finset (ZMod N)) (x : ZMod N) : 0 ≤ ind L x := by
  unfold ind; split_ifs <;> norm_num

omit [NeZero N] in
private lemma ind_le_one (L : Finset (ZMod N)) (x : ZMod N) : ind L x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

omit [NeZero N] in
private lemma abs_ind_sub_le (L : Finset (ZMod N)) (x y : ZMod N) : |ind L x - ind L y| ≤ 1 := by
  rw [abs_le]; have := ind_nonneg L x; have := ind_le_one L x
  have := ind_nonneg L y; have := ind_le_one L y
  constructor <;> linarith

private lemma sum_shift (f : ZMod N → ℝ) (u : ZMod N) : ∑ x, f (x + u) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight u) f

/-- The symmetric difference between `L` and its translate has few points. -/
private lemma sum_abs_ind_shift (C : ℝ) (hC : 0 < C) (Ω : Finset (ZMod N))
    (hΩ : Ω.Nonempty) (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr C N Ω ω)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (u : ZMod N)
    (hu : u ∈ bohrSet N Ω (1 / (C * Ω.card) * ζ * ω)) :
    ∑ y, |ind (bohrSet N Ω ω) (y + u) - ind (bohrSet N Ω ω) y| ≤
      4 * ζ * (bohrSet N Ω ω).card := by
  classical
  have hneg : -u ∈ bohrSet N Ω (1 / (C * Ω.card) * ζ * ω) := BohrRegular.neg_mem_bohrSet Ω hu
  have h := (regular_translation_bound C hC N Ω hΩ ω hω0 hω1 hreg).2 ζ hζ0 hζ1 (-u) hneg
  set L := bohrSet N Ω ω
  have hmem : ∀ y, y ∈ L.image (· + -u) ↔ y + u ∈ L := by
    intro y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro hy; exact ⟨y + u, hy, by simp⟩
  have hpt : ∀ y, |ind L (y + u) - ind L y| =
      (if y ∈ L \ L.image (· + -u) then (1 : ℝ) else 0) +
        (if y ∈ L.image (· + -u) \ L then 1 else 0) := by
    intro y
    simp only [Finset.mem_sdiff, hmem, ind]
    by_cases h1 : y + u ∈ L <;> by_cases h2 : y ∈ L <;> simp [h1, h2]
  have : ∑ y, |ind L (y + u) - ind L y| =
      (((L \ L.image (· + -u)).card : ℝ) + ((L.image (· + -u)) \ L).card) := by
    rw [Finset.sum_congr rfl (fun y _ ↦ hpt y), Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_ind _) (sum_ind _)
  rw [this]; exact h

private lemma abs_sum_mul_le (L : Finset (ZMod N)) (u : ZMod N) (g : ZMod N → ℝ) {B : ℝ}
    (hg : ∀ y, |g y| ≤ B) :
    |∑ y, g y * (ind L (y + u) - ind L y)| ≤ B * ∑ y, |ind L (y + u) - ind L y| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hg y) (abs_nonneg _)

end BoundaryErrors

open BoundaryErrors in
theorem regular_boundary_errors (C : ℝ) (hC : 0 < C) (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (hΩ : Ω.Nonempty) (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr C N Ω ω)
    {ζ M : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hM : 1 ≤ M) (F : ZMod N → ℝ)
    (hF0 : ∀ x, 0 ≤ F x) (hFM : ∀ x, F x ≤ M) (hsupp : ∀ x ∉ bohrSet N Ω ω, F x = 0)
    (hmean : ∑ x, F x = (bohrSet N Ω ω).card)
    (u : ZMod N) (hu : u ∈ bohrSet N Ω (1 / (C * Ω.card) * ζ * ω)) :
    |((bohrSet N Ω ω).card : ℝ)⁻¹ *
        ∑ x, (if x ∈ bohrSet N Ω ω then (1 : ℝ) else 0) * F (u - x) - 1| ≤ 4 * M * ζ ∧
    |((bohrSet N Ω ω).card : ℝ)⁻¹ * ∑ x, F (x + u) * F x - 1 -
      ((bohrSet N Ω ω).card : ℝ)⁻¹ * ∑ x, (F (x + u) - if x + u ∈ bohrSet N Ω ω then 1 else 0) *
        (F x - if x ∈ bohrSet N Ω ω then 1 else 0)| ≤ 12 * M * ζ := by
  have hΔ := sum_abs_ind_shift C hC Ω hΩ ω hω0 hω1 hreg hζ0 hζ1 u hu
  set L := bohrSet N Ω ω with hL
  have ha : (0 : ℝ) < L.card := BohrRegular.cardR_pos Ω hω0.le
  have hM0 : 0 < M := by linarith
  set Δ := ∑ y, |ind L (y + u) - ind L y| with hΔdef
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hFind : ∀ y, F y * ind L y = F y := by
    intro y; unfold ind; by_cases h : y ∈ L
    · simp [h]
    · simp [h, hsupp y h]
  have hsumFe : ∑ y, F y * ind L y = L.card := by
    rw [Finset.sum_congr rfl (fun y _ ↦ hFind y)]; exact hmean
  have hsumFe' : ∑ y, F (y + u) * ind L (y + u) = L.card := by
    rw [sum_shift (fun y ↦ F y * ind L y) u]; exact hsumFe
  have hee : ∀ y, ind L y * ind L y = ind L y := by
    intro y; unfold ind; split_ifs <;> norm_num
  have hsumee : ∑ y, ind L y * ind L y = L.card := by
    rw [Finset.sum_congr rfl (fun y _ ↦ hee y)]; exact sum_ind L
  have hFabs : ∀ y, |F y| ≤ M := fun y ↦ by rw [abs_of_nonneg (hF0 y)]; exact hFM y
  have hFabs' : ∀ y, |F (y + u)| ≤ M := fun y ↦ hFabs _
  have hiabs : ∀ y, |ind L y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (ind_nonneg L y)]; exact ind_le_one L y
  have hb : 4 * ζ * (L.card : ℝ) ≥ Δ := hΔ
  constructor
  · -- part 1
    have hsymm : ∀ z, ind L (-z) = ind L z := by
      intro z; unfold ind
      by_cases h : z ∈ L
      · have : -z ∈ L := BohrRegular.neg_mem_bohrSet Ω h
        simp [h, this]
      · have : -z ∉ L := fun h' ↦ h (by simpa using BohrRegular.neg_mem_bohrSet Ω h')
        simp [h, this]
    have hre : ∑ x, (if x ∈ L then (1 : ℝ) else 0) * F (u - x) =
        ∑ z, ind L z * F (z + u) := by
      rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have := hsymm z
      simp only [Equiv.neg_apply, ind] at this ⊢
      rw [this, sub_neg_eq_add, add_comm]
    rw [hre]
    have hdiff : ∑ z, ind L z * F (z + u) - L.card =
        ∑ z, F (z + u) * (-(ind L (z + u) - ind L z)) := by
      rw [← hsumFe', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    have hbd : |∑ z, ind L z * F (z + u) - L.card| ≤ M * Δ := by
      rw [hdiff]
      have := abs_sum_mul_le L u (fun z ↦ F (z + u)) hFabs'
      simp only [mul_neg, Finset.sum_neg_distrib, abs_neg] at this ⊢
      exact this
    have : ((L.card : ℝ)⁻¹ * ∑ z, ind L z * F (z + u) - 1) =
        (L.card : ℝ)⁻¹ * (∑ z, ind L z * F (z + u) - L.card) := by
      field_simp
    rw [this, abs_mul, abs_of_pos (inv_pos.2 ha)]
    calc (L.card : ℝ)⁻¹ * |∑ z, ind L z * F (z + u) - L.card|
        ≤ (L.card : ℝ)⁻¹ * (M * (4 * ζ * L.card)) := by
          gcongr
          exact hbd.trans (by gcongr)
      _ = 4 * M * ζ := by field_simp
  · -- part 2
    have hpt : ∀ x, F (x + u) * F x -
        (F (x + u) - ind L (x + u)) * (F x - ind L x) =
        F (x + u) * (ind L x - ind L (x + u)) + F x * (ind L (x + u) - ind L x) +
          ind L x * (ind L x - ind L (x + u)) +
          (F (x + u) * ind L (x + u) + ind L x * F x - ind L x * ind L x) := by
      intro x; ring
    have hT : ∑ x, F (x + u) * F x - ∑ x, (F (x + u) - ind L (x + u)) * (F x - ind L x) - L.card =
        (∑ x, F (x + u) * (ind L x - ind L (x + u))) +
        (∑ x, F x * (ind L (x + u) - ind L x)) +
        (∑ x, ind L x * (ind L x - ind L (x + u))) := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl (fun x _ ↦ hpt x)]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h3 : ∑ x, ind L x * F x = L.card := by
        rw [← hsumFe]; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [hsumFe', h3, hsumee]; ring
    have b1 : |∑ x, F (x + u) * (ind L x - ind L (x + u))| ≤ M * Δ := by
      have := abs_sum_mul_le L u (fun z ↦ F (z + u)) hFabs'
      have e : ∑ x, F (x + u) * (ind L x - ind L (x + u)) =
          -∑ x, F (x + u) * (ind L (x + u) - ind L x) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [e, abs_neg]; exact this
    have b2 : |∑ x, F x * (ind L (x + u) - ind L x)| ≤ M * Δ :=
      abs_sum_mul_le L u F hFabs
    have b3 : |∑ x, ind L x * (ind L x - ind L (x + u))| ≤ 1 * Δ := by
      have := abs_sum_mul_le L u (fun z ↦ ind L z) hiabs
      have e : ∑ x, ind L x * (ind L x - ind L (x + u)) =
          -∑ x, ind L x * (ind L (x + u) - ind L x) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [e, abs_neg]; exact this
    have htot : |∑ x, F (x + u) * F x - ∑ x, (F (x + u) - ind L (x + u)) * (F x - ind L x) -
        L.card| ≤ 3 * M * Δ := by
      rw [hT]
      refine (abs_add_three _ _ _).trans ?_
      nlinarith
    have : (L.card : ℝ)⁻¹ * ∑ x, F (x + u) * F x - 1 -
        (L.card : ℝ)⁻¹ * ∑ x, (F (x + u) - ind L (x + u)) * (F x - ind L x) =
        (L.card : ℝ)⁻¹ * (∑ x, F (x + u) * F x -
          ∑ x, (F (x + u) - ind L (x + u)) * (F x - ind L x) - L.card) := by
      field_simp
      ring
    change |(L.card : ℝ)⁻¹ * ∑ x, F (x + u) * F x - 1 -
        (L.card : ℝ)⁻¹ * ∑ x, (F (x + u) - ind L (x + u)) * (F x - ind L x)| ≤ _
    rw [this, abs_mul, abs_of_pos (inv_pos.2 ha)]
    calc (L.card : ℝ)⁻¹ * |∑ x, F (x + u) * F x -
          ∑ x, (F (x + u) - ind L (x + u)) * (F x - ind L x) - L.card|
        ≤ (L.card : ℝ)⁻¹ * (3 * M * (4 * ζ * L.card)) := by
          gcongr
          exact htot.trans (by gcongr)
      _ = 12 * M * ζ := by field_simp; ring

end MultilinearJumps

end
