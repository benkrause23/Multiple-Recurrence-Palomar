module

public import MultipleRecurrence.Analysis.Bohr
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen

/-! # Length of a dissociated list of large characters

Appendix A (`localap`): a list of characters of `ZMod N` with `|m̂_X(χ)| ≥ 1/2` whose signed
products have small `B`-mean has length at most `16 log (2|B|/|X|)`.  The proof expands
`∏ (1 + Re(z_j χ_j)/4)` over `{0, ±1}^L`, bounds its `B`-mean by `2`, and bounds its `X`-mean from
below by Jensen and `log (1 + t) ≥ t - t²`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps
namespace Dissociated

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
lemma zchar_zero (x : ZMod N) : zchar N 0 x = 1 := by
  simp [zchar]

lemma zchar_add (a b x : ZMod N) : zchar N (a + b) x = zchar N a x * zchar N b x := by
  rw [Bohr.zchar_eq, Bohr.zchar_eq, Bohr.zchar_eq, add_mul, Bohr.psi_add]

lemma norm_zchar (a x : ZMod N) : ‖zchar N a x‖ = 1 := by
  rw [Bohr.zchar_eq, Bohr.norm_psi]

lemma zchar_neg (a x : ZMod N) : zchar N (-a) x = (starRingEnd ℂ) (zchar N a x) := by
  have h1 : zchar N a x * zchar N (-a) x = 1 := by
    rw [← zchar_add, add_neg_cancel, zchar_zero]
  have h2 : zchar N a x * (starRingEnd ℂ) (zchar N a x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zchar]; simp
  have h0 : zchar N a x ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  exact mul_left_cancel₀ h0 (h1.trans h2.symm)

lemma zchar_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod N) (x : ZMod N) :
    zchar N (∑ j ∈ s, a j) x = ∏ j ∈ s, zchar N (a j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zchar_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zchar_add, ih]

/-- Coefficients in the expansion of `1 + Re(z χ)/4`. -/
noncomputable def coef (z : ℂ) (e : ℤ) : ℂ :=
  if e = 0 then 1 else if e = 1 then z / 8 else (starRingEnd ℂ) z / 8

/-- The exponent set `{0, 1, -1}`. -/
def expSet : Finset ℤ := {0, 1, -1}

lemma sum_coef_norm (z : ℂ) (hz : ‖z‖ = 1) : ∑ e ∈ expSet, ‖coef z e‖ = 5 / 4 := by
  simp [expSet, coef, hz]
  norm_num

lemma expand_one (z : ℂ) (k x : ZMod N) :
    ((1 + (z * zchar N k x).re / 4 : ℝ) : ℂ) =
      ∑ e ∈ expSet, coef z e * zchar N (e • k) x := by
  have h1 : ((z * zchar N k x).re : ℂ) =
      (z * zchar N k x + (starRingEnd ℂ) z * (starRingEnd ℂ) (zchar N k x)) / 2 := by
    rw [Complex.re_eq_add_conj, map_mul]
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [h1]
  simp [expSet, coef, zchar_zero, zchar_neg]
  ring

lemma expand_prod {L : ℕ} (z : Fin L → ℂ) (k : Fin L → ZMod N) (x : ZMod N) :
    ((∏ j, (1 + (z j * zchar N (k j) x).re / 4 : ℝ) : ℝ) : ℂ) =
      ∑ ε ∈ Fintype.piFinset (fun _ : Fin L => expSet),
        (∏ j, coef (z j) (ε j)) * zchar N (∑ j, ε j • k j) x := by
  rw [Complex.ofReal_prod]
  simp_rw [expand_one]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [zchar_sum, Finset.prod_mul_distrib]


lemma log_ge (t : ℝ) (ht : |t| ≤ 1 / 4) : t - t ^ 2 ≤ Real.log (1 + t) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 2
  rw [abs_neg] at h
  have e : (1 : ℝ) - -t = 1 + t := by ring
  rw [e] at h
  have e2 : (∑ i ∈ Finset.range 2, (-t) ^ (i + 1) / ((i : ℝ) + 1)) = -t + t ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ]
  rw [e2] at h
  have h3 := (abs_le.mp h).1
  have hp : 0 < 1 - |t| := by linarith
  have h4 : |t| ^ 3 / (1 - |t|) ≤ t ^ 2 / 2 := by
    rw [div_le_iff₀ hp]
    have : |t| ^ 2 = t ^ 2 := sq_abs t
    have h5 : 0 ≤ |t| := abs_nonneg t
    nlinarith [mul_nonneg h5 (sq_nonneg t), sq_nonneg t]
  nlinarith [h3, h4]

lemma mean_bound (B : Finset (ZMod N)) (hB : B.Nonempty) (L : ℕ) (k : Fin L → ZMod N)
    (z : Fin L → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (hdiss : ∀ ε : Fin L → ℤ, (∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) → ε ≠ 0 →
      ‖(B.card : ℂ)⁻¹ * ∑ x ∈ B, (starRingEnd ℂ) (zchar N (∑ j, ε j • k j) x)‖ <
        (2 : ℝ)⁻¹ ^ (2 * L)) :
    ‖(B.card : ℂ)⁻¹ * ∑ x ∈ B,
        ((∏ j, (1 + (z j * zchar N (k j) x).re / 4 : ℝ) : ℝ) : ℂ)‖ ≤
      1 + (2 : ℝ)⁻¹ ^ (2 * L) * (5 / 4) ^ L := by
  classical
  set P := Fintype.piFinset (fun _ : Fin L => expSet) with hP
  set ρ : ℝ := (2 : ℝ)⁻¹ ^ (2 * L) with hρ
  set C : (Fin L → ℤ) → ℂ := fun ε => ∏ j, coef (z j) (ε j) with hC
  set m : (Fin L → ℤ) → ℂ := fun ε =>
    (B.card : ℂ)⁻¹ * ∑ x ∈ B, zchar N (∑ j, ε j • k j) x with hm
  have hcard : (B.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have h1 : (B.card : ℂ)⁻¹ * ∑ x ∈ B,
        ((∏ j, (1 + (z j * zchar N (k j) x).re / 4 : ℝ) : ℝ) : ℂ) = ∑ ε ∈ P, C ε * m ε := by
    simp_rw [expand_prod]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [hC, hm]
    rw [← Finset.mul_sum]
    ring
  have h0P : (fun _ : Fin L => (0 : ℤ)) ∈ P := by
    rw [hP, Fintype.mem_piFinset]
    intro j; simp [expSet]
  have hz0 : C (fun _ => 0) * m (fun _ => 0) = 1 := by
    simp [hC, hm, coef, zchar_zero, hcard]
  rw [h1, ← Finset.add_sum_erase P _ h0P, hz0]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  gcongr
  calc ‖∑ ε ∈ P.erase (fun _ => 0), C ε * m ε‖
      ≤ ∑ ε ∈ P.erase (fun _ => 0), ‖C ε * m ε‖ := norm_sum_le _ _
    _ ≤ ∑ ε ∈ P.erase (fun _ => 0), ‖C ε‖ * ρ := by
        refine Finset.sum_le_sum fun ε hε => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hne : ε ≠ fun _ => 0 := Finset.ne_of_mem_erase hε
        have hmem := Finset.mem_of_mem_erase hε
        rw [hP, Fintype.mem_piFinset] at hmem
        have := hdiss ε (fun j => by have := hmem j; simp [expSet] at this; tauto) hne
        have e : (B.card : ℂ)⁻¹ * ∑ x ∈ B, (starRingEnd ℂ) (zchar N (∑ j, ε j • k j) x) =
            (starRingEnd ℂ) (m ε) := by
          simp [hm, map_sum]
        rw [e, RCLike.norm_conj] at this
        exact this.le
    _ ≤ ∑ ε ∈ P, ‖C ε‖ * ρ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
        intro i _ _; positivity
    _ = ρ * (5 / 4) ^ L := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        have : ∑ ε ∈ P, ‖C ε‖ = ∏ j : Fin L, ∑ e ∈ expSet, ‖coef (z j) e‖ := by
          rw [hP, Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun ε _ => ?_
          simp [hC, norm_prod]
        rw [this]
        simp [sum_coef_norm _ (hz _), div_pow]

omit [NeZero N] in
lemma exists_rot (X : Finset (ZMod N)) (k : ZMod N)
    (h : (1 : ℝ) / 2 ≤ ‖(X.card : ℂ)⁻¹ * ∑ x ∈ X, (starRingEnd ℂ) (zchar N k x)‖) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (X.card : ℝ) / 2 ≤ ∑ x ∈ X, (z * zchar N k x).re := by
  set a : ℂ := (X.card : ℂ)⁻¹ * ∑ x ∈ X, (starRingEnd ℂ) (zchar N k x) with ha
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at h; simp at h; linarith
  have hna : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr ha0
  have hX : (X.card : ℂ) ≠ 0 := by
    intro h0
    have : X.card = 0 := by exact_mod_cast h0
    rw [Finset.card_eq_zero] at this
    rw [this] at ha
    exact ha0 (by rw [ha]; simp)
  refine ⟨a / (‖a‖ : ℂ), ?_, ?_⟩
  · rw [norm_div]; simp [hna.ne']
  · have e1 : ∑ x ∈ X, zchar N k x = (X.card : ℂ) * (starRingEnd ℂ) a := by
      rw [ha]; simp [map_sum, hX]
    have e2 : ∑ x ∈ X, ((a / (‖a‖ : ℂ)) * zchar N k x).re =
        (X.card : ℝ) * ‖a‖ := by
      rw [← Complex.re_sum, ← Finset.mul_sum, e1]
      have : a / (‖a‖ : ℂ) * ((X.card : ℂ) * (starRingEnd ℂ) a) =
          (((X.card : ℝ) * ‖a‖ : ℝ) : ℂ) := by
        have h2 : a * (starRingEnd ℂ) a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hna.ne'
        rw [div_mul_eq_mul_div, div_eq_iff hn]
        push_cast
        calc a * ((X.card : ℂ) * (starRingEnd ℂ) a)
            = (X.card : ℂ) * (a * (starRingEnd ℂ) a) := by ring
          _ = _ := by rw [h2]; push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [e2]
    have : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    nlinarith

omit [NeZero N] in
lemma jensen_lower (X : Finset (ZMod N)) (hX : X.Nonempty) (L : ℕ) (t : Fin L → ZMod N → ℝ)
    (ht : ∀ j x, |t j x| ≤ 1 / 4) (hs : ∀ j, (X.card : ℝ) / 8 ≤ ∑ x ∈ X, t j x) :
    (L : ℝ) / 16 ≤ Real.log ((X.card : ℝ)⁻¹ * ∑ x ∈ X, ∏ j, (1 + t j x)) := by
  have hc : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hX
  have hpos : ∀ j x, 0 < 1 + t j x := fun j x => by
    have := (abs_le.mp (ht j x)).1; linarith
  have hJ := (strictConcaveOn_log_Ioi).concaveOn.le_map_sum
    (t := X) (w := fun _ => (X.card : ℝ)⁻¹) (p := fun x => ∏ j, (1 + t j x))
    (fun _ _ => by positivity) (by simp [hc.ne'])
    (fun x _ => Finset.prod_pos fun j _ => hpos j x)
  simp only [smul_eq_mul] at hJ
  simp only [← Finset.mul_sum] at hJ
  refine le_trans ?_ hJ
  have hlog : ∀ x, Real.log (∏ j, (1 + t j x)) = ∑ j, Real.log (1 + t j x) := fun x =>
    Real.log_prod (fun j _ => (hpos j x).ne')
  simp_rw [hlog]
  rw [Finset.sum_comm]
  have hb : ∀ j, (X.card : ℝ) / 16 ≤ ∑ x ∈ X, Real.log (1 + t j x) := by
    intro j
    calc (X.card : ℝ) / 16 ≤ ∑ x ∈ X, (t j x - t j x ^ 2) := by
          rw [Finset.sum_sub_distrib]
          have : ∑ x ∈ X, t j x ^ 2 ≤ ∑ _x ∈ X, (1 / 16 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have := ht j x
            have h2 : |t j x| ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
            rw [sq_abs] at h2; linarith
          simp at this
          linarith [hs j]
      _ ≤ _ := Finset.sum_le_sum fun x _ => log_ge _ (ht j x)
  have : (L : ℝ) * ((X.card : ℝ) / 16) ≤ ∑ j, ∑ x ∈ X, Real.log (1 + t j x) := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) fun j _ => hb j
    simpa using this
  have h3 : (L : ℝ) / 16 = (X.card : ℝ)⁻¹ * ((L : ℝ) * ((X.card : ℝ) / 16)) := by
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left this (by positivity)

end Dissociated

theorem dissociated_list_length (N : ℕ) [NeZero N] (B X : Finset (ZMod N)) (hXB : X ⊆ B)
    (hX : X.Nonempty) (L : ℕ) (k : Fin L → ZMod N)
    (hlarge : ∀ j, (1 : ℝ) / 2 ≤
      ‖(X.card : ℂ)⁻¹ * ∑ x ∈ X, (starRingEnd ℂ) (zchar N (k j) x)‖)
    (hdiss : ∀ ε : Fin L → ℤ, (∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) → ε ≠ 0 →
      ‖(B.card : ℂ)⁻¹ * ∑ x ∈ B, (starRingEnd ℂ) (zchar N (∑ j, ε j • k j) x)‖ <
        (2 : ℝ)⁻¹ ^ (2 * L)) :
    (L : ℝ) ≤ 16 * Real.log (2 * B.card / X.card) := by
  choose z hz hzs using fun j => Dissociated.exists_rot X (k j) (hlarge j)
  have hB : B.Nonempty := hX.mono hXB
  set t : Fin L → ZMod N → ℝ := fun j x => (z j * zchar N (k j) x).re / 4 with ht
  have htb : ∀ j x, |t j x| ≤ 1 / 4 := by
    intro j x
    have : |(z j * zchar N (k j) x).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hz, Dissociated.norm_zchar]; simp
    simp only [ht, abs_div]
    have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
    rw [h4]
    linarith
  have hts : ∀ j, (X.card : ℝ) / 8 ≤ ∑ x ∈ X, t j x := by
    intro j
    simp only [ht]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have := hzs j
    linarith
  have hJ := Dissociated.jensen_lower X hX L t htb hts
  have hcX : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hX
  have hcB : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  set F : ZMod N → ℝ := fun x => ∏ j, (1 + t j x) with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    Finset.prod_nonneg fun j _ => by have := (abs_le.mp (htb j x)).1; linarith
  have hmean := Dissociated.mean_bound B hB L k z hz hdiss
  have hρ : (2 : ℝ)⁻¹ ^ (2 * L) * (5 / 4) ^ L ≤ 1 := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have e : (B.card : ℂ)⁻¹ * ∑ x ∈ B, ((∏ j, (1 + (z j * zchar N (k j) x).re / 4 : ℝ) : ℝ) : ℂ) =
      (((B.card : ℝ)⁻¹ * ∑ x ∈ B, F x : ℝ) : ℂ) := by
    simp [hF, ht]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at hmean
  have hmB : (B.card : ℝ)⁻¹ * ∑ x ∈ B, F x ≤ 2 := by
    have := le_abs_self ((B.card : ℝ)⁻¹ * ∑ x ∈ B, F x)
    linarith
  have hSB : ∑ x ∈ B, F x ≤ 2 * B.card := by
    have := mul_le_mul_of_nonneg_left hmB hcB.le
    rw [← mul_assoc, mul_inv_cancel₀ hcB.ne', one_mul] at this
    linarith
  have hSX : ∑ x ∈ X, F x ≤ ∑ x ∈ B, F x :=
    Finset.sum_le_sum_of_subset_of_nonneg hXB fun x _ _ => hF0 x
  have hXpos : 0 < (X.card : ℝ)⁻¹ * ∑ x ∈ X, F x := by
    have : ∀ x, 0 < F x := fun x =>
      Finset.prod_pos fun j _ => by have := (abs_le.mp (htb j x)).1; linarith
    have := Finset.sum_pos (fun x _ => this x) hX
    positivity
  have hle : (X.card : ℝ)⁻¹ * ∑ x ∈ X, F x ≤ 2 * B.card / X.card := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hSX.trans hSB) (by positivity)
  have := Real.log_le_log hXpos hle
  linarith

end MultilinearJumps

end
