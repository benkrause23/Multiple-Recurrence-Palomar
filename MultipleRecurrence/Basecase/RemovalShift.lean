module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Basecase.MeasureBounds

/-! # Averages over Bohr sets and regular translations (base-case removal and localization)

Elementary lemmas on the finite averages `avg`, and the translation bound for a regular Bohr set
(averages of a bounded function change by at most `4 t M` under a shift by an element of
`B_{τ_D t ω}`), used by the removal round and the localization identity.
Helpers live in `MultilinearJumps.BasecaseSetup.W56A`. -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]
namespace W56A
open W55B.Measure

omit [NeZero N] in
lemma sum_shift_diff (B : Finset (ZMod N)) (g : ZMod N → ℝ) {M : ℝ} (hg : ∀ x, |g x| ≤ M)
    (t : ZMod N) :
    |∑ ν ∈ B, g ν - ∑ ν ∈ B, g (ν + t)| ≤
      M * (((B \ B.image (· + t)).card : ℝ) + ((B.image (· + t)) \ B).card) := by
  classical
  have e : ∑ ν ∈ B, g (ν + t) = ∑ y ∈ B.image (· + t), g y :=
    (Finset.sum_image (fun a _ b _ h => add_right_cancel h)).symm
  rw [e]
  set B' := B.image (· + t)
  have h1 := Finset.sum_inter_add_sum_sdiff B B' g
  have h2 := Finset.sum_inter_add_sum_sdiff B' B g
  rw [Finset.inter_comm] at h2
  have h3 : ∑ ν ∈ B, g ν - ∑ y ∈ B', g y = ∑ ν ∈ B \ B', g ν - ∑ y ∈ B' \ B, g y := by
    linarith
  rw [h3]
  have hb : ∀ S : Finset (ZMod N), |∑ ν ∈ S, g ν| ≤ M * S.card := by
    intro S
    calc |∑ ν ∈ S, g ν| ≤ ∑ ν ∈ S, |g ν| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ν ∈ S, M := Finset.sum_le_sum fun ν _ => hg ν
      _ = M * S.card := by simp [mul_comm]
  calc |∑ ν ∈ B \ B', g ν - ∑ y ∈ B' \ B, g y|
      ≤ |∑ ν ∈ B \ B', g ν| + |∑ y ∈ B' \ B, g y| := abs_sub _ _
    _ ≤ M * (B \ B').card + M * (B' \ B).card := add_le_add (hb _) (hb _)
    _ = _ := by ring

lemma shift_regular {Ω : Finset (ZMod N)} {ω : ℝ} (hΩ : Ω.Nonempty) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hreg : IsRegularBohr Creg N Ω ω) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {x : ZMod N}
    (hx : x ∈ bohrSet N Ω (1 / (Creg * Ω.card) * t * ω)) (g : ZMod N → ℝ) {M : ℝ}
    (hg : ∀ y, |g y| ≤ M) :
    |avg (bohrSet N Ω ω) (fun ν => g (ν + x)) - avg (bohrSet N Ω ω) g| ≤ 4 * t * M := by
  have hC : (0 : ℝ) < Creg := by unfold Creg; norm_num
  have h2 := (regular_translation_bound Creg hC N Ω hΩ ω hω0 hω1 hreg).2 t ht0 ht1 x hx
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg 0)
  have hBpos : (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω hω0.le
  have h1 := sum_shift_diff (bohrSet N Ω ω) g hg x
  unfold avg
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hBpos), abs_sub_comm]
  calc (((bohrSet N Ω ω).card : ℝ))⁻¹ * |∑ ν ∈ bohrSet N Ω ω, g ν -
        ∑ ν ∈ bohrSet N Ω ω, g (ν + x)|
      ≤ ((bohrSet N Ω ω).card : ℝ)⁻¹ * (M * (4 * t * (bohrSet N Ω ω).card)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM)) (by positivity)
    _ = 4 * t * M := by field_simp

omit [NeZero N] in
lemma avg_comm (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℝ) :
    avg A (fun x => avg B fun y => F x y) = avg B (fun y => avg A fun x => F x y) := by
  unfold avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [NeZero N] in
lemma avg_const' {S : Finset (ZMod N)} (hS : S.Nonempty) (c : ℝ) : avg S (fun _ => c) = c := by
  unfold avg
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp [Finset.sum_const]
  field_simp

omit [NeZero N] in
lemma avg_const_mul' (S : Finset (ZMod N)) (F : ZMod N → ℝ) (c : ℝ) :
    avg S (fun x => c * F x) = c * avg S F := by
  unfold avg
  rw [← Finset.mul_sum]; ring

omit [NeZero N] in
lemma avg_affine {S : Finset (ZMod N)} (hS : S.Nonempty) {K M : ℝ} (J : ZMod N → ℝ) :
    avg S (fun x => K + M * J x) = K + M * avg S J := by
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  unfold avg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp

omit [NeZero N] in
lemma avg_sub' (S : Finset (ZMod N)) (F G : ZMod N → ℝ) :
    avg S F - avg S G = avg S (fun x => F x - G x) := by
  unfold avg
  rw [← mul_sub, Finset.sum_sub_distrib]

omit [NeZero N] in
lemma avg_add' (S : Finset (ZMod N)) (F G : ZMod N → ℝ) :
    avg S F + avg S G = avg S (fun x => F x + G x) := by
  unfold avg
  rw [← mul_add, Finset.sum_add_distrib]

omit [NeZero N] in
lemma abs_avg_le' (S : Finset (ZMod N)) (F : ZMod N → ℝ) :
    |avg S F| ≤ avg S (fun x => |F x|) := by
  unfold avg
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

omit [NeZero N] in
lemma avg_mono_on {S : Finset (ZMod N)} {F G : ZMod N → ℝ} (h : ∀ x ∈ S, F x ≤ G x) :
    avg S F ≤ avg S G := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

omit [NeZero N] in
lemma abs_avg_le_bound {S : Finset (ZMod N)} (hS : S.Nonempty) {F : ZMod N → ℝ} {M : ℝ}
    (h : ∀ x, |F x| ≤ M) : |avg S F| ≤ M :=
  (abs_avg_le' S F).trans (by
    calc avg S (fun x => |F x|) ≤ avg S (fun _ => M) := avg_mono_on fun x _ => h x
      _ = M := avg_const' hS M)

end W56A
end BasecaseSetup
end MultilinearJumps

end
