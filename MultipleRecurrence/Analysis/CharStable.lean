module

public import Mathlib.Analysis.Complex.Norm
public import MultipleRecurrence.Analysis.BohrRegular

/-! # Large characters are stable on small Bohr sets

If a character `χ` has `|m̂_B(χ)| ≥ ρ` on a regular Bohr set `B`, then `|1 - χ(t)| ≤ 4 s / ρ`
for every `t` in the small Bohr set `B_{τ s}` (Appendix A, Lemma `localap`), by the translation
bound for regular Bohr sets. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace CharStable

lemma norm_sum_le_card {N : ℕ} (s : Finset (ZMod N)) (f : ZMod N → ℂ)
    (h : ∀ x ∈ s, ‖f x‖ = 1) : ‖∑ x ∈ s, f x‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_congr rfl h]
  simp

end CharStable

theorem character_stable_of_large (C : ℝ) (hC : 0 < C) (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (hΩ : Ω.Nonempty) (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr C N Ω ω)
    (k : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hlarge : ρ ≤ ‖((bohrSet N Ω ω).card : ℂ)⁻¹ *
      ∑ x ∈ bohrSet N Ω ω, (starRingEnd ℂ) (zchar N k x)‖)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (t : ZMod N)
    (ht : t ∈ bohrSet N Ω (1 / (C * Ω.card) * s * ω)) :
    ‖1 - zchar N k t‖ ≤ 4 * s / ρ := by
  classical
  have hbound := (regular_translation_bound C hC N Ω hΩ ω hω0 hω1 hreg).2 s hs0 hs1 t ht
  set B := bohrSet N Ω ω with hB
  set S := B.image (· + t) with hS
  set f : ZMod N → ℂ := fun x => (starRingEnd ℂ) (zchar N k x) with hf
  set a : ℂ := ∑ x ∈ B, f x with ha
  have hn : (0 : ℝ) < B.card := BohrRegular.cardR_pos Ω hω0.le
  have hnorm : ∀ x, ‖f x‖ = 1 := fun x => by
    simp only [hf, RCLike.norm_conj, Bohr.zchar_eq, Bohr.norm_psi]
  have hSsum : ∑ x ∈ S, f x = (starRingEnd ℂ) (zchar N k t) * a := by
    rw [hS, Finset.sum_image (fun x _ y _ h => add_right_cancel h), ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hf, Bohr.zchar_eq, mul_add, Bohr.psi_add, map_mul]
    ring
  have hdiff : a - (starRingEnd ℂ) (zchar N k t) * a =
      ∑ x ∈ B \ S, f x - ∑ x ∈ S \ B, f x := by
    rw [← hSsum]
    have e1 := Finset.sum_inter_add_sum_sdiff B S f
    have e2 := Finset.sum_inter_add_sum_sdiff S B f
    rw [Finset.inter_comm S B] at e2
    linear_combination (-1 : ℂ) * e1 + e2
  have h1 : ‖a - (starRingEnd ℂ) (zchar N k t) * a‖ ≤ 4 * s * B.card := by
    rw [hdiff]
    refine (norm_sub_le _ _).trans ?_
    have u1 := CharStable.norm_sum_le_card (B \ S) f (fun x _ => hnorm x)
    have u2 := CharStable.norm_sum_le_card (S \ B) f (fun x _ => hnorm x)
    linarith
  have h2 : ρ * B.card ≤ ‖a‖ := by
    have : ‖((B.card : ℂ)⁻¹) * a‖ = ‖a‖ / B.card := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      ring
    rw [this, le_div_iff₀ hn] at hlarge
    exact hlarge
  have h3 : ‖1 - zchar N k t‖ = ‖1 - (starRingEnd ℂ) (zchar N k t)‖ := by
    rw [← RCLike.norm_conj (1 - zchar N k t), map_sub, map_one]
  have h4 : ‖a - (starRingEnd ℂ) (zchar N k t) * a‖ = ‖1 - zchar N k t‖ * ‖a‖ := by
    rw [h3, ← norm_mul]
    congr 1
    ring
  rw [h4] at h1
  rw [le_div_iff₀ hρ]
  have h5 : ‖1 - zchar N k t‖ * (ρ * B.card) ≤ 4 * s * B.card := by
    calc _ ≤ ‖1 - zchar N k t‖ * ‖a‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ _ := h1
  nlinarith

end MultilinearJumps

end
