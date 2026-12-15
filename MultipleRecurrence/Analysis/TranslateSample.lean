module

public import MultipleRecurrence.Analysis.BohrRegular
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Translating the second sample

Appendix A, Lemma `basecase`, "the second alternative": translating the second `S`-sample by an
independent sample from a small dilate `S'` changes the moment of a bounded nonnegative function
by at most `4Kζ`, so some translate `s₀ + S'` retains the average. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace TranslateSample

/-- Lower bound for a nonnegative bounded sum over a translate. -/
lemma sum_image_ge {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (x : ZMod N) (h : ZMod N → ℝ)
    (h0 : ∀ t, 0 ≤ h t) {K : ℝ} (hK : ∀ t, h t ≤ K) :
    ∑ a ∈ S, h a - K * (S \ S.image (· + x)).card ≤ ∑ a ∈ S.image (· + x), h a := by
  have h1 : ∑ a ∈ S, h a = ∑ a ∈ S ∩ S.image (· + x), h a + ∑ a ∈ S \ S.image (· + x), h a := by
    rw [Finset.sum_inter_add_sum_sdiff]
  have h2 : ∑ a ∈ S \ S.image (· + x), h a ≤ K * (S \ S.image (· + x)).card := by
    calc ∑ a ∈ S \ S.image (· + x), h a ≤ ∑ _a ∈ S \ S.image (· + x), K :=
          Finset.sum_le_sum fun a _ ↦ hK a
      _ = _ := by simp [mul_comm]
  have h3 : ∑ a ∈ S ∩ S.image (· + x), h a ≤ ∑ a ∈ S.image (· + x), h a :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ ↦ h0 a
  linarith

end TranslateSample

open TranslateSample in
theorem translate_second_sample (C : ℝ) (hC : 0 < C) (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (hΩ : Ω.Nonempty) (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr C N Ω ω)
    (S' : Finset (ZMod N)) (hS' : S'.Nonempty) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hS'sub : S' ⊆ bohrSet N Ω (1 / (C * Ω.card) * ζ * ω))
    (g : ZMod N → ℝ) (hg0 : ∀ t, 0 ≤ g t) {K : ℝ} (hgK : ∀ t, g t ≤ K) :
    ∃ s₀ ∈ bohrSet N Ω ω,
      ((bohrSet N Ω ω).card : ℝ)⁻¹ ^ 2 *
          ∑ a₁ ∈ bohrSet N Ω ω, ∑ a₂ ∈ bohrSet N Ω ω, g (a₁ - a₂) - 4 * K * ζ ≤
        ((bohrSet N Ω ω).card * S'.card : ℝ)⁻¹ *
          ∑ a₁ ∈ bohrSet N Ω ω, ∑ s' ∈ S', g (a₁ - (s₀ + s')) := by
  set S := bohrSet N Ω ω with hS
  have hn : 0 < (S.card : ℝ) := BohrRegular.cardR_pos Ω hω0.le
  have hm : 0 < (S'.card : ℝ) := by exact_mod_cast hS'.card_pos
  have hSne : S.Nonempty := Finset.card_pos.1 (by exact_mod_cast hn)
  have hK : 0 ≤ K := (hg0 0).trans (hgK 0)
  have htr := (regular_translation_bound C hC N Ω hΩ ω hω0 hω1 hreg).2 ζ hζ0 hζ1
  set A : ℝ := ∑ a₁ ∈ S, ∑ a₂ ∈ S, g (a₁ - a₂) with hA
  -- key estimate for each s'
  have key : ∀ s' ∈ S', A - 4 * K * ζ * S.card ^ 2 ≤
      ∑ a₁ ∈ S, ∑ s₀ ∈ S, g (a₁ - (s₀ + s')) := by
    intro s' hs'
    have hcard := htr s' (hS'sub hs')
    have hd : ((S \ S.image (· + s')).card : ℝ) ≤ 4 * ζ * S.card := by
      have : (0 : ℝ) ≤ ((S.image (· + s')) \ S).card := Nat.cast_nonneg _
      linarith
    have hinj : Function.Injective (· + s') := add_left_injective s'
    have each : ∀ a₁ ∈ S, ∑ a₂ ∈ S, g (a₁ - a₂) - K * (4 * ζ * S.card) ≤
        ∑ s₀ ∈ S, g (a₁ - (s₀ + s')) := by
      intro a₁ _
      have := sum_image_ge S s' (fun a ↦ g (a₁ - a)) (fun t ↦ hg0 _) (fun t ↦ hgK _)
      rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)] at this
      have h2 : K * ((S \ S.image (· + s')).card : ℝ) ≤ K * (4 * ζ * S.card) :=
        mul_le_mul_of_nonneg_left hd hK
      linarith
    calc A - 4 * K * ζ * S.card ^ 2
        = ∑ a₁ ∈ S, (∑ a₂ ∈ S, g (a₁ - a₂) - K * (4 * ζ * S.card)) := by
          rw [Finset.sum_sub_distrib, hA]; simp; ring
      _ ≤ _ := Finset.sum_le_sum each
  set L : ℝ := (S.card : ℝ)⁻¹ ^ 2 * A - 4 * K * ζ with hL
  have hsum : ∑ _s₀ ∈ S, L ≤ ∑ s₀ ∈ S, ((S.card * S'.card : ℝ)⁻¹ *
      ∑ a₁ ∈ S, ∑ s' ∈ S', g (a₁ - (s₀ + s'))) := by
    rw [← Finset.mul_sum]
    have e : ∑ s₀ ∈ S, ∑ a₁ ∈ S, ∑ s' ∈ S', g (a₁ - (s₀ + s')) =
        ∑ s' ∈ S', ∑ a₁ ∈ S, ∑ s₀ ∈ S, g (a₁ - (s₀ + s')) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_comm (s := S') (t := S)]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]
    have lower : (S'.card : ℝ) * (A - 4 * K * ζ * S.card ^ 2) ≤
        ∑ s₀ ∈ S, ∑ a₁ ∈ S, ∑ s' ∈ S', g (a₁ - (s₀ + s')) := by
      rw [e]
      calc (S'.card : ℝ) * (A - 4 * K * ζ * S.card ^ 2)
          = ∑ _s' ∈ S', (A - 4 * K * ζ * S.card ^ 2) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum key
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) * L =
        (S.card * S'.card : ℝ)⁻¹ * (S'.card * (A - 4 * K * ζ * S.card ^ 2)) := by
      rw [hL]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left lower (by positivity)
  obtain ⟨s₀, hs₀, h⟩ := Finset.exists_le_of_sum_le hSne hsum
  exact ⟨s₀, hs₀, h⟩

end MultilinearJumps

end
