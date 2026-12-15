module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidGlue

/-! # Lemma `avoid`: small leaves of the losses

The telescoping `labelProduct_diff_le` (S1), the monotonicity `labelProduct_mul_le` (S2), the
site-condition point sum `site_sum_le` (S3) and `AvoidCtx.h_nonneg`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidLoss

theorem mem_scaleSet {H k x : ℕ} : x ∈ scaleSet H k ↔ 2 ^ k ≤ x ∧ x ≤ 2 ^ (k + 1) ∧ x ≤ H := by
  simp [scaleSet, and_assoc]

theorem le_scaleOsc {Ω : Fin m → Type}
    (h : (i : Fin m) → Ω i → ℤ → ℝ) (S : Finset (Fin m → ℤ)) (c : Fin m → ℤ) (hc : c ∈ S)
    (τ : LabelTuple Ω) (H k : ℕ) (U W : ℕ) (hU : U ∈ scaleSet H k) (hW : W ∈ scaleSet H k)
    (y : ℤ) :
    |labelProduct h c τ U y - labelProduct h c τ W y| ≤ scaleOsc S h H τ k y := by
  unfold scaleOsc
  have hmem : (c, (U, W)) ∈ S ×ˢ (scaleSet H k ×ˢ scaleSet H k) := by
    simp [hc, hU, hW]
  have h1 := Finset.le_sup (f := fun x : (Fin m → ℤ) × ℕ × ℕ =>
    Real.toNNReal |labelProduct h x.1 τ x.2.1 y - labelProduct h x.1 τ x.2.2 y|) hmem
  have h2 : ((Real.toNNReal |labelProduct h c τ U y - labelProduct h c τ W y| : NNReal) : ℝ) ≤ _ :=
    NNReal.coe_le_coe.2 h1
  rw [Real.coe_toNNReal _ (abs_nonneg _)] at h2
  exact h2

theorem scaleOsc_nonneg {Ω : Fin m → Type} (h : (i : Fin m) → Ω i → ℤ → ℝ)
    (S : Finset (Fin m → ℤ)) (H : ℕ) (τ : LabelTuple Ω) (k : ℕ) (y : ℤ) :
    0 ≤ scaleOsc S h H τ k y := NNReal.coe_nonneg _

theorem chain {Ω : Fin m → Type}
    (h : (i : Fin m) → Ω i → ℤ → ℝ) (S : Finset (Fin m → ℤ)) (c : Fin m → ℤ) (hc : c ∈ S)
    (τ : LabelTuple Ω) (H : ℕ) (y : ℤ) (k0 : ℕ) :
    ∀ k1 : ℕ, k0 ≤ k1 → 2 ^ k1 ≤ H →
      |labelProduct h c τ (2 ^ k0) y - labelProduct h c τ (2 ^ k1) y| ≤
        ∑ k ∈ Finset.Ico k0 k1, scaleOsc S h H τ k y := by
  intro k1 hk
  induction k1, hk using Nat.le_induction with
  | base => intro _; simp
  | succ k1 hk ih =>
    intro hH
    have hH' : 2 ^ k1 ≤ H := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hH
    have step := le_scaleOsc h S c hc τ H k1 (2 ^ k1) (2 ^ (k1 + 1)) (y := y)
      (mem_scaleSet.2 ⟨le_rfl, Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _), hH'⟩)
      (mem_scaleSet.2 ⟨Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _), le_rfl, hH⟩)
    rw [Finset.sum_Ico_succ_top hk]
    calc |labelProduct h c τ (2 ^ k0) y - labelProduct h c τ (2 ^ (k1 + 1)) y|
        = |(labelProduct h c τ (2 ^ k0) y - labelProduct h c τ (2 ^ k1) y) +
            (labelProduct h c τ (2 ^ k1) y - labelProduct h c τ (2 ^ (k1 + 1)) y)| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (ih hH') step)

end AvoidLoss

set_option linter.unusedFintypeInType false in
/-- (S1) telescoping through consecutive octaves, for any slope list in `𝒮`. -/
theorem labelProduct_diff_le {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    (h : (i : Fin m) → Ω i → ℤ → ℝ) (S : Finset (Fin m → ℤ)) (c : Fin m → ℤ) (hc : c ∈ S)
    (τ : LabelTuple Ω) (e : ℕ) (N L : ℕ) (hN : 1 ≤ N) (hNL : N ≤ L) (hL : L ≤ 2 ^ e) (y : ℤ) :
    |labelProduct h c τ N y - labelProduct h c τ L y| ≤
      ∑ k ∈ Finset.Icc (Nat.log 2 N) (Nat.log 2 L), scaleOsc S h (2 ^ e) τ k y := by
  have hL1 : 1 ≤ L := hN.trans hNL
  have hN0 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hL0 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  have hkk : Nat.log 2 N ≤ Nat.log 2 L := Nat.log_mono_right hNL
  set kN := Nat.log 2 N with hkN
  set kL := Nat.log 2 L with hkL
  rcases hkk.eq_or_lt with heq | hlt
  · rw [← heq]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact AvoidLoss.le_scaleOsc h S c hc τ _ kN N L (y := y)
      (AvoidLoss.mem_scaleSet.2 ⟨hN0, hN1.le, hNL.trans hL⟩)
      (AvoidLoss.mem_scaleSet.2 ⟨heq ▸ hL0, heq ▸ hL2.le, hL⟩)
  · have hpow : 2 ^ (kN + 1) ≤ 2 ^ kL := Nat.pow_le_pow_right (by norm_num) hlt
    have hpowL : 2 ^ kL ≤ L := hL0
    have e1 := AvoidLoss.le_scaleOsc h S c hc τ (2 ^ e) kN N (2 ^ (kN + 1)) (y := y)
      (AvoidLoss.mem_scaleSet.2 ⟨hN0, hN1.le, hNL.trans hL⟩)
      (AvoidLoss.mem_scaleSet.2 ⟨Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _), le_rfl,
        (hpow.trans hpowL).trans hL⟩)
    have e2 := AvoidLoss.chain h S c hc τ (2 ^ e) y (kN + 1) kL hlt (hpowL.trans hL)
    have e3 := AvoidLoss.le_scaleOsc h S c hc τ (2 ^ e) kL (2 ^ kL) L (y := y)
      (AvoidLoss.mem_scaleSet.2 ⟨le_rfl, Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _),
        hpowL.trans hL⟩)
      (AvoidLoss.mem_scaleSet.2 ⟨hL0, hL2.le, hL⟩)
    have hsplit : ∑ k ∈ Finset.Icc kN kL, scaleOsc S h (2 ^ e) τ k y =
        scaleOsc S h (2 ^ e) τ kN y + ∑ k ∈ Finset.Ico (kN + 1) kL, scaleOsc S h (2 ^ e) τ k y +
          scaleOsc S h (2 ^ e) τ kL y := by
      have : Finset.Icc kN kL = insert kN (insert kL (Finset.Ico (kN + 1) kL)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [this, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      ring
    rw [hsplit]
    calc |labelProduct h c τ N y - labelProduct h c τ L y|
        = |(labelProduct h c τ N y - labelProduct h c τ (2 ^ (kN + 1)) y) +
            (labelProduct h c τ (2 ^ (kN + 1)) y - labelProduct h c τ (2 ^ kL) y) +
            (labelProduct h c τ (2 ^ kL) y - labelProduct h c τ L y)| := by
          congr 1; ring
      _ ≤ |labelProduct h c τ N y - labelProduct h c τ (2 ^ (kN + 1)) y| +
            |labelProduct h c τ (2 ^ (kN + 1)) y - labelProduct h c τ (2 ^ kL) y| +
            |labelProduct h c τ (2 ^ kL) y - labelProduct h c τ L y| :=
          abs_add_three _ _ _
      _ ≤ _ := by linarith

set_option linter.unusedFintypeInType false in
/-- (S2) positivity: `N P_N ≤ L P_L` for nonnegative factors. -/
theorem labelProduct_mul_le {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    (h : (i : Fin m) → Ω i → ℤ → ℝ) (hh : ∀ i u y, 0 ≤ h i u y) (c : Fin m → ℤ)
    (τ : LabelTuple Ω) (N L : ℕ) (hNL : N ≤ L) (y : ℤ) :
    (N : ℝ) * labelProduct h c τ N y ≤ (L : ℝ) * labelProduct h c τ L y := by
  have hnn : ∀ n : ℕ, 0 ≤ ∏ i, (τ i).elim 1 (fun u => h i u (y + c i * n)) := fun n =>
    Finset.prod_nonneg fun i _ => by
      cases hi : τ i with
      | none => simp
      | some u => simpa using hh i u _
  have key : ∀ N' : ℕ, (N' : ℝ) * labelProduct h c τ N' y =
      ∑ n ∈ Finset.Icc 1 N', ∏ i, (τ i).elim 1 (fun u => h i u (y + c i * n)) := by
    intro N'
    unfold labelProduct
    rcases Nat.eq_zero_or_pos N' with rfl | hpos
    · simp
    · have : (N' : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  rw [key, key]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hNL)
    (fun n _ _ => hnn n)

/-- (S3) the site condition turns entry sums into point sums. -/
theorem site_sum_le {ι : Type} [Fintype ι] (A : Finset ℤ) (x : ι → ℤ) (w : ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hx : ∀ a, x a ∈ A)
    (hsite : ∀ y ∈ A, ∑ a ∈ Finset.univ.filter (fun a => x a = y), w a ≤ 1)
    (f : ℤ → ℝ) (hf : ∀ y, 0 ≤ f y) : ∑ a, w a * f (x a) ≤ ∑ y ∈ A, f y := by
  classical
  have _ := hw
  calc ∑ a, w a * f (x a)
      = ∑ y ∈ A, ∑ a ∈ Finset.univ.filter (fun a => x a = y), w a * f (x a) :=
        (Finset.sum_fiberwise_of_maps_to (fun a _ => hx a) (fun a => w a * f (x a))).symm
    _ = ∑ y ∈ A, (∑ a ∈ Finset.univ.filter (fun a => x a = y), w a) * f y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
    _ ≤ ∑ y ∈ A, 1 * f y :=
        Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hsite y hy) (hf y)
    _ = ∑ y ∈ A, f y := by simp

theorem AvoidCtx.h_nonneg (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (i : Fin m) (u : X.S.Ω i)
    (y : ℤ) : 0 ≤ X.S.h i u y :=
  AvoidGlue.h_nonneg X.S i u y

end MultilinearJumps

end
