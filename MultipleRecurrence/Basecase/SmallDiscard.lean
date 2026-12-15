module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Basecase.Local

/-! # Discarding small pairs

`discard_bound`: a pair with `min u v < κ` has `I ≤ (η/100) Φ` when `a ≤ e^p`. -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup
namespace SmallAux
variable {N : ℕ}

lemma avg_mono {S : Finset (ZMod N)} {F G : ZMod N → ℝ} (h : ∀ x, F x ≤ G x) :
    avg S F ≤ avg S G := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma avg_mul_left (S : Finset (ZMod N)) (c : ℝ) (F : ZMod N → ℝ) :
    avg S (fun x => c * F x) = c * avg S F := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

lemma avg_mul_right (S : Finset (ZMod N)) (c : ℝ) (F : ZMod N → ℝ) :
    avg S (fun x => F x * c) = avg S F * c := by
  unfold avg
  rw [← Finset.sum_mul]
  ring

lemma avg_nonneg {S : Finset (ZMod N)} {F : ZMod N → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ avg S F := by
  unfold avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h x)

lemma avg_le_one {S : Finset (ZMod N)} {F : ZMod N → ℝ} (h : ∀ x, F x ≤ 1) : avg S F ≤ 1 := by
  unfold avg
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have : ∑ x ∈ S, F x ≤ S.card := by
      simpa using Finset.sum_le_sum (fun x (_ : x ∈ S) => h x)
    calc (S.card : ℝ)⁻¹ * ∑ x ∈ S, F x ≤ (S.card : ℝ)⁻¹ * S.card :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := inv_mul_cancel₀ hc.ne'

end SmallAux

variable {N : ℕ} [NeZero N]

open SmallAux in
theorem discard_bound (par : Par) (P : CellPair Creg N) {a : ZMod N → ℝ}
    (ha : ∀ z, a z ≤ Real.exp par.p) (h : min P.u P.v < par.κ) :
    P.I a ≤ par.η / 100 * P.Phi := by
  have hu0 : 0 ≤ P.u := avg_nonneg fun x => (P.H₁_mem x).1
  have hv0 : 0 ≤ P.v := avg_nonneg fun x => (P.H₂_mem x).1
  have hu1 : P.u ≤ 1 := avg_le_one fun x => (P.H₁_mem x).2
  have hv1 : P.v ≤ 1 := avg_le_one fun x => (P.H₂_mem x).2
  have hI : P.I a ≤ Real.exp par.p * (P.u * P.v) := by
    unfold CellPair.I
    calc avg P.cell₁ (fun x => avg P.cell₂ fun y => P.H₁ x * P.H₂ y * a (x + y))
        ≤ avg P.cell₁ (fun x => avg P.cell₂ fun y =>
            (P.H₁ x * Real.exp par.p) * P.H₂ y) := by
          refine avg_mono fun x => avg_mono fun y => ?_
          have := mul_nonneg (P.H₁_mem x).1 (P.H₂_mem y).1
          nlinarith [ha (x + y)]
      _ = Real.exp par.p * (P.u * P.v) := by
          simp_rw [avg_mul_left]
          rw [avg_mul_right]
          unfold CellPair.u CellPair.v
          simp_rw [mul_comm (P.H₁ _) (Real.exp par.p), avg_mul_left]
          ring
  set q := P.u * P.v with hq
  have hq0 : 0 ≤ q := mul_nonneg hu0 hv0
  have hqm : q ≤ min P.u P.v := le_min (by nlinarith) (by nlinarith)
  have hqk : q ≤ par.κ := (hqm.trans h.le)
  have hΦ : P.Phi = q ^ CellPair.theta := rfl
  rw [hΦ]
  have hθ : CellPair.theta = 1 / 4 := rfl
  have hexp : 0 < Real.exp par.p := Real.exp_pos _
  rcases hq0.eq_or_lt with h0 | hpos
  · rw [← h0] at hI
    have : (0 : ℝ) ≤ par.η / 100 * q ^ CellPair.theta :=
      mul_nonneg (by linarith [par.hη0]) (Real.rpow_nonneg hq0 _)
    linarith
  · have e1 : q = q ^ CellPair.theta * q ^ (1 - CellPair.theta) := by
      rw [← Real.rpow_add hpos]; simp
    have e2 : q ^ (1 - CellPair.theta) ≤ par.κ ^ (1 - CellPair.theta) :=
      Real.rpow_le_rpow hq0 hqk (by rw [hθ]; norm_num)
    rw [par.hκη] at e2
    have e3 : Real.exp par.p * q ^ (1 - CellPair.theta) ≤ par.η / 100 := by
      have := mul_le_mul_of_nonneg_left e2 hexp.le
      have h4 : Real.exp par.p * (par.η * Real.exp (-par.p) / 100) = par.η / 100 := by
        rw [Real.exp_neg]; field_simp
      linarith
    have hqt : 0 ≤ q ^ CellPair.theta := Real.rpow_nonneg hq0 _
    calc P.I a ≤ Real.exp par.p * q := hI
      _ = q ^ CellPair.theta * (Real.exp par.p * q ^ (1 - CellPair.theta)) := by
          conv_lhs => rw [e1]
          ring
      _ ≤ q ^ CellPair.theta * (par.η / 100) := mul_le_mul_of_nonneg_left e3 hqt
      _ = par.η / 100 * q ^ CellPair.theta := by ring

end BasecaseSetup
end MultilinearJumps

end
