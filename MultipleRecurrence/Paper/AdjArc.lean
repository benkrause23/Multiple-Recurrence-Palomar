module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import MultipleRecurrence.Tests.Defs
public import MultipleRecurrence.Tests.Basic
public import MultipleRecurrence.Tests.Products
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.EmbedCycle

/-! # Circle tests for the congruence and the ramp (Proposition `adj`)
Clipped tents on the unit circle are degree one tests (`torus_mem_Nils`); they model the
indicator `1[B ∣ y - r]` and the periodic ramp of period `4H` of the paper proof. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace AdjProof

/-- A clipped tent on the unit circle around the point `c`. -/
noncomputable def arcFn (c L δ : ℝ) (θ : UnitAddCircle) : ℝ :=
  max 0 (min 1 ((L - ‖θ - ((c : ℝ) : UnitAddCircle)‖) / δ))

lemma arcFn_mem_Icc (c L δ : ℝ) (θ : UnitAddCircle) : 0 ≤ arcFn c L δ θ ∧ arcFn c L δ θ ≤ 1 := by
  unfold arcFn
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma arcFn_lipschitz (c L δ : ℝ) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (1 / δ)) (arcFn c L δ) := by
  have h1 : LipschitzWith (Real.toNNReal (1 / δ))
      (fun θ : UnitAddCircle => (L - ‖θ - ((c : ℝ) : UnitAddCircle)‖) / δ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    have h2 : |(L - ‖x - (c : UnitAddCircle)‖) / δ - (L - ‖y - (c : UnitAddCircle)‖) / δ| =
        |‖y - (c : UnitAddCircle)‖ - ‖x - (c : UnitAddCircle)‖| / δ := by
      rw [← sub_div, ← abs_of_pos hδ, ← abs_div, abs_of_pos hδ]
      congr 2; ring
    rw [h2, div_eq_mul_inv, one_div, mul_comm]
    gcongr
    calc |‖y - (c : UnitAddCircle)‖ - ‖x - (c : UnitAddCircle)‖| ≤ ‖(y - c) - (x - c)‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖x - y‖ := by rw [← norm_neg]; congr 1; abel
  have e : arcFn c L δ = fun θ : UnitAddCircle =>
      max 0 (min ((L - ‖θ - ((c : ℝ) : UnitAddCircle)‖) / δ) 1) := by
    funext θ; unfold arcFn; rw [min_comm]
  rw [e]
  exact (h1.min_const 1).const_max 0


lemma norm_circle_sub_of_abs_le {u c : ℝ} (h : |u - c| ≤ 1 / 2) :
    ‖((u : ℝ) : UnitAddCircle) - ((c : ℝ) : UnitAddCircle)‖ = |u - c| := by
  rw [← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using h)

lemma arcFn_eval_one {u c L δ : ℝ} (hδ : 0 < δ) (h : |u - c| ≤ 1 / 2) (h1 : |u - c| ≤ L - δ) :
    arcFn c L δ ((u : ℝ) : UnitAddCircle) = 1 := by
  unfold arcFn
  rw [norm_circle_sub_of_abs_le h]
  have : 1 ≤ (L - |u - c|) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

lemma arcFn_eval_zero {u c L δ : ℝ} (hδ : 0 < δ) (h : |u - c| ≤ 1 / 2) (h1 : L ≤ |u - c|) :
    arcFn c L δ ((u : ℝ) : UnitAddCircle) = 0 := by
  unfold arcFn
  rw [norm_circle_sub_of_abs_le h]
  have : (L - |u - c|) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem arcTest_mem_Nils (c L δ a₀ b₀ : ℝ) (hδ : 0 < δ) :
    (fun n : ℤ => arcFn c L δ ((((n : ℝ) * a₀ + b₀ : ℝ)) : UnitAddCircle)) ∈
      Nils 1 (2 + ((1 : ℕ) : ℝ) + Real.log (2 + 1 / δ)) := by
  have hK : ((Real.toNNReal (1 / δ) : NNReal) : ℝ) = 1 / δ := Real.coe_toNNReal _ (by positivity)
  have hev : LipschitzWith 1 (fun v : Fin 1 → UnitAddCircle => v 0) := LipschitzWith.eval 0
  have h := torus_mem_Nils 1 (fun _ => ((a₀ : ℝ) : UnitAddCircle))
    (fun _ => ((b₀ : ℝ) : UnitAddCircle)) (fun v => arcFn c L δ (v 0))
    (Real.toNNReal (1 / δ)) (fun v => arcFn_mem_Icc c L δ (v 0))
    (by
      have := (arcFn_lipschitz c L δ hδ).comp hev
      rw [mul_one] at this
      exact this)
  rw [hK] at h
  convert h using 4
  simp


lemma norm_circle_div_of_dvd {B : ℕ} (hB : 0 < B) {k : ℤ} (h : (B : ℤ) ∣ k) :
    ‖(((k : ℝ) / B : ℝ) : UnitAddCircle)‖ = 0 := by
  obtain ⟨j, rfl⟩ := h
  have hB' : (B : ℝ) ≠ 0 := by positivity
  have : (((B * j : ℤ) : ℝ) / B) = (j : ℝ) := by push_cast; field_simp
  rw [this, UnitAddCircle.norm_eq, round_intCast]; simp

lemma le_norm_circle_div_of_not_dvd {B : ℕ} (hB : 0 < B) {k : ℤ} (h : ¬ (B : ℤ) ∣ k) :
    1 / (B : ℝ) ≤ ‖(((k : ℝ) / B : ℝ) : UnitAddCircle)‖ := by
  have hB' : (0 : ℝ) < B := by positivity
  rw [UnitAddCircle.norm_eq]
  set j : ℤ := round ((k : ℝ) / B) with hj
  have h1 : k - B * j ≠ 0 := fun h0 => h ⟨j, by linarith⟩
  have h2 : (1 : ℝ) ≤ |((k - B * j : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |k - B * j| := Int.one_le_abs h1
    exact_mod_cast this
  have h3 : (k : ℝ) / B - (j : ℝ) = ((k - B * j : ℤ) : ℝ) / B := by
    push_cast; field_simp
  rw [h3, abs_div, abs_of_pos hB']
  exact div_le_div_of_nonneg_right h2 hB'.le

/-- The congruence test `n ↦ 1[B ∣ n - r]`. -/
lemma cong_eval {B : ℕ} (hB : 0 < B) (r n : ℤ) :
    arcFn ((r : ℝ) / B) (1 / (B : ℝ)) (1 / (B : ℝ)) ((((n : ℝ) * (1 / (B : ℝ)) + 0 : ℝ)) :
      UnitAddCircle) = if (B : ℤ) ∣ n - r then 1 else 0 := by
  have hB' : (0 : ℝ) < B := by positivity
  unfold arcFn
  have e : ((((n : ℝ) * (1 / (B : ℝ)) + 0 : ℝ)) : UnitAddCircle) -
      (((r : ℝ) / B : ℝ) : UnitAddCircle)
      = ((((n - r : ℤ) : ℝ) / B : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_sub]; congr 1; push_cast; ring
  rw [e]
  split_ifs with hd
  · rw [norm_circle_div_of_dvd hB hd]
    have : (1 / (B : ℝ) - 0) / (1 / (B : ℝ)) = 1 := by field_simp; ring
    rw [this]; simp
  · have h1 := le_norm_circle_div_of_not_dvd hB hd
    have : (1 / (B : ℝ) - ‖((((n - r : ℤ) : ℝ) / B : ℝ) : UnitAddCircle)‖) / (1 / (B : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [min_eq_right (this.trans zero_le_one), max_eq_left this]

/-- The ramp for the group with rounded endpoints `a, a'` (in units of `H / M0`). -/
noncomputable def rampT (lo H : ℤ) (M0 a a' : ℕ) (y : ℤ) : ℝ :=
  arcFn (((a : ℝ) + a' + 1) / (8 * M0)) (((a' : ℝ) - a + 1) / (8 * M0)) (1 / (4 * (M0 : ℝ)))
    ((((y : ℝ) * (1 / (4 * (H : ℝ))) + (-(lo : ℝ) / (4 * (H : ℝ))) : ℝ)) : UnitAddCircle)

/-- real-variable description of the ramp -/
lemma ramp_arg {p H M a a' : ℝ} (hH : 0 < H) (hM : 0 < M) :
    p / (4 * H) - (a + a' + 1) / (8 * M) = (2 * (p * M) - (a + a' + 1) * H) / (8 * H * M) := by
  field_simp
  ring

lemma rampT_one {lo H : ℤ} {M0 a a' : ℕ} (hH : 0 < H) (hM : 0 < M0) (ha : a < M0) (ha' : a' < M0)
    {y : ℤ} (hy1 : lo ≤ y) (hy2 : y ≤ lo + H - 1)
    (h1 : ((a : ℤ) + 1) * H ≤ (y - lo) * M0) (h2 : (y - lo) * M0 ≤ a' * H) :
    rampT lo H M0 a a' y = 1 := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hMr : (0 : ℝ) < M0 := by exact_mod_cast hM
  unfold rampT
  have e : (y : ℝ) * (1 / (4 * (H : ℝ))) + (-(lo : ℝ) / (4 * (H : ℝ))) =
      ((y : ℝ) - lo) / (4 * H) := by
    field_simp
    ring
  rw [e]
  have h1' : ((a : ℝ) + 1) * H ≤ ((y : ℝ) - lo) * M0 := by exact_mod_cast h1
  have h2' : ((y : ℝ) - lo) * M0 ≤ a' * H := by exact_mod_cast h2
  have h3 : (((y : ℝ) - lo)) ≤ H - 1 := by
    have : (y : ℝ) ≤ lo + H - 1 := by exact_mod_cast hy2
    linarith
  have h4 : (0 : ℝ) ≤ (y : ℝ) - lo := by
    have : (lo : ℝ) ≤ y := by exact_mod_cast hy1
    linarith
  have haR : (a : ℝ) + 1 ≤ M0 := by exact_mod_cast ha
  have haR' : (a' : ℝ) + 1 ≤ M0 := by exact_mod_cast ha'
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have ha0' : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have hP : ((y : ℝ) - lo) * M0 ≤ H * M0 := by nlinarith
  refine arcFn_eval_one (by positivity) ?_ ?_
  · rw [ramp_arg hHr hMr, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * H * M0),
      div_le_iff₀ (by positivity), abs_le]
    constructor <;> nlinarith
  · rw [ramp_arg hHr hMr, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * H * M0),
      div_le_iff₀ (by positivity), abs_le]
    have : ((a' : ℝ) - a + 1) / (8 * M0) - 1 / (4 * M0) = ((a' - a - 1) * H) / (8 * H * M0) := by
      field_simp; ring
    rw [this, div_mul_cancel₀ _ (by positivity)]
    constructor <;> nlinarith


lemma rampT_zero {lo H : ℤ} {M0 a a' : ℕ} (hH : 0 < H) (hM : 0 < M0) (ha : a < M0) (ha' : a' < M0)
    {y : ℤ} (hy1 : lo ≤ y) (hy2 : y ≤ lo + H - 1)
    (h : (y - lo) * M0 ≤ a * H ∨ ((a' : ℤ) + 1) * H ≤ (y - lo) * M0) :
    rampT lo H M0 a a' y = 0 := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hMr : (0 : ℝ) < M0 := by exact_mod_cast hM
  unfold rampT
  have e : (y : ℝ) * (1 / (4 * (H : ℝ))) + (-(lo : ℝ) / (4 * (H : ℝ))) =
      ((y : ℝ) - lo) / (4 * H) := by
    field_simp
    ring
  rw [e]
  have h3 : (((y : ℝ) - lo)) ≤ H - 1 := by
    have : (y : ℝ) ≤ lo + H - 1 := by exact_mod_cast hy2
    linarith
  have h4 : (0 : ℝ) ≤ (y : ℝ) - lo := by
    have : (lo : ℝ) ≤ y := by exact_mod_cast hy1
    linarith
  have haR : (a : ℝ) + 1 ≤ M0 := by exact_mod_cast ha
  have haR' : (a' : ℝ) + 1 ≤ M0 := by exact_mod_cast ha'
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have ha0' : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have hP : ((y : ℝ) - lo) * M0 ≤ H * M0 := by nlinarith
  have hP0 : 0 ≤ ((y : ℝ) - lo) * M0 := by positivity
  have h' : ((y : ℝ) - lo) * M0 ≤ a * H ∨ ((a' : ℝ) + 1) * H ≤ ((y : ℝ) - lo) * M0 := by
    rcases h with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  refine arcFn_eval_zero (by positivity) ?_ ?_
  · rw [ramp_arg hHr hMr, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * H * M0),
      div_le_iff₀ (by positivity), abs_le]
    constructor <;> nlinarith
  · rw [ramp_arg hHr hMr, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * H * M0),
      le_div_iff₀ (by positivity)]
    have : ((a' : ℝ) - a + 1) / (8 * M0) * (8 * H * M0) = ((a' : ℝ) - a + 1) * H := by
      field_simp
    rw [this]
    rcases h' with h' | h'
    · exact le_trans (by nlinarith) (neg_le_abs _)
    · exact le_trans (by nlinarith) (le_abs_self _)

lemma rampT_mem_Icc (lo H : ℤ) (M0 a a' : ℕ) (y : ℤ) :
    0 ≤ rampT lo H M0 a a' y ∧ rampT lo H M0 a a' y ≤ 1 :=
  arcFn_mem_Icc _ _ _ _

/-- The congruence test `y ↦ 1[B ∣ y - r]` as a circle test. -/
noncomputable def congT (B r : ℕ) (y : ℤ) : ℝ :=
  arcFn ((r : ℝ) / B) (1 / (B : ℝ)) (1 / (B : ℝ)) ((((y : ℝ) * (1 / (B : ℝ)) + 0 : ℝ)) :
      UnitAddCircle)

lemma congT_eq {B : ℕ} (hB : 0 < B) (r : ℕ) (y : ℤ) :
    congT B r y = if (B : ℤ) ∣ y - r then 1 else 0 := by
  have := cong_eval hB ((r : ℕ) : ℤ) y
  simp only [Int.cast_natCast] at this
  exact this

lemma congT_mem_Icc (B r : ℕ) (y : ℤ) : 0 ≤ congT B r y ∧ congT B r y ≤ 1 :=
  arcFn_mem_Icc _ _ _ _

theorem congT_mem_Nils {B : ℕ} (hB : 0 < B) (r : ℕ) :
    congT B r ∈ Nils 1 (2 + ((1 : ℕ) : ℝ) + Real.log (2 + (B : ℝ))) := by
  have hB' : (0 : ℝ) < B := by positivity
  have := arcTest_mem_Nils ((r : ℝ) / B) (1 / (B : ℝ)) (1 / (B : ℝ)) (1 / (B : ℝ)) 0 (by positivity)
  rw [one_div_one_div] at this
  exact this

theorem rampT_mem_Nils (lo H : ℤ) {M0 : ℕ} (hM : 0 < M0) (a a' : ℕ) :
    rampT lo H M0 a a' ∈ Nils 1 (2 + ((1 : ℕ) : ℝ) + Real.log (2 + 4 * (M0 : ℝ))) := by
  have hM' : (0 : ℝ) < M0 := by positivity
  have := arcTest_mem_Nils (((a : ℝ) + a' + 1) / (8 * M0)) (((a' : ℝ) - a + 1) / (8 * M0))
    (1 / (4 * (M0 : ℝ))) (1 / (4 * (H : ℝ))) (-(lo : ℝ) / (4 * (H : ℝ))) (by positivity)
  rw [one_div_one_div] at this
  exact this


end AdjProof

end MultilinearJumps

end
