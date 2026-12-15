module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import MultipleRecurrence.Paper.TwoEnds
public import MultipleRecurrence.Paper.Telescope

/-! # The two-end approximation bound
Lemma `oneincrease`, Step 2, display (twoends) (lines 438-442 of
`sources/Multilinear_Jumps_Standalone.tex`, graph node `eq:twoends`): replacing `v` by `g^A` at
both ends costs at most `a₀ W + (1 + ∏ B_i) e^{-p_*} |J| ≤ 2 a₀ W`. -/

@[expose] public section

universe u

namespace MultilinearJumps

namespace TwoEndsBound

theorem abs_intAverage_le {m : ℕ} (b : Fin m → ℤ) (v : Fin m → ℤ → ℝ) (N : ℕ) (x : ℤ)
    {C : ℝ} (hC : ∀ n : ℕ, |∏ i, v i (x + b i * n)| ≤ C) :
    |Paper.intAverage b v N x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  unfold Paper.intAverage
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hC0
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    calc (N : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 N, ∏ i, v i (x + b i * n)|
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, C := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => hC n)
      _ = C := by simp; field_simp

theorem abs_prod_le {m : ℕ} (v : Fin m → ℤ → ℝ) (B : Fin m → ℝ) (hv : ∀ i y, |v i y| ≤ B i)
    (y : Fin m → ℤ) : |∏ i, v i (y i)| ≤ ∏ i, B i := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod₀
  · intro i _; exact abs_nonneg _
  · intro i _; exact hv i _

end TwoEndsBound

open Classical in
/-- Graph node `eq:twoends`, lines 438-442. -/
theorem twoends_bound {m : ℕ} {ι : Type u} [Fintype ι] (b : Fin m → ℤ)
    (J : Finset ℤ) (x : ι → ℤ) (hx : ∀ c, x c ∈ J) (w : ι → ℝ) (hw : ∀ c, 0 ≤ w c)
    (hsite : ∀ y ∈ J, ∑ c ∈ Finset.univ.filter (fun c ↦ x c = y), w c ≤ 1)
    (N : ι → ℕ) (v g : Fin m → ℤ → ℝ) (B α : Fin m → ℝ) (hB : ∀ i, 1 ≤ B i)
    (hv : ∀ i y, |v i y| ≤ 1) (hg : ∀ i y, |g i y| ≤ B i)
    {a₀ p : ℝ} (ha₀ : 0 < a₀)
    (hα : ∑ i, α i * ∏ j ∈ Finset.univ.filter (· < i), B j ≤ a₀)
    (hW : Real.exp (-p) * J.card ≤ ∑ c, w c)
    (htest : ∀ F : Finset ι, (∀ c ∈ F, ∀ c' ∈ F, x c = x c' → c = c') →
      Real.exp (-(p + Real.log ((1 + ∏ i, B i) / a₀))) * J.card ≤ F.card →
      ∀ (i : Fin m) (u : Fin m → ℤ → ℝ), (∀ j y, |u j y| ≤ 1) →
        (F.card : ℝ)⁻¹ * ∑ c ∈ F, |(N c : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N c),
          (v i (x c + b i * n) - g i (x c + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u j (x c + b j * n)| ≤ α i) :
    ∑ c, w c * |Paper.intAverage b v (N c) (x c) - Paper.intAverage b g (N c) (x c)| ≤
        a₀ * ∑ c, w c +
          (1 + ∏ i, B i) * Real.exp (-(p + Real.log ((1 + ∏ i, B i) / a₀))) * J.card ∧
      a₀ * ∑ c, w c +
          (1 + ∏ i, B i) * Real.exp (-(p + Real.log ((1 + ∏ i, B i) / a₀))) * J.card ≤
        2 * a₀ * ∑ c, w c := by
  have hP : 0 < ∏ i, B i := Finset.prod_pos fun i _ => lt_of_lt_of_le one_pos (hB i)
  set K : ℝ := 1 + ∏ i, B i with hK
  have hKpos : 0 < K := by positivity
  set θ : ℝ := Real.exp (-(p + Real.log (K / a₀))) with hθ
  have hv' : ∀ n : ℕ, ∀ x : ℤ, |∏ i, v i (x + b i * n)| ≤ 1 := fun n x => by
    have := TwoEndsBound.abs_prod_le v (fun _ => 1) hv (fun i => x + b i * n)
    simpa using this
  have hg' : ∀ n : ℕ, ∀ x : ℤ, |∏ i, g i (x + b i * n)| ≤ ∏ i, B i := fun n x =>
    TwoEndsBound.abs_prod_le g B hg (fun i => x + b i * n)
  have hv2 : ∀ (N : ℕ) (x : ℤ), |Paper.intAverage b v N x| ≤ 1 := fun N x =>
    TwoEndsBound.abs_intAverage_le b v N x fun n => hv' n x
  have hg2 : ∀ (N : ℕ) (x : ℤ), |Paper.intAverage b g N x| ≤ ∏ i, B i := fun N x =>
    TwoEndsBound.abs_intAverage_le b g N x fun n => hg' n x
  have hmain : ∑ c, w c * |Paper.intAverage b v (N c) (x c) - Paper.intAverage b g (N c) (x c)| ≤
      a₀ * ∑ c, w c + K * θ * J.card := by
    refine twoends_sampling J x hx w hw hsite
      (fun c => |Paper.intAverage b v (N c) (x c) - Paper.intAverage b g (N c) (x c)|)
      (fun _ => abs_nonneg _) hKpos.le ?_ ha₀.le (Real.exp_pos _).le ?_
    · intro c
      refine (abs_sub _ _).trans ?_
      have := hv2 (N c) (x c)
      have := hg2 (N c) (x c)
      rw [hK]; linarith
    · intro F hF hcard
      rcases F.eq_empty_or_nonempty with rfl | hne
      · simp
      have hFc : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
      classical
      let N' : ℤ → ℕ := fun y => if h : ∃ c ∈ F, x c = y then N h.choose else 0
      have hN' : ∀ c ∈ F, N' (x c) = N c := by
        intro c hc
        have h : ∃ c' ∈ F, x c' = x c := ⟨c, hc, rfl⟩
        simp only [N', h, dite_true]
        have := hF _ h.choose_spec.1 c hc h.choose_spec.2
        rw [this]
      have hinj : Set.InjOn x F := fun c hc c' hc' h => hF c hc c' hc' h
      have key := telescope_models b (F.image x) N' v g B α hB hv hg (by
        intro i u hu
        have := htest F hF hcard i u hu
        rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj]
        rwa [Finset.sum_congr rfl fun c hc => by rw [hN' c hc]])
      rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at key
      rw [Finset.sum_congr rfl fun c hc => by rw [hN' c hc]] at key
      have key2 : ∑ c ∈ F, |Paper.intAverage b v (N c) (x c) -
          Paper.intAverage b g (N c) (x c)| ≤ a₀ * F.card := by
        have := (key.trans hα)
        rw [inv_mul_le_iff₀ hFc] at this
        linarith
      exact key2
  have hθK : K * θ = a₀ * Real.exp (-p) := by
    have h1 : θ = Real.exp (-p) * (Real.exp (Real.log (K / a₀)))⁻¹ := by
      rw [hθ, neg_add, Real.exp_add, Real.exp_neg (Real.log _)]
    rw [h1, Real.exp_log (by positivity)]
    field_simp
  have hfin : K * θ * J.card ≤ a₀ * ∑ c, w c := by
    rw [hθK, mul_assoc]
    exact mul_le_mul_of_nonneg_left hW ha₀.le
  refine ⟨?_, ?_⟩
  · have : (1 + ∏ i, B i) * θ * J.card = K * θ * J.card := rfl
    rw [mul_assoc] at *
    linarith [hmain]
  · have : (1 + ∏ i, B i) * θ * J.card = K * θ * J.card := rfl
    rw [mul_assoc] at *
    linarith [hfin]

end MultilinearJumps

end
