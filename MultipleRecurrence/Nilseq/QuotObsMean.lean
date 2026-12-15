module

public import Mathlib.Algebra.BigOperators.Expect
public import MultipleRecurrence.Nilseq.ResidueCount
public import MultipleRecurrence.Nilseq.SlowTime

/-! # Property N4 layer: quotient observations, the means of the probe

The last assertion of `motion_quotient_observations'`: if the probe function `P` equals `1_{v ≡ ω₀
(r)} F_χ(E₀ Φ R Γ)`, then its means on the two time boxes differ by at least `ρ/(4 r³)`
(`mean_main`): the replacement `E → E₀` costs at most `ρ/8` in each conditional mean
(`motion_slow_time_replacement`), and the residue proportions are `r⁻³(1 + O(η))`, `η ≤ ρ/16`. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators NNReal

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

universe u

namespace MultilinearJumps.Nilseq
namespace W67A

theorem prod_close (a b c ε : ℝ) (hε : ε ≤ 1) (ha : |a - 1| ≤ ε) (hb : |b - 1| ≤ ε)
    (hc : |c - 1| ≤ ε) : |a * b * c - 1| ≤ 7 * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans ha
  have hb2 : |b| ≤ 2 := by
    have := abs_le.mp hb; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hc2 : |c| ≤ 2 := by
    have := abs_le.mp hc; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have e : a * b * c - 1 = (a - 1) * b * c + (b - 1) * c + (c - 1) := by ring
  rw [e]
  calc _ ≤ |(a - 1) * b * c + (b - 1) * c| + |c - 1| := abs_add_le _ _
    _ ≤ |(a - 1) * b * c| + |(b - 1) * c| + |c - 1| := by gcongr; exact abs_add_le _ _
    _ ≤ ε * 2 * 2 + ε * 2 + ε := by
        rw [abs_mul, abs_mul, abs_mul]
        gcongr
    _ = 7 * ε := by ring

theorem final_arith (ρ r3 q₀ q₁ η : ℝ) (c₀ c₁ c₀' c₁' : ℂ) (hρ0 : 0 < ρ) (hr3 : 0 < r3)
    (hη : η ≤ ρ / 16)
    (hq₀ : |q₀ * r3 - 1| ≤ η) (hq₁ : |q₁ * r3 - 1| ≤ η)
    (hc₀ : ‖c₀‖ ≤ 1) (hc₁ : ‖c₁‖ ≤ 1) (hc₀' : ‖c₀ - c₀'‖ ≤ ρ / 8) (hc₁' : ‖c₁ - c₁'‖ ≤ ρ / 8)
    (hc₁'b : ‖c₁'‖ ≤ 1) (hdiff : ρ ≤ ‖c₀ - c₁‖) :
    ρ / (4 * r3) ≤ ‖(q₀ : ℂ) * c₀' - (q₁ : ℂ) * c₁'‖ := by
  have hρ2 : ρ ≤ 2 := by
    refine hdiff.trans ((norm_sub_le _ _).trans ?_); linarith
  have hu : 3 * ρ / 4 ≤ ‖c₀' - c₁'‖ := by
    have : ‖c₀ - c₁‖ ≤ ‖c₀ - c₀'‖ + ‖c₀' - c₁'‖ + ‖c₁' - c₁‖ := by
      calc ‖c₀ - c₁‖ = ‖(c₀ - c₀') + (c₀' - c₁') + (c₁' - c₁)‖ := by congr 1; ring
        _ ≤ ‖(c₀ - c₀') + (c₀' - c₁')‖ + ‖c₁' - c₁‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    rw [norm_sub_rev c₁' c₁] at this
    linarith
  have hq₀' : (1 - η) / r3 ≤ q₀ := by
    rw [div_le_iff₀ hr3]; have := abs_le.mp hq₀; linarith [this.1]
  have hq₀'' : q₀ ≤ (1 + η) / r3 := by
    rw [le_div_iff₀ hr3]; have := abs_le.mp hq₀; linarith [this.2]
  have hq₁' : (1 - η) / r3 ≤ q₁ := by
    rw [div_le_iff₀ hr3]; have := abs_le.mp hq₁; linarith [this.1]
  have hq₁'' : q₁ ≤ (1 + η) / r3 := by
    rw [le_div_iff₀ hr3]; have := abs_le.mp hq₁; linarith [this.2]
  have hq0pos : 0 ≤ q₀ := le_trans (div_nonneg (by linarith) hr3.le) hq₀'
  have hqd : |q₀ - q₁| ≤ 2 * η / r3 := by
    rw [abs_le]
    constructor
    · have : q₀ - q₁ ≥ ((1 - η) - (1 + η)) / r3 := by
        rw [sub_div]; linarith
      have e : ((1 - η) - (1 + η)) / r3 = -(2 * η / r3) := by ring
      linarith
    · have : q₀ - q₁ ≤ ((1 + η) - (1 - η)) / r3 := by
        rw [sub_div]; linarith
      have e : ((1 + η) - (1 - η)) / r3 = 2 * η / r3 := by ring
      linarith
  have e : (q₀ : ℂ) * c₀' - (q₁ : ℂ) * c₁' = (q₀ : ℂ) * (c₀' - c₁') + ((q₀ - q₁ : ℝ) : ℂ) * c₁' := by
    push_cast; ring
  have h1 : q₀ * ‖c₀' - c₁'‖ - |q₀ - q₁| ≤ ‖(q₀ : ℂ) * c₀' - (q₁ : ℂ) * c₁'‖ := by
    rw [e]
    have h2 : ‖(q₀ : ℂ) * (c₀' - c₁')‖ = q₀ * ‖c₀' - c₁'‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0pos]
    have h3 : ‖((q₀ - q₁ : ℝ) : ℂ) * c₁'‖ ≤ |q₀ - q₁| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ |q₀ - q₁| * 1 := mul_le_mul_of_nonneg_left hc₁'b (abs_nonneg _)
        _ = _ := mul_one _
    have := norm_sub_norm_le ((q₀ : ℂ) * (c₀' - c₁')) (-(((q₀ - q₁ : ℝ) : ℂ) * c₁'))
    rw [norm_neg] at this
    have h4 := norm_add_le ((q₀ : ℂ) * (c₀' - c₁')) (((q₀ - q₁ : ℝ) : ℂ) * c₁')
    have h5 : ‖(q₀ : ℂ) * (c₀' - c₁')‖ ≤ ‖(q₀ : ℂ) * (c₀' - c₁') + ((q₀ - q₁ : ℝ) : ℂ) * c₁'‖ +
        ‖((q₀ - q₁ : ℝ) : ℂ) * c₁'‖ := by
      have := norm_sub_le ((q₀ : ℂ) * (c₀' - c₁') + ((q₀ - q₁ : ℝ) : ℂ) * c₁') (((q₀ - q₁ : ℝ) : ℂ) * c₁')
      rw [add_sub_cancel_right] at this
      linarith
    linarith
  have h6 : (1 - η) / r3 * (3 * ρ / 4) ≤ q₀ * ‖c₀' - c₁'‖ :=
    mul_le_mul hq₀' hu (by positivity) hq0pos
  have h7 : ρ / (4 * r3) ≤ (1 - η) / r3 * (3 * ρ / 4) - 2 * η / r3 := by
    have : (1 - η) / r3 * (3 * ρ / 4) - 2 * η / r3 = ((1 - η) * (3 * ρ / 4) - 2 * η) / r3 := by
      field_simp
    rw [this, show ρ / (4 * r3) = (ρ / 4) / r3 by field_simp]
    apply div_le_div_of_nonneg_right _ hr3.le
    nlinarith
  linarith


theorem expect_ite_eq {ι : Type*} (B : Finset ι) (c : ι → Prop) [DecidablePred c]
    (f : ι → ℂ) :
    𝔼 v ∈ B, (if c v then f v else 0) =
      (((B.filter c).card : ℝ) / (B.card : ℝ) : ℝ) * 𝔼 v ∈ B.filter c, f v := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · have hc : (B.card : ℂ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, ← Finset.card_smul_expect, nsmul_eq_mul]
    push_cast
    field_simp

section Res
variable {r : ℕ} [NeZero r]

theorem wt_close (a : ℤ) (ℓ : ℕ) (N : Fin 2 → ℕ) (ω : Var → ZMod r) (hℓ : 0 < ℓ) {T₀ : ℕ}
    (hT : 0 < T₀) (h0 : T₀ ≤ N 0) (h1 : T₀ ≤ N 1)
    (hε : (r : ℝ) / ℓ + r / T₀ ≤ 1) :
    |W62A.wt r a ℓ N ω * (r : ℝ) ^ 3 - 1| ≤ 7 * ((r : ℝ) / ℓ + r / T₀) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hT' : (0 : ℝ) < T₀ := by exact_mod_cast hT
  have hN0 : 0 < N 0 := lt_of_lt_of_le hT h0
  have hN1 : 0 < N 1 := lt_of_lt_of_le hT h1
  have hN0' : (0 : ℝ) < N 0 := by exact_mod_cast hN0
  have hN1' : (0 : ℝ) < N 1 := by exact_mod_cast hN1
  have key : ∀ (a' : ℤ) (n : ℕ) (hn : 0 < n) (c : ZMod r),
      |(r : ℝ) * ((W62A.resCount r a' n c : ℝ) / n) - 1| ≤ r / n := by
    intro a' n hn c
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := W62A.abs_ratio_sub_le (r := r) a' n hn c
    have e : (r : ℝ) * ((W62A.resCount r a' n c : ℝ) / n) - 1 =
        (r : ℝ) * ((W62A.resCount r a' n c : ℝ) / n - 1 / r) := by field_simp
    rw [e, abs_mul, abs_of_pos hr]
    calc (r : ℝ) * |(W62A.resCount r a' n c : ℝ) / n - 1 / r| ≤ r * (1 / n) :=
          mul_le_mul_of_nonneg_left h hr.le
      _ = r / n := by ring
  have hlT : ∀ n : ℕ, T₀ ≤ n → (r : ℝ) / n ≤ r / T₀ := fun n hn =>
    div_le_div_of_nonneg_left hr.le hT' (by exact_mod_cast hn)
  have hpos1 : (0 : ℝ) ≤ r / ℓ := by positivity
  have hpos2 : (0 : ℝ) ≤ r / T₀ := by positivity
  have ha := (key a ℓ hℓ (ω 0)).trans (by linarith : (r : ℝ) / ℓ ≤ (r : ℝ) / ℓ + r / T₀)
  have hb := (key 1 (N 0) hN0 (ω 1)).trans ((hlT _ h0).trans (by linarith : (r : ℝ) / T₀ ≤ (r : ℝ) / ℓ + r / T₀))
  have hc := (key 1 (N 1) hN1 (ω 2)).trans ((hlT _ h1).trans (by linarith : (r : ℝ) / T₀ ≤ (r : ℝ) / ℓ + r / T₀))
  have := prod_close _ _ _ _ hε ha hb hc
  rw [W62A.wt_eq]
  convert this using 2
  ring

end Res


theorem mean_main (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (t : ℝ), 2 ≤ t → D.GeometryComplexityLE t →
      ∀ (q : AMap D.filtration) (S T₀ : ℕ) (a' : ℤ) (ℓ' r : ℕ) (ω₀ : Var → ZMod r)
        (Fχ : D.Space → ℂ) (ρ : ℝ) (N : Fin 2 → Fin 2 → ℕ) (m : ℕ) (U : MGSub D.filtration)
        (Sp : Splitting D.basis (sides S T₀) (Real.exp t) m U q) (P : (Var → ℤ) → ℂ),
        1 ≤ r → (r : ℝ) ≤ Real.exp t → (∀ b i, T₀ ≤ N b i ∧ N b i ≤ 2 * T₀) →
        0 ≤ a' → a' + ℓ' ≤ S → Real.exp (-3 * t) / 200 * S ≤ ℓ' →
        Real.exp ((t + C) ^ C) ≤ T₀ → Real.exp ((t + C) ^ C) ≤ S →
        ObsRegular D (Real.exp t) (fun _ => Fχ) → Real.exp (-t) ≤ ρ →
        Real.exp ((t + C) ^ C) * Sp.E.visible D.basis (sides S T₀) ≤ ρ / 8 →
        ρ ≤ ‖condMean r ω₀ Fχ q (motionBox a' ℓ' (N 0)) - condMean r ω₀ Fχ q (motionBox a' ℓ' (N 1))‖ →
        (∀ v, P v = if (fun i => (v i : ZMod r)) = ω₀ then
          Fχ ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v) else 0) →
        ρ / (4 * (r : ℝ) ^ 3) ≤
          ‖(𝔼 v ∈ motionBox a' ℓ' (N 0), P v) - 𝔼 v ∈ motionBox a' ℓ' (N 1), P v‖ := by
  obtain ⟨Cs, hCs, hst⟩ := motion_slow_time_replacement.{u} (s + 1)
  let X : Polynomial ℕ := Polynomial.X
  let Pl : Polynomial ℕ := (X + Polynomial.C Cs) ^ Cs + 6 * X + 16
  obtain ⟨C, hC, hbud⟩ := exists_natPolynomial_eval_budget Pl
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D t ht hD q S T₀ a' ℓ' r ω₀ Fχ ρ N m U Sp P hr hrt hN ha' haS hℓ' hT hS hreg hρ
    hvis hdiff hP
  have : NeZero r := ⟨by omega⟩
  have ht0 : 0 ≤ t := by linarith
  have hbudT := hbud t ht0
  simp only [Pl, X, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_ofNat] at hbudT
  push_cast at hbudT
  set X0 : ℝ := (t + C) ^ C with hX0
  have hX1 : (t + Cs) ^ Cs + 6 * t + 16 ≤ X0 := by rw [hX0]; linarith
  have hCsR : (0 : ℝ) ≤ (t + Cs) ^ Cs := by positivity
  have hX5 : 5 * t + 16 ≤ X0 := by linarith
  have hX2 : t + (t + Cs) ^ Cs ≤ X0 := by linarith
  have hS1 : (1 : ℝ) ≤ S := (Real.one_le_exp (by linarith)).trans hS
  have hT1 : (1 : ℝ) ≤ T₀ := (Real.one_le_exp (by linarith)).trans hT
  have hSn : 1 ≤ S := by exact_mod_cast hS1
  have hTn : 1 ≤ T₀ := by exact_mod_cast hT1
  have hSpos : (0 : ℝ) < S := by linarith
  have hTpos : (0 : ℝ) < T₀ := by linarith
  have hℓpos : (0 : ℝ) < ℓ' := lt_of_lt_of_le (by positivity) hℓ'
  have hℓn : 0 < ℓ' := by exact_mod_cast hℓpos
  have hρpos : 0 < ρ := lt_of_lt_of_le (Real.exp_pos _) hρ
  -- Lipschitz constant of Fχ
  let κ : ℝ≥0 := Real.toNNReal (Real.exp t)
  have hκ : (κ : ℝ) = Real.exp t := Real.coe_toNNReal _ (Real.exp_pos t).le
  have hFb : ∀ x, ‖Fχ x‖ ≤ 1 := fun x => hreg.1 0 ⟨le_rfl, zero_le_one⟩ x
  have hFlip : letI := D.metricSpace; LipschitzWith κ Fχ := by
    let := D.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hreg.2.dist_le_mul (0, x) ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩ (0, y)
      ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩
    simpa [Prod.dist_eq, hκ, Real.toNNReal_of_nonneg (Real.exp_pos t).le, κ] using h
  -- replacing E by E₀ costs at most ρ/8 pointwise
  have hA1 : ∀ i, 1 ≤ sides S T₀ i := by
    intro i; fin_cases i <;> simp [sides, hS1, hT1]
  have hrepl : ∀ b : Fin 2, ∀ v ∈ motionBox a' ℓ' (N b),
      ‖Fχ (q.point D v) - Fχ ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v)‖ ≤ ρ / 8 := by
    intro b v hv
    rw [W62A.mem_motionBox] at hv
    obtain ⟨hv0a, hv0b, hv1a, hv1b, hv2a, hv2b⟩ := hv
    have hcoord : ∀ i, 0 ≤ v i ∧ (v i : ℝ) ≤ 2 * sides S T₀ i := by
      intro i
      fin_cases i
      · refine ⟨by simpa using ha'.trans hv0a, ?_⟩
        have : v 0 ≤ S := by omega
        simp only [sides, Fin.zero_eta, Matrix.cons_val_zero]
        have : (v 0 : ℝ) ≤ S := by exact_mod_cast this
        linarith
      · refine ⟨by simp; omega, ?_⟩
        have h1 : v 1 ≤ 2 * (T₀ : ℤ) := by have := (hN b 0).2; omega
        have h2 : (v 1 : ℝ) ≤ 2 * T₀ := by exact_mod_cast h1
        simpa [sides] using h2
      · refine ⟨by simp; omega, ?_⟩
        have h1 : v 2 ≤ 2 * (T₀ : ℤ) := by have := (hN b 1).2; omega
        have h2 : (v 2 : ℝ) ≤ 2 * T₀ := by exact_mod_cast h1
        simpa [sides] using h2
    have hd := hst D t ht hD (sides S T₀) hA1 U q m Sp v hcoord
    let := D.metricSpace
    have h1 := hFlip.dist_le_mul (q.point D v) ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v)
    rw [Complex.dist_eq] at h1
    have hvis0 := ClosureAux.visible_nonneg D.basis (sides S T₀) Sp.E
    calc ‖Fχ (q.point D v) - Fχ ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v)‖
        ≤ κ * dist (q.point D v) ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v) := h1
      _ ≤ Real.exp t * (Real.exp ((t + Cs) ^ Cs) * Sp.E.visible D.basis (sides S T₀)) := by
          rw [hκ]; exact mul_le_mul_of_nonneg_left hd (Real.exp_pos t).le
      _ = Real.exp (t + (t + Cs) ^ Cs) * Sp.E.visible D.basis (sides S T₀) := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp X0 * Sp.E.visible D.basis (sides S T₀) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hX2) hvis0
      _ ≤ ρ / 8 := hvis
  have hmean : ∀ b : Fin 2, ‖condMean r ω₀ Fχ q (motionBox a' ℓ' (N b)) -
      𝔼 v ∈ (motionBox a' ℓ' (N b)).filter (fun v => (fun i => (v i : ZMod r)) = ω₀),
        Fχ ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v)‖ ≤ ρ / 8 := by
    intro b
    unfold condMean
    rw [← Finset.expect_sub_distrib]
    exact W62A.norm_expect_le_of_forall _ _ (by positivity) fun v hv =>
      hrepl b v (Finset.mem_filter.mp hv).1
  have hnorm1 : ∀ (B : Finset (Var → ℤ)) (f : (Var → ℤ) → ℂ), (∀ v, ‖f v‖ ≤ 1) → ‖𝔼 v ∈ B, f v‖ ≤ 1 :=
    fun B f hf => W62A.norm_expect_le_of_forall _ _ zero_le_one fun v _ => hf v
  have hc1 : ∀ b : Fin 2, ‖condMean r ω₀ Fχ q (motionBox a' ℓ' (N b))‖ ≤ 1 := fun b =>
    hnorm1 _ _ fun v => hFb _
  have hc1' : ∀ b : Fin 2, ‖𝔼 v ∈ (motionBox a' ℓ' (N b)).filter (fun v => (fun i => (v i : ZMod r)) = ω₀),
        Fχ ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v)‖ ≤ 1 := fun b => hnorm1 _ _ fun v => hFb _
  have hprobe : ∀ b : Fin 2, 𝔼 v ∈ motionBox a' ℓ' (N b), P v =
      ((W62A.wt r a' ℓ' (N b) ω₀ : ℝ) : ℂ) *
        𝔼 v ∈ (motionBox a' ℓ' (N b)).filter (fun v => (fun i => (v i : ZMod r)) = ω₀),
          Fχ ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v) := by
    intro b
    have h1 : 𝔼 v ∈ motionBox a' ℓ' (N b), P v = 𝔼 v ∈ motionBox a' ℓ' (N b),
        (if (fun i => (v i : ZMod r)) = ω₀ then Fχ ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v) else 0) :=
      Finset.expect_congr rfl fun v _ => hP v
    rw [h1]
    exact expect_ite_eq (motionBox a' ℓ' (N b)) (fun v => (fun i => (v i : ZMod r)) = ω₀)
      (fun v => Fχ ((Sp.E.timeFree * Sp.Φ * Sp.R).point D v))
  -- the residue proportions
  have hε : 7 * ((r : ℝ) / ℓ' + r / T₀) ≤ ρ / 16 ∧ (r : ℝ) / ℓ' + r / T₀ ≤ 1 := by
    have hexp16 : (22512 : ℝ) ≤ Real.exp 16 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : Real.exp 16 = Real.exp 1 ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (22512 : ℝ) ≤ 2 ^ 16 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 16
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hSexp : Real.exp X0 ≤ S := hS
    have e1 : (r : ℝ) / ℓ' ≤ 200 * Real.exp (4 * t - X0) := by
      rw [div_le_iff₀ hℓpos]
      have h1 : Real.exp (X0 - 3 * t) / 200 ≤ ℓ' := by
        refine le_trans ?_ hℓ'
        have : Real.exp (X0 - 3 * t) = Real.exp X0 * Real.exp (-3 * t) := by
          rw [← Real.exp_add]; ring_nf
        rw [this]
        have := mul_le_mul_of_nonneg_right hSexp (Real.exp_pos (-3 * t)).le
        linarith
      calc (r : ℝ) ≤ Real.exp t := hrt
        _ = 200 * Real.exp (4 * t - X0) * (Real.exp (X0 - 3 * t) / 200) := by
            have h200 : 200 * Real.exp (4 * t - X0) * (Real.exp (X0 - 3 * t) / 200) =
                Real.exp (4 * t - X0) * Real.exp (X0 - 3 * t) := by field_simp
            rw [h200, ← Real.exp_add]; congr 1; ring
        _ ≤ 200 * Real.exp (4 * t - X0) * ℓ' := by
            apply mul_le_mul_of_nonneg_left h1; positivity
    have e2 : (r : ℝ) / T₀ ≤ Real.exp (t - X0) := by
      rw [div_le_iff₀ hTpos]
      calc (r : ℝ) ≤ Real.exp t := hrt
        _ = Real.exp (t - X0) * Real.exp X0 := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (t - X0) * T₀ := mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le
    have e3 : Real.exp (t - X0) ≤ Real.exp (4 * t - X0) := Real.exp_le_exp.mpr (by linarith)
    have e4 : Real.exp (4 * t - X0) ≤ Real.exp (-t) * Real.exp (-16) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have e5 : Real.exp (-16) ≤ 1 / 22512 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp16
    have e6 : Real.exp (-t) ≤ 1 := by simpa using Real.exp_le_exp.mpr (by linarith : -t ≤ 0)
    have hsum : (r : ℝ) / ℓ' + r / T₀ ≤ 201 * (Real.exp (-t) * Real.exp (-16)) := by linarith
    have hexpt0 : 0 < Real.exp (-t) := Real.exp_pos _
    have hexp160 : 0 < Real.exp (-16) := Real.exp_pos _
    constructor
    · have h7 : 7 * ((r : ℝ) / ℓ' + r / T₀) ≤ 7 * (201 * (Real.exp (-t) * Real.exp (-16))) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      have : 7 * (201 * (Real.exp (-t) * Real.exp (-16))) ≤ Real.exp (-t) / 16 := by
        have := mul_le_mul_of_nonneg_left e5 hexpt0.le
        nlinarith
      linarith
    · have : 201 * (Real.exp (-t) * Real.exp (-16)) ≤ 1 := by
        have h1 : Real.exp (-t) * Real.exp (-16) ≤ 1 * (1 / 22512) :=
          mul_le_mul e6 e5 hexp160.le (by norm_num)
        linarith
      linarith
  obtain ⟨hε1, hε2⟩ := hε
  have hwt : ∀ b : Fin 2, |W62A.wt r a' ℓ' (N b) ω₀ * (r : ℝ) ^ 3 - 1| ≤
      7 * ((r : ℝ) / ℓ' + r / T₀) := fun b =>
    wt_close a' ℓ' (N b) ω₀ hℓn (by omega) (hN b 0).1 (hN b 1).1 hε2
  have hr3 : (0 : ℝ) < (r : ℝ) ^ 3 := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  rw [hprobe 0, hprobe 1]
  exact final_arith ρ ((r : ℝ) ^ 3) (W62A.wt r a' ℓ' (N 0) ω₀) (W62A.wt r a' ℓ' (N 1) ω₀)
    (7 * ((r : ℝ) / ℓ' + r / T₀)) _ _ _ _ hρpos hr3 hε1 (hwt 0) (hwt 1) (hc1 0) (hc1 1)
    (hmean 0) (hmean 1) (hc1' 1) hdiff


end W67A
end MultilinearJumps.Nilseq

end
