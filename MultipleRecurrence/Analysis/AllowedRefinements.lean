module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Allowed refinements: existence of `j` and `ζ`
Appendix A of the source: for the parameter choices `γ, η, κ, R, B₀, b, M, δ, c₂, R₀`, there are
`j` and `ζ` with `j` and `log (1/ζ)` polynomial in `V = 2 + p + ε⁻¹ + β⁻¹` satisfying the four
smallness conditions.

The proof has two parts. `choose_j_zeta` constructs `j, ζ` from abstract upper bounds on the
logarithms of the parameters. The parameters are then bounded by polynomials in `V`, using the
predicate `PB` ("polynomially bounded"). -/

@[expose] public section

namespace MultilinearJumps
namespace AllowedRefinements

/-! ### Polynomial boundedness -/

/-- The admissible parameter range. -/
def Ok (p ε β : ℝ) : Prop := 2 ≤ p ∧ 0 < β ∧ β ≤ 1 ∧ 0 < ε ∧ ε < 1

/-- `f` is nonnegative and bounded by a fixed power of `V = 2 + p + ε⁻¹ + β⁻¹`. -/
def PB (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ p ε β : ℝ, Ok p ε β → 0 ≤ f p ε β ∧ f p ε β ≤ (2 + p + ε⁻¹ + β⁻¹) ^ n

theorem Ok.one_le_einv {p ε β : ℝ} (h : Ok p ε β) : 1 ≤ ε⁻¹ :=
  (one_le_inv₀ h.2.2.2.1).2 h.2.2.2.2.le

theorem Ok.one_le_binv {p ε β : ℝ} (h : Ok p ε β) : 1 ≤ β⁻¹ :=
  (one_le_inv₀ h.2.1).2 h.2.2.1

theorem Ok.six_le {p ε β : ℝ} (h : Ok p ε β) : 6 ≤ 2 + p + ε⁻¹ + β⁻¹ := by
  have := h.one_le_einv
  have := h.one_le_binv
  have := h.1
  linarith

theorem PB.const {c : ℝ} (hc : 0 ≤ c) : PB (fun _ _ _ => c) := by
  obtain ⟨n, hn⟩ := exists_nat_ge c
  refine ⟨n, fun p ε β h => ⟨hc, ?_⟩⟩
  have hV := h.six_le
  calc c ≤ n := hn
    _ ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) n

theorem PB.var_p : PB (fun p _ _ => p) := by
  refine ⟨1, fun p ε β h => ⟨by linarith [h.1], ?_⟩⟩
  have := h.one_le_einv
  have := h.one_le_binv
  rw [pow_one]
  linarith

theorem PB.var_einv : PB (fun _ ε _ => ε⁻¹) := by
  refine ⟨1, fun p ε β h => ⟨by linarith [h.one_le_einv], ?_⟩⟩
  have := h.one_le_binv
  have := h.1
  rw [pow_one]
  linarith

theorem PB.var_binv : PB (fun _ _ β => β⁻¹) := by
  refine ⟨1, fun p ε β h => ⟨by linarith [h.one_le_binv], ?_⟩⟩
  have := h.one_le_einv
  have := h.1
  rw [pow_one]
  linarith

theorem PB.add {f g : ℝ → ℝ → ℝ → ℝ} (hf : PB f) (hg : PB g) :
    PB (fun p ε β => f p ε β + g p ε β) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨n + m + 1, fun p ε β h => ?_⟩
  obtain ⟨hf0, hf1⟩ := hn p ε β h
  obtain ⟨hg0, hg1⟩ := hm p ε β h
  have hV := h.six_le
  generalize 2 + p + ε⁻¹ + β⁻¹ = V at *
  have a1 : V ^ n ≤ V ^ (n + m) := pow_le_pow_right₀ (by linarith) (by omega)
  have a2 : V ^ m ≤ V ^ (n + m) := pow_le_pow_right₀ (by linarith) (by omega)
  have a3 : 0 ≤ V ^ (n + m) := pow_nonneg (by linarith) _
  refine ⟨by linarith, ?_⟩
  calc f p ε β + g p ε β ≤ 2 * V ^ (n + m) := by linarith
    _ ≤ V * V ^ (n + m) := mul_le_mul_of_nonneg_right (by linarith) a3
    _ = V ^ (n + m + 1) := by ring

theorem PB.mul {f g : ℝ → ℝ → ℝ → ℝ} (hf : PB f) (hg : PB g) :
    PB (fun p ε β => f p ε β * g p ε β) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨n + m, fun p ε β h => ?_⟩
  obtain ⟨hf0, hf1⟩ := hn p ε β h
  obtain ⟨hg0, hg1⟩ := hm p ε β h
  refine ⟨mul_nonneg hf0 hg0, ?_⟩
  rw [pow_add]
  exact mul_le_mul hf1 hg1 hg0 (le_trans hf0 hf1)

theorem PB.pow {f : ℝ → ℝ → ℝ → ℝ} (hf : PB f) (k : ℕ) :
    PB (fun p ε β => f p ε β ^ k) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n * k, fun p ε β h => ?_⟩
  obtain ⟨hf0, hf1⟩ := hn p ε β h
  refine ⟨pow_nonneg hf0 _, ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ hf0 hf1 k

/-! ### Exponential helpers -/

theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem exp_neg_le {x L : ℝ} (hx : 0 < x) (h : x⁻¹ ≤ Real.exp L) : Real.exp (-L) ≤ x := by
  rw [Real.exp_neg]
  calc (Real.exp L)⁻¹ ≤ (x⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hx) h
    _ = x := inv_inv x

theorem sq_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp (2 * u) := by
  calc u ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hu (le_exp_self u) 2
    _ = Real.exp (2 * u) := by
      rw [← Real.exp_nat_mul]; norm_num

/-! ### Choice of `j` and `ζ` from logarithmic bounds -/

theorem choose_j_zeta {c₃ b η κ M c₂ Lb Lη Lκ LM Lc Lc3 Jc R0b : ℝ} (R₀ : ℕ)
    (hc₃ : 0 < c₃) (hη : 0 < η) (hκ : 0 < κ) (hM : 0 ≤ M) (hc₂ : 0 < c₂) (hc₂1 : c₂ ≤ 1)
    (hb : b ≤ Lb) (hLb : 0 ≤ Lb) (hLη : η⁻¹ ≤ Real.exp Lη) (hLη0 : 0 ≤ Lη)
    (hLκ : κ⁻¹ ≤ Real.exp Lκ) (hLκ0 : 0 ≤ Lκ) (hLM : M + 1 ≤ Real.exp LM) (hLM0 : 0 ≤ LM)
    (hLc : c₂⁻¹ ≤ Real.exp Lc) (hLc0 : 0 ≤ Lc) (hLc3 : c₃⁻¹ ≤ Real.exp Lc3)
    (hLc30 : 0 ≤ Lc3) (hJc : 2000 / c₂ ^ 2 ≤ Jc) (hR0b : (R₀ : ℝ) ≤ R0b) :
    ∃ (j : ℕ) (ζ : ℝ), 1 ≤ j ∧ (j : ℝ) ≤ Lb + LM + Lη + Jc + 12 ∧ 0 < ζ ∧ ζ ≤ 1 ∧
      Real.log (1 / ζ) ≤ Lc3 + Lη + Lb + Lκ + Lc + 4 * R0b * (Lb + LM + Lη + Jc + 12) * LM ∧
      100 * Real.exp b * (M + 1) * (1 / 2 : ℝ) ^ (2 * j) ≤ η / 100 ∧
      ((1 + c₂ / 2) / (1 + c₂)) ^ (2 * j) ≤ c₂ / 1000 ∧
      Real.exp b * κ ^ (-(2 * (1 / 4 : ℝ))) * ζ ≤ c₃ * η ∧
      M ^ (2 * (2 * R₀ * j)) * ζ ≤ c₃ * c₂ := by
  have hJc0 : 0 ≤ Jc := le_trans (by positivity) hJc
  have hR00 : 0 ≤ R0b := le_trans (Nat.cast_nonneg _) hR0b
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, Lb + LM + Lη + Jc + 10 + 1 ≤ (j : ℝ) ∧
      (j : ℝ) ≤ Lb + LM + Lη + Jc + 10 + 2 := by
    refine ⟨⌈Lb + LM + Lη + Jc + 10⌉₊ + 1, ?_, ?_⟩
    · push_cast
      linarith [Nat.le_ceil (Lb + LM + Lη + Jc + 10)]
    · push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ Lb + LM + Lη + Jc + 10 by linarith)]
  have hjpos : (1 : ℝ) ≤ j := by linarith
  have hj1' : 1 ≤ j := by exact_mod_cast hjpos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 4 * R₀ * j := ⟨_, rfl⟩
  have hnc : (n : ℝ) = 4 * R₀ * j := by rw [hn]; push_cast; ring
  have hn0 : 0 ≤ (n : ℝ) * LM := by positivity
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Lc3 + Lη + Lb + Lκ + Lc + n * LM := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; linarith
  have hexpη : Real.exp (-Lη) ≤ η := exp_neg_le hη hLη
  have hexp3 : Real.exp (-Lc3) ≤ c₃ := exp_neg_le hc₃ hLc3
  have hexpc : Real.exp (-Lc) ≤ c₂ := exp_neg_le hc₂ hLc
  refine ⟨j, Real.exp (-S), hj1', by linarith, Real.exp_pos _,
    Real.exp_le_one_iff.2 (by linarith), ?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, hS, hnc]
    have h1 : (j : ℝ) ≤ Lb + LM + Lη + Jc + 12 := by linarith
    have h2 : 4 * (R₀ : ℝ) * j ≤ 4 * R0b * (Lb + LM + Lη + Jc + 12) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR0b (by norm_num)) h1 (by linarith)
        (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 hLM0
    linarith
  · have h14 : (1 / 2 : ℝ) ^ (2 * j) ≤ Real.exp (-(j : ℝ)) := by
      have e1 : (1 / 2 : ℝ) ^ (2 * j) = (1 / 4) ^ j := by
        rw [pow_mul]; norm_num
      have h4 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have e : Real.exp (-1) = Real.exp (-(1 / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
        rw [e]
        nlinarith
      have e2 : Real.exp (-(j : ℝ)) = Real.exp (-1) ^ j := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [e1, e2]
      exact pow_le_pow_left₀ (by norm_num) h4 j
    have h10 : (10000 : ℝ) ≤ Real.exp 10 := by
      have e : Real.exp 10 = Real.exp (1 / 10) ^ 100 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      have : (1.1 : ℝ) ^ 100 ≤ Real.exp (1 / 10) ^ 100 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 10 : ℝ)]) 100
      linarith [show (10000 : ℝ) ≤ 1.1 ^ 100 by norm_num]
    calc 100 * Real.exp b * (M + 1) * (1 / 2 : ℝ) ^ (2 * j)
        ≤ 100 * Real.exp Lb * Real.exp LM * Real.exp (-(j : ℝ)) := by
          gcongr
      _ = 100 * Real.exp (Lb + LM + -(j : ℝ)) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ η / 100 := by
          have h5 : 10000 * Real.exp (Lb + LM + -(j : ℝ)) ≤ Real.exp (-Lη) := by
            calc 10000 * Real.exp (Lb + LM + -(j : ℝ))
                ≤ Real.exp 10 * Real.exp (Lb + LM + -(j : ℝ)) :=
                  mul_le_mul_of_nonneg_right h10 (Real.exp_pos _).le
              _ = Real.exp (10 + (Lb + LM + -(j : ℝ))) := (Real.exp_add _ _).symm
              _ ≤ Real.exp (-Lη) := Real.exp_le_exp.2 (by linarith)
          linarith
  · have hr : (1 + c₂ / 2) / (1 + c₂) ≤ Real.exp (-(c₂ / 4)) := by
      have h1 : (1 + c₂ / 2) / (1 + c₂) ≤ 1 - c₂ / 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith [Real.add_one_le_exp (-(c₂ / 4))]
    have hr0 : 0 ≤ (1 + c₂ / 2) / (1 + c₂) := by positivity
    calc ((1 + c₂ / 2) / (1 + c₂)) ^ (2 * j) ≤ (Real.exp (-(c₂ / 4))) ^ (2 * j) :=
          pow_le_pow_left₀ hr0 hr _
      _ = Real.exp (-(c₂ * j / 2)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ c₂ / 1000 := by
          rw [← Real.le_log_iff_exp_le (by positivity)]
          have hlog : Real.log (c₂ / 1000) = -Real.log (1000 / c₂) := by
            rw [← Real.log_inv, inv_div]
          have h1 : Real.log (1000 / c₂) ≤ 1000 / c₂ - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          have h2 : 1000 / c₂ ≤ c₂ * j / 2 := by
            rw [div_le_iff₀ hc₂]
            have h3 : 2000 / c₂ ^ 2 ≤ (j : ℝ) := by linarith
            rw [div_le_iff₀ (by positivity)] at h3
            nlinarith
          linarith
  · have hkpow : κ ^ (-(2 * (1 / 4 : ℝ))) ≤ Real.exp Lκ := by
      rcases le_total κ 1 with h | h
      · calc κ ^ (-(2 * (1 / 4 : ℝ))) ≤ κ ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hκ h (by norm_num)
          _ = κ⁻¹ := Real.rpow_neg_one κ
          _ ≤ _ := hLκ
      · calc κ ^ (-(2 * (1 / 4 : ℝ))) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
          _ ≤ _ := Real.one_le_exp hLκ0
    calc Real.exp b * κ ^ (-(2 * (1 / 4 : ℝ))) * Real.exp (-S)
        ≤ Real.exp Lb * Real.exp Lκ * Real.exp (-S) := by
          gcongr
      _ = Real.exp (Lb + Lκ + -S) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-Lc3 + -Lη) := Real.exp_le_exp.2 (by rw [hS]; linarith)
      _ = Real.exp (-Lc3) * Real.exp (-Lη) := Real.exp_add _ _
      _ ≤ c₃ * η := mul_le_mul hexp3 hexpη (Real.exp_pos _).le hc₃.le
  · have e : 2 * (2 * R₀ * j) = n := by rw [hn]; ring
    rw [e]
    have hMe : M ≤ Real.exp LM := by linarith
    calc M ^ n * Real.exp (-S) ≤ Real.exp LM ^ n * Real.exp (-S) := by
          gcongr
      _ = Real.exp (n * LM + -S) := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ Real.exp (-Lc3 + -Lc) := Real.exp_le_exp.2 (by rw [hS]; linarith)
      _ = Real.exp (-Lc3) * Real.exp (-Lc) := Real.exp_add _ _
      _ ≤ c₃ * c₂ := mul_le_mul hexp3 hexpc (Real.exp_pos _).le hc₃.le

/-! ### Logarithmic bounds for the parameters -/

/-- Bound for `log (1/η)`. -/
noncomputable def Leta (c₁ p ε : ℝ) : ℝ := c₁⁻¹ + 2 * ε⁻¹ + 10 * p

/-- Bound for `log (1/κ)`. -/
noncomputable def Lkap (c₁ p ε : ℝ) : ℝ := 2 * (100 + p + Leta c₁ p ε)

/-- Bound for `R`. -/
noncomputable def Rbd (c₁ p ε : ℝ) : ℝ := 12 * c₁⁻¹ * p * (ε⁻¹) ^ 2 + 1

/-- Bound for `log (2 * B₀)`. -/
noncomputable def LBd (c₁ p ε : ℝ) : ℝ := 2 + Rbd c₁ p ε + Rbd c₁ p ε * (32 + Lkap c₁ p ε)

/-- Bound for `b`. -/
noncomputable def Lbd (c₁ p ε β : ℝ) : ℝ := 2 * p + β⁻¹ * (LBd c₁ p ε + 12 * p)

/-- Bound for `log (M + 1)`. -/
noncomputable def LMd (c₀ c₁ p ε : ℝ) : ℝ := c₀⁻¹ + 1 + Lkap c₁ p ε

/-- Bound for `log (1/c₂)`. -/
noncomputable def Lcd (ε : ℝ) : ℝ := 400000 + 2 * ε⁻¹

/-- Bound for `2000 / c₂ ^ 2`. -/
noncomputable def Jcd (ε : ℝ) : ℝ := 2000 * (400000 * (ε⁻¹) ^ 2) ^ 2

/-- Bound for `R₀`. -/
noncomputable def R0d (ε : ℝ) : ℝ := 12800 * (ε⁻¹) ^ 2 + 1

/-- Bound for `j`. -/
noncomputable def E1d (c₀ c₁ p ε β : ℝ) : ℝ :=
  Lbd c₁ p ε β + LMd c₀ c₁ p ε + Leta c₁ p ε + Jcd ε + 12

/-- Bound for `log (1/ζ)`. -/
noncomputable def E2d (c₀ c₁ c₃ p ε β : ℝ) : ℝ :=
  c₃⁻¹ + Leta c₁ p ε + Lbd c₁ p ε β + Lkap c₁ p ε + Lcd ε +
    4 * R0d ε * E1d c₀ c₁ p ε β * LMd c₀ c₁ p ε

theorem eta_facts {c₁ p ε η : ℝ} (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hη : η = c₁ * ε ^ 2 * Real.exp (-(10 * p))) :
    0 < η ∧ η⁻¹ ≤ Real.exp (Leta c₁ p ε) := by
  subst hη
  refine ⟨by positivity, ?_⟩
  have e : (c₁ * ε ^ 2 * Real.exp (-(10 * p)))⁻¹ = c₁⁻¹ * (ε⁻¹) ^ 2 * Real.exp (10 * p) := by
    rw [Real.exp_neg]; field_simp
  rw [e, Leta, Real.exp_add, Real.exp_add]
  have h1 := le_exp_self c₁⁻¹
  have h2 := sq_le_exp (inv_nonneg.2 hε.le)
  exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le) le_rfl
    (Real.exp_pos _).le (by positivity)

theorem kappa_facts {p L η κ : ℝ} (hp : 0 ≤ p) (hη0 : 0 < η) (hηinv : η⁻¹ ≤ Real.exp L)
    (hL : 0 ≤ L) (hκ : κ = (η * Real.exp (-p) / 100) ^ (1 / (1 - (1 / 4 : ℝ)))) :
    0 < κ ∧ κ⁻¹ ≤ Real.exp (2 * (100 + p + L)) := by
  have hX : 0 < η * Real.exp (-p) / 100 := by positivity
  refine ⟨by rw [hκ]; exact Real.rpow_pos_of_pos hX _, ?_⟩
  rw [hκ, ← Real.inv_rpow hX.le]
  have hc : (1 / (1 - (1 / 4 : ℝ))) = 4 / 3 := by norm_num
  rw [hc]
  have hXinv : (η * Real.exp (-p) / 100)⁻¹ ≤ Real.exp (100 + p + L) := by
    have e : (η * Real.exp (-p) / 100)⁻¹ = 100 * Real.exp p * η⁻¹ := by
      rw [Real.exp_neg]; field_simp
    rw [e, Real.exp_add, Real.exp_add]
    have := le_exp_self 100
    gcongr
  calc (η * Real.exp (-p) / 100)⁻¹ ^ (4 / 3 : ℝ)
      ≤ (Real.exp (100 + p + L)) ^ (4 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hXinv (by norm_num)
    _ = Real.exp ((100 + p + L) * (4 / 3)) := (Real.exp_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem log_two_B0_le {κ Lκ Rb : ℝ} (R : ℕ) (hR : (R : ℝ) ≤ Rb) (hκ : 0 < κ)
    (hLκ : κ⁻¹ ≤ Real.exp Lκ) (hLκ0 : 0 ≤ Lκ) :
    Real.log (2 * (((R : ℝ) + 1) * (32 / κ) ^ R)) ≤ 2 + Rb + Rb * (32 + Lκ) := by
  have hpos : 0 < 2 * (((R : ℝ) + 1) * (32 / κ) ^ R) := by positivity
  rw [Real.log_le_iff_le_exp hpos]
  have h32 : 32 / κ ≤ Real.exp (32 + Lκ) := by
    rw [div_eq_mul_inv, Real.exp_add]
    exact mul_le_mul (le_exp_self 32) hLκ (by positivity) (Real.exp_pos _).le
  have hpow : (32 / κ) ^ R ≤ Real.exp (R * (32 + Lκ)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h32 R
  have hR1 : (R : ℝ) + 1 ≤ Real.exp R := by linarith [Real.add_one_le_exp (R : ℝ)]
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc 2 * (((R : ℝ) + 1) * (32 / κ) ^ R)
      ≤ Real.exp 2 * (Real.exp R * Real.exp (R * (32 + Lκ))) :=
        mul_le_mul h2 (mul_le_mul hR1 hpow (by positivity) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 + (R + R * (32 + Lκ))) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right hR (show 0 ≤ 32 + Lκ by linarith)
        linarith)

theorem b_le {p β B₀ b LB : ℝ} (hp : 0 ≤ p) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hB : Real.log (2 * B₀) ≤ LB)
    (hb : b = 2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p)) :
    b ≤ 2 * p + β⁻¹ * (LB + 12 * p) := by
  rw [hb]
  have h1 : (1 + β) * p ≤ 2 * p := by nlinarith
  have := mul_le_mul_of_nonneg_left
    (show Real.log (2 * B₀) + (1 + β) * p + 10 * p ≤ LB + 12 * p by linarith)
    (inv_nonneg.2 hβ.le)
  linarith

theorem M_facts {c₀ κ Lκ M : ℝ} (hc₀ : 0 < c₀) (hκ : 0 < κ) (hLκ : κ⁻¹ ≤ Real.exp Lκ)
    (hLκ0 : 0 ≤ Lκ) (hM : M = (c₀ * κ)⁻¹) :
    0 ≤ M ∧ M + 1 ≤ Real.exp (c₀⁻¹ + 1 + Lκ) := by
  subst hM
  refine ⟨by positivity, ?_⟩
  rw [mul_inv]
  have h1 : c₀⁻¹ * κ⁻¹ ≤ Real.exp c₀⁻¹ * Real.exp Lκ :=
    mul_le_mul (le_exp_self _) hLκ (by positivity) (Real.exp_pos _).le
  have h2 : 1 ≤ Real.exp (c₀⁻¹ + Lκ) :=
    Real.one_le_exp (by have := inv_nonneg.2 hc₀.le; linarith)
  have h3 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc c₀⁻¹ * κ⁻¹ + 1 ≤ Real.exp (c₀⁻¹ + Lκ) + 1 := by rw [Real.exp_add]; linarith
    _ ≤ 2 * Real.exp (c₀⁻¹ + Lκ) := by linarith
    _ ≤ Real.exp 1 * Real.exp (c₀⁻¹ + Lκ) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem c2_facts {ε δ c₂ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : δ = ε / 20)
    (hc₂ : c₂ = δ ^ 2 / 1000) :
    0 < c₂ ∧ c₂ ≤ 1 ∧ c₂⁻¹ ≤ Real.exp (Lcd ε) ∧ 2000 / c₂ ^ 2 ≤ Jcd ε := by
  subst hc₂ hδ
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have : ε ^ 2 ≤ 1 := by nlinarith
    rw [div_pow]
    nlinarith [sq_nonneg ε]
  · have e : ((ε / 20) ^ 2 / 1000)⁻¹ = 400000 * (ε⁻¹) ^ 2 := by
      field_simp; norm_num
    rw [e, Lcd, Real.exp_add]
    exact mul_le_mul (le_exp_self _) (sq_le_exp (inv_nonneg.2 hε.le)) (by positivity)
      (Real.exp_pos _).le
  · apply le_of_eq
    rw [Jcd]
    field_simp
    norm_num

theorem R_le {c₁ p ε γ : ℝ} (R : ℕ) (hc₁ : 0 < c₁) (hp : 0 ≤ p) (hε : 0 < ε)
    (hγ : γ = c₁ * ε ^ 2) (hR : R = ⌈12 * p / γ⌉₊) : (R : ℝ) ≤ Rbd c₁ p ε := by
  have h0 : 0 ≤ 12 * p / γ := by rw [hγ]; positivity
  have := Nat.ceil_lt_add_one h0
  have e : 12 * p / γ = 12 * c₁⁻¹ * p * (ε⁻¹) ^ 2 := by
    rw [hγ]; field_simp
  rw [hR, Rbd, ← e]
  exact_mod_cast this.le

theorem R₀_le {ε δ : ℝ} (R₀ : ℕ) (hε : 0 < ε) (hδ : δ = ε / 20) (hR₀ : R₀ = ⌈32 / δ ^ 2⌉₊) :
    (R₀ : ℝ) ≤ R0d ε := by
  have h0 : 0 ≤ 32 / δ ^ 2 := by positivity
  have := Nat.ceil_lt_add_one h0
  have e : 32 / δ ^ 2 = 12800 * (ε⁻¹) ^ 2 := by
    rw [hδ]; field_simp; norm_num
  rw [hR₀, R0d, ← e]
  exact_mod_cast this.le

/-! ### Polynomial bounds -/

theorem pb_leta {c₁ : ℝ} (hc₁ : 0 < c₁) : PB (fun p ε _ => Leta c₁ p ε) := by
  have h := ((PB.const (inv_nonneg.2 hc₁.le)).add ((PB.const (by norm_num : (0:ℝ) ≤ 2)).mul
    PB.var_einv)).add ((PB.const (by norm_num : (0:ℝ) ≤ 10)).mul PB.var_p)
  exact h

theorem pb_lkap {c₁ : ℝ} (hc₁ : 0 < c₁) : PB (fun p ε _ => Lkap c₁ p ε) :=
  (PB.const (by norm_num : (0:ℝ) ≤ 2)).mul
    (((PB.const (by norm_num : (0:ℝ) ≤ 100)).add PB.var_p).add (pb_leta hc₁))

theorem pb_rbd {c₁ : ℝ} (hc₁ : 0 < c₁) : PB (fun p ε _ => Rbd c₁ p ε) :=
  (((PB.const (by positivity : (0:ℝ) ≤ 12 * c₁⁻¹)).mul PB.var_p).mul
    (PB.var_einv.pow 2)).add (PB.const (by norm_num : (0:ℝ) ≤ 1))

theorem pb_lbigb {c₁ : ℝ} (hc₁ : 0 < c₁) : PB (fun p ε _ => LBd c₁ p ε) :=
  ((PB.const (by norm_num : (0:ℝ) ≤ 2)).add (pb_rbd hc₁)).add
    ((pb_rbd hc₁).mul ((PB.const (by norm_num : (0:ℝ) ≤ 32)).add (pb_lkap hc₁)))

theorem pb_lbd {c₁ : ℝ} (hc₁ : 0 < c₁) : PB (fun p ε β => Lbd c₁ p ε β) :=
  ((PB.const (by norm_num : (0:ℝ) ≤ 2)).mul PB.var_p).add
    (PB.var_binv.mul ((pb_lbigb hc₁).add ((PB.const (by norm_num : (0:ℝ) ≤ 12)).mul PB.var_p)))

theorem pb_lmd {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) : PB (fun p ε _ => LMd c₀ c₁ p ε) :=
  ((PB.const (inv_nonneg.2 hc₀.le)).add (PB.const (by norm_num : (0:ℝ) ≤ 1))).add (pb_lkap hc₁)

theorem pb_lcd : PB (fun _ ε _ => Lcd ε) :=
  (PB.const (by norm_num : (0:ℝ) ≤ 400000)).add
    ((PB.const (by norm_num : (0:ℝ) ≤ 2)).mul PB.var_einv)

theorem pb_jcd : PB (fun _ ε _ => Jcd ε) :=
  (PB.const (by norm_num : (0:ℝ) ≤ 2000)).mul
    (((PB.const (by norm_num : (0:ℝ) ≤ 400000)).mul (PB.var_einv.pow 2)).pow 2)

theorem pb_r0d : PB (fun _ ε _ => R0d ε) :=
  ((PB.const (by norm_num : (0:ℝ) ≤ 12800)).mul (PB.var_einv.pow 2)).add
    (PB.const (by norm_num : (0:ℝ) ≤ 1))

theorem pb_e1d {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    PB (fun p ε β => E1d c₀ c₁ p ε β) :=
  ((((pb_lbd hc₁).add (pb_lmd hc₀ hc₁)).add (pb_leta hc₁)).add pb_jcd).add
    (PB.const (by norm_num : (0:ℝ) ≤ 12))

theorem pb_e2d {c₀ c₁ c₃ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₃ : 0 < c₃) :
    PB (fun p ε β => E2d c₀ c₁ c₃ p ε β) :=
  (((((PB.const (inv_nonneg.2 hc₃.le)).add (pb_leta hc₁)).add (pb_lbd hc₁)).add
    (pb_lkap hc₁)).add pb_lcd).add
    ((((PB.const (by norm_num : (0:ℝ) ≤ 4)).mul pb_r0d).mul (pb_e1d hc₀ hc₁)).mul
      (pb_lmd hc₀ hc₁))

/-! ### Assembly -/

theorem main_step {c₁ c₀ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) (hc₃ : 0 < c₃)
    {p ε β : ℝ} (h : Ok p ε β) {γ η κ B₀ b M δ c₂ : ℝ} {R R₀ : ℕ}
    (hγ : γ = c₁ * ε ^ 2) (hη : η = γ * Real.exp (-(10 * p)))
    (hκ : κ = (η * Real.exp (-p) / 100) ^ (1 / (1 - (1 / 4 : ℝ))))
    (hR : R = ⌈12 * p / γ⌉₊) (hB₀ : B₀ = ((R : ℝ) + 1) * (32 / κ) ^ R)
    (hb : b = 2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p))
    (hM : M = (c₀ * κ)⁻¹) (hδ : δ = ε / 20) (hc₂ : c₂ = δ ^ 2 / 1000)
    (hR₀ : R₀ = ⌈32 / δ ^ 2⌉₊) :
    ∃ (j : ℕ) (ζ : ℝ), 1 ≤ j ∧ (j : ℝ) ≤ E1d c₀ c₁ p ε β ∧ 0 < ζ ∧ ζ ≤ 1 ∧
      Real.log (1 / ζ) ≤ E2d c₀ c₁ c₃ p ε β ∧
      100 * Real.exp b * (M + 1) * (1 / 2 : ℝ) ^ (2 * j) ≤ η / 100 ∧
      ((1 + c₂ / 2) / (1 + c₂)) ^ (2 * j) ≤ c₂ / 1000 ∧
      Real.exp b * κ ^ (-(2 * (1 / 4 : ℝ))) * ζ ≤ c₃ * η ∧
      M ^ (2 * (2 * R₀ * j)) * ζ ≤ c₃ * c₂ := by
  obtain ⟨hp, hβ, hβ1, hε, hε1⟩ := h
  have hp0 : 0 ≤ p := by linarith
  have hη' : η = c₁ * ε ^ 2 * Real.exp (-(10 * p)) := by rw [hη, hγ]
  obtain ⟨hη0, hηinv⟩ := eta_facts hc₁ hε hη'
  have hLη0 : 0 ≤ Leta c₁ p ε := by
    have := inv_nonneg.2 hc₁.le
    have := inv_nonneg.2 hε.le
    unfold Leta; linarith
  obtain ⟨hκ0, hκinv⟩ := kappa_facts hp0 hη0 hηinv hLη0 hκ
  have hLκ0 : 0 ≤ Lkap c₁ p ε := by unfold Lkap; linarith
  have hRle := R_le R hc₁ hp0 hε hγ hR
  have hRd0 : 0 ≤ Rbd c₁ p ε := le_trans (Nat.cast_nonneg _) hRle
  have hlogB : Real.log (2 * B₀) ≤ LBd c₁ p ε := by
    rw [hB₀]
    exact log_two_B0_le R hRle hκ0 hκinv hLκ0
  have hbLb := b_le hp0 hβ hβ1 hlogB hb
  have hbL : b ≤ Lbd c₁ p ε β := hbLb
  obtain ⟨hM0, hMle⟩ := M_facts hc₀ hκ0 hκinv hLκ0 hM
  obtain ⟨hc₂0, hc₂1, hc₂inv, hJc⟩ := c2_facts hε hε1 hδ hc₂
  have hR0 := R₀_le R₀ hε hδ hR₀
  have hLb0 : 0 ≤ Lbd c₁ p ε β := by
    unfold Lbd LBd
    have := inv_nonneg.2 hβ.le
    have : 0 ≤ Rbd c₁ p ε * (32 + Lkap c₁ p ε) := by positivity
    positivity
  have hLM0 : 0 ≤ LMd c₀ c₁ p ε := by
    have := inv_nonneg.2 hc₀.le
    unfold LMd; linarith
  have hLc0 : 0 ≤ Lcd ε := by
    have := inv_nonneg.2 hε.le
    unfold Lcd; linarith
  have hexp3 : c₃⁻¹ ≤ Real.exp c₃⁻¹ := le_exp_self _
  have := inv_nonneg.2 hc₃.le
  exact choose_j_zeta (Lb := Lbd c₁ p ε β) (Lη := Leta c₁ p ε) (Lκ := Lkap c₁ p ε)
    (LM := LMd c₀ c₁ p ε) (Lc := Lcd ε) (Lc3 := c₃⁻¹) (Jc := Jcd ε) (R0b := R0d ε) R₀ hc₃ hη0
    hκ0 hM0 hc₂0 hc₂1 hbL hLb0 hηinv hLη0
    hκinv hLκ0 hMle hLM0 hc₂inv hLc0 hexp3 this hJc hR0

end AllowedRefinements

/-- Graph node `basecase#allowed-refinements`, lines 1189-1203 (constants only; the "permitted
shape" predicate is not defined). `θ = 1/4` is written literally. -/
theorem allowed_refinements_exist {c₁ c₀ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) (hc₃ : 0 < c₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ε β : ℝ, 2 ≤ p → 0 < β → β ≤ 1 → 0 < ε → ε < 1 →
      ∀ (γ η κ B₀ b M δ c₂ : ℝ) (R R₀ : ℕ),
        γ = c₁ * ε ^ 2 → η = γ * Real.exp (-(10 * p)) →
        κ = (η * Real.exp (-p) / 100) ^ (1 / (1 - (1 / 4 : ℝ))) →
        R = ⌈12 * p / γ⌉₊ → B₀ = ((R : ℝ) + 1) * (32 / κ) ^ R →
        b = 2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p) →
        M = (c₀ * κ)⁻¹ → δ = ε / 20 → c₂ = δ ^ 2 / 1000 → R₀ = ⌈32 / δ ^ 2⌉₊ →
        ∃ (j : ℕ) (ζ : ℝ), 1 ≤ j ∧ (j : ℝ) ≤ (2 + p + ε⁻¹ + β⁻¹) ^ C ∧
          0 < ζ ∧ ζ ≤ 1 ∧ Real.log (1 / ζ) ≤ (2 + p + ε⁻¹ + β⁻¹) ^ C ∧
          100 * Real.exp b * (M + 1) * (1 / 2 : ℝ) ^ (2 * j) ≤ η / 100 ∧
          ((1 + c₂ / 2) / (1 + c₂)) ^ (2 * j) ≤ c₂ / 1000 ∧
          Real.exp b * κ ^ (-(2 * (1 / 4 : ℝ))) * ζ ≤ c₃ * η ∧
          M ^ (2 * (2 * R₀ * j)) * ζ ≤ c₃ * c₂ := by
  obtain ⟨n1, h1⟩ := AllowedRefinements.pb_e1d hc₀ hc₁
  obtain ⟨n2, h2⟩ := AllowedRefinements.pb_e2d hc₀ hc₁ hc₃
  refine ⟨((n1 + n2 + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro p ε β hp hβ hβ1 hε hε1 γ η κ B₀ b M δ c₂ R R₀ hγ hη hκ hR hB₀ hb hM hδ hc₂ hR₀
  have hok : AllowedRefinements.Ok p ε β := ⟨hp, hβ, hβ1, hε, hε1⟩
  obtain ⟨j, ζ, hj1, hj, hζ0, hζ1, hlog, r1, r2, r3, r4⟩ :=
    AllowedRefinements.main_step hc₁ hc₀ hc₃ hok hγ hη hκ hR hB₀ hb hM hδ hc₂ hR₀
  have hV := hok.six_le
  rw [Real.rpow_natCast]
  have m1 : (2 + p + ε⁻¹ + β⁻¹) ^ n1 ≤ (2 + p + ε⁻¹ + β⁻¹) ^ (n1 + n2 + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have m2 : (2 + p + ε⁻¹ + β⁻¹) ^ n2 ≤ (2 + p + ε⁻¹ + β⁻¹) ^ (n1 + n2 + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  exact ⟨j, ζ, hj1, hj.trans ((h1 p ε β hok).2.trans m1), hζ0, hζ1,
    hlog.trans ((h2 p ε β hok).2.trans m2), r1, r2, r3, r4⟩

end MultilinearJumps

end
