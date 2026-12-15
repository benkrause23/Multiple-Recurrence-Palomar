module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MultipleRecurrence.Basecase.Local
public import MultipleRecurrence.Analysis.AllowedRefinements

/-! # The parameter bundle

The statement `exists_par` of the design, for an arbitrary `c₁ > 0`, is false: the field `Par.hη1`
requires `η ≤ 1`, whereas `η = c₁ ε² e^{-10p}` is unbounded in `c₁`. The proof below establishes the
statement under the additional hypothesis `c₁ ≤ 1` (the only case used: `c₁ = c1 ≤ 1`, see
`c1_le_one`), as `exists_par_of_le_one`. -/

@[expose] public section

namespace MultilinearJumps
namespace BasecaseSetup
namespace W59B

lemma V_pow_mono {V : ℝ} (hV : 1 ≤ V) {n m : ℕ} (h : n ≤ m) : V ^ n ≤ V ^ m :=
  pow_le_pow_right₀ hV h

lemma log_inv_le {x L : ℝ} (hx : 0 < x) (h : x⁻¹ ≤ Real.exp L) : Real.log (1 / x) ≤ L := by
  rw [one_div]
  exact (Real.log_le_iff_le_exp (inv_pos.2 hx)).2 h

lemma eta_le_one {c₁ p ε η : ℝ} (hc₁1 : c₁ ≤ 1) (hp0 : 0 ≤ p) (hε : 0 < ε)
    (hε1 : ε < 1) (hη' : η = c₁ * ε ^ 2 * Real.exp (-(10 * p))) : η ≤ 1 := by
  have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1.le
  have h2 : Real.exp (-(10 * p)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : c₁ * ε ^ 2 ≤ 1 * 1 := mul_le_mul hc₁1 h1 (by positivity) zero_le_one
  rw [hη']
  calc c₁ * ε ^ 2 * Real.exp (-(10 * p)) ≤ 1 * 1 :=
        mul_le_mul (by linarith) h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

lemma kappa_le_one {p η κ : ℝ} (hp0 : 0 ≤ p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hκ' : κ = (η * Real.exp (-p) / 100) ^ (1 / (1 - (1 / 4 : ℝ)))) : κ ≤ 1 := by
  have hX0 : 0 < η * Real.exp (-p) / 100 := by positivity
  have hX1 : η * Real.exp (-p) / 100 ≤ 1 := by
    have h1 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : η * Real.exp (-p) ≤ 1 := by
      calc η * Real.exp (-p) ≤ 1 * 1 := mul_le_mul hη1 h1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    linarith
  rw [hκ']; exact Real.rpow_le_one hX0.le hX1 (by norm_num)

lemma kappa_eta {p η κ : ℝ} (hX0 : 0 < η * Real.exp (-p) / 100)
    (hκ' : κ = (η * Real.exp (-p) / 100) ^ (1 / (1 - (1 / 4 : ℝ)))) :
    κ ^ (1 - CellPair.theta) = η * Real.exp (-p) / 100 := by
  rw [hκ', ← Real.rpow_mul hX0.le]
  have : 1 / (1 - (1 / 4 : ℝ)) * (1 - CellPair.theta) = 1 := by
    unfold CellPair.theta; norm_num
  rw [this, Real.rpow_one]

lemma b_ge {p β κ B₀ b : ℝ} {R : ℕ} (hp0 : 0 ≤ p) (hβ : 0 < β) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hB₀ : B₀ = ((R : ℝ) + 1) * (32 / κ) ^ R)
    (hb : b = 2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p)) : 2 * p ≤ b := by
  rw [hb]
  have hκi : 1 ≤ 32 / κ := by rw [le_div_iff₀ hκ0]; linarith
  have hpow : 1 ≤ (32 / κ) ^ R := one_le_pow₀ hκi
  have hR1 : (1:ℝ) ≤ (R : ℝ) + 1 := by have : (0:ℝ) ≤ R := Nat.cast_nonneg R; linarith
  have hB1 : 1 ≤ B₀ := by rw [hB₀]; exact one_le_mul_of_one_le_of_one_le hR1 hpow
  have hlog : 0 ≤ Real.log (2 * B₀) := Real.log_nonneg (by linarith)
  have : 0 ≤ β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p) := by
    have := inv_nonneg.2 hβ.le
    positivity
  linarith

end W59B

open MultilinearJumps.AllowedRefinements in
/-- The `Par` bundle from the parameter relations (`main_step` of `allowed_refinements_exist` with
`c₀ := c0`, `c₃ := c3`, `StopParams`), under the extra hypothesis `c₁ ≤ 1`. -/
theorem exists_par_of_le_one (c₁ : ℝ) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) : ∃ Cp : ℕ,
    ∀ p β ε : ℝ, 2 ≤ p → 0 < β → β ≤ 1 → 0 < ε → ε < 1 → ∀ γ η κ b B₀ : ℝ, ∀ R : ℕ,
      StopParams c₁ p β ε γ η κ b B₀ R →
      ∃ par : Par, par.p = p ∧ par.β = β ∧ par.ε = ε ∧ par.b = b ∧ par.η = η ∧ par.κ = κ ∧
        PolyBdd par R Cp := by
  have hc0 : (0:ℝ) < c0 := by unfold c0; norm_num
  have hc3 : (0:ℝ) < c3 := by unfold c3; norm_num
  obtain ⟨n1, h1⟩ := (PB.var_p)
  obtain ⟨n2, h2⟩ := pb_lbd hc₁
  obtain ⟨n3, h3⟩ := pb_leta hc₁
  obtain ⟨n4, h4⟩ := pb_lkap hc₁
  obtain ⟨n5, h5⟩ := pb_e2d hc0 hc₁ hc3
  obtain ⟨n6, h6⟩ := ((PB.const (by norm_num : (0:ℝ) ≤ 2)).mul pb_r0d).mul (pb_e1d hc0 hc₁)
  obtain ⟨n7, h7⟩ := pb_rbd hc₁
  obtain ⟨n8, h8⟩ := (PB.const (by norm_num : (0:ℝ) ≤ 400000)).mul (PB.var_einv.pow 2)
  refine ⟨n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8, ?_⟩
  intro p β ε hp hβ hβ1 hε hε1 γ η κ b B₀ R hS
  obtain ⟨hγ, hη, hκ, hR, hB₀, hb⟩ := hS
  have hok : Ok p ε β := ⟨hp, hβ, hβ1, hε, hε1⟩
  have hV := hok.six_le
  have hκ' : κ = (η * Real.exp (-p) / 100) ^ (1 / (1 - (1 / 4 : ℝ))) := by
    rw [hκ]; rfl
  have hp0 : 0 ≤ p := by linarith
  have hη' : η = c₁ * ε ^ 2 * Real.exp (-(10 * p)) := by rw [hη, hγ]
  obtain ⟨hη0, hηinv⟩ := eta_facts hc₁ hε hη'
  have hLη0 : 0 ≤ Leta c₁ p ε := by
    have := inv_nonneg.2 hc₁.le
    have := inv_nonneg.2 hε.le
    unfold Leta; linarith
  obtain ⟨hκ0, hκinv⟩ := kappa_facts hp0 hη0 hηinv hLη0 hκ'
  have hLκ0 : 0 ≤ Lkap c₁ p ε := by unfold Lkap; linarith
  have hRle := R_le R hc₁ hp0 hε hγ hR
  have hlogB : Real.log (2 * B₀) ≤ LBd c₁ p ε := by
    rw [hB₀]
    exact log_two_B0_le R hRle hκ0 hκinv hLκ0
  have hbL : b ≤ Lbd c₁ p ε β := b_le hp0 hβ hβ1 hlogB hb
  obtain ⟨j, ζ, hj1, hjle, hζ0, hζ1, hζle, r1, r2, r3, r4⟩ :=
    main_step hc₁ hc0 hc3 hok (γ := γ) (η := η) (κ := κ) (B₀ := B₀) (b := b)
      (M := (c0 * κ)⁻¹) (δ := ε / 20) (c₂ := (ε / 20) ^ 2 / 1000) (R := R)
      (R₀ := ⌈32 / (ε / 20) ^ 2⌉₊) hγ hη hκ' hR hB₀ hb rfl rfl rfl rfl
  obtain ⟨hc₂0, hc₂1, hc₂inv, hJc⟩ := c2_facts hε hε1 (rfl : ε / 20 = ε / 20) rfl
  have hR0 := R₀_le ⌈32 / (ε / 20) ^ 2⌉₊ hε (rfl : ε / 20 = ε / 20) rfl
  have hc2e : ((ε / 20) ^ 2 / 1000)⁻¹ = 400000 * (ε⁻¹) ^ 2 := by
    field_simp; norm_num
  -- the remaining fields of `Par`
  have hη1 : η ≤ 1 := W59B.eta_le_one hc₁1 hp0 hε hε1 hη'
  have hX0 : 0 < η * Real.exp (-p) / 100 := by positivity
  have hκ1 : κ ≤ 1 := W59B.kappa_le_one hp0 hη0 hη1 hκ'
  have hκη : κ ^ (1 - CellPair.theta) = η * Real.exp (-p) / 100 := W59B.kappa_eta hX0 hκ'
  have hb2 : 2 * p ≤ b := W59B.b_ge hp0 hβ hκ0 hκ1 hB₀ hb
  let par : Par := ⟨p, β, ε, b, η, κ, ζ, (c0 * κ)⁻¹, ε / 20, (ε / 20) ^ 2 / 1000, j,
    ⌈32 / (ε / 20) ^ 2⌉₊, hp, hβ, hβ1, hε, hε1, hb2, hη0, hη1, hκ0, hκ1, hκη, rfl, rfl, rfl,
    rfl, hj1, hζ0, hζ1, r1, r2, r3, r4⟩
  refine ⟨par, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hV1 : (1:ℝ) ≤ 2 + p + ε⁻¹ + β⁻¹ := by linarith
  have hVe : par.V = 2 + p + ε⁻¹ + β⁻¹ := rfl
  have m : ∀ (n : ℕ) {x : ℝ}, x ≤ (2 + p + ε⁻¹ + β⁻¹) ^ n →
      n ≤ n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 →
        x ≤ par.V ^ (n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8) :=
    fun _ _ hx hn => by rw [hVe]; exact hx.trans (W59B.V_pow_mono hV1 hn)
  have e1 := (h1 p ε β hok).2
  have e2 := (h2 p ε β hok).2
  have e3 := (h3 p ε β hok).2
  have e4 := (h4 p ε β hok).2
  have e5 := (h5 p ε β hok).2
  have e6 := (h6 p ε β hok).2
  have e7 := (h7 p ε β hok).2
  have e8 := (h8 p ε β hok).2
  have hc₂1' : (2 * ⌈32 / (ε / 20) ^ 2⌉₊ * j : ℝ) ≤ 2 * R0d ε * E1d c0 c₁ p ε β := by
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have hR00 : (0:ℝ) ≤ ⌈32 / (ε / 20) ^ 2⌉₊ := Nat.cast_nonneg _
    have := mul_le_mul hR0 hjle hj0 (le_trans hR00 hR0)
    linarith
  refine ⟨m n1 e1 (by omega), m n2 (hbL.trans e2) (by omega),
    m n3 ((W59B.log_inv_le hη0 hηinv).trans e3) (by omega),
    m n4 ((W59B.log_inv_le hκ0 hκinv).trans e4) (by omega), m n5 (hζle.trans e5) (by omega),
    m n6 (hc₂1'.trans e6) (by omega), m n7 (hRle.trans e7) (by omega),
    m n8 ((le_of_eq hc2e).trans e8) (by omega)⟩


/-- The design statement `exists_par` is false for large `c₁` (here `c₁ = 10^12`): `Par.hη1` needs
`η ≤ 1`, but `η = c₁ ε² e^{-10p}`; `StopParams` imposes no bound on `c₁`. -/
theorem not_exists_par_large_c₁ : ¬ ∃ Cp : ℕ,
    ∀ p β ε : ℝ, 2 ≤ p → 0 < β → β ≤ 1 → 0 < ε → ε < 1 → ∀ γ η κ b B₀ : ℝ, ∀ R : ℕ,
      StopParams (10 ^ 12) p β ε γ η κ b B₀ R →
      ∃ par : Par, par.p = p ∧ par.β = β ∧ par.ε = ε ∧ par.b = b ∧ par.η = η ∧ par.κ = κ ∧
        PolyBdd par R Cp := by
  rintro ⟨Cp, h⟩
  obtain ⟨par, -, -, -, -, hη, -⟩ := h 2 1 (1/2) le_rfl one_pos (le_refl _) (by norm_num)
    (by norm_num)
    ((10:ℝ)^12 * (1/2)^2) ((10:ℝ)^12 * (1/2)^2 * Real.exp (-(10*2)))
    ((((10:ℝ)^12 * (1/2)^2 * Real.exp (-(10*2))) * Real.exp (-2) / 100) ^
      (1 / (1 - CellPair.theta)))
    _ _ ⌈12 * 2 / ((10:ℝ)^12 * (1/2)^2)⌉₊ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 := par.hη1
  rw [hη] at h1
  have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have h20 : Real.exp 20 < 3 ^ 20 := by
    have : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num)
  have h3 : Real.exp (-(10*2)) = (Real.exp 20)⁻¹ := by rw [← Real.exp_neg]; norm_num
  rw [h3] at h1
  have hp := Real.exp_pos 20
  rw [← div_eq_mul_inv, div_le_one hp] at h1
  nlinarith

end BasecaseSetup
end MultilinearJumps

end
