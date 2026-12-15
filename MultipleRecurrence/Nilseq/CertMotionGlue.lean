module

public import MultipleRecurrence.Nilseq.CertMotionBasic

/-! # Property N4 layer: `cert_motion`, glue lemmas

Real-number inequalities used for the parameter bookkeeping of the induction step, normalization of
the middle factor of a splitting, relaxing the slowness parameter of a splitting, and monotonicity
of `MotionConcl` in its parameter.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace W70A

theorem exp_ten_ge : (1000 : ℝ) ≤ Real.exp 10 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 10

theorem eight_le_exp_three : (8 : ℝ) ≤ Real.exp 3 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (8 : ℝ) ≤ 2 ^ 3 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 3

/-- the proportion of the part `I'` in the interval `I₀` (source: `⌈100 e^{2t}⌉` parts). -/
theorem interval_bound {t t₁ S ℓ₀ ℓ' Kc : ℝ} (ht : 0 ≤ t) (ht1 : 7 * t + 10 ≤ t₁)
    (hKc : Kc ≤ 100 * Real.exp (2 * t) + 1) (hℓ0 : 0 ≤ ℓ')
    (h₁ : Real.exp (-t) * S ≤ ℓ₀)
    (h₂ : ℓ₀ ≤ ℓ' * Kc + Kc) (hS : Real.exp t₁ ≤ S) :
    Real.exp (-3 * t₁) / 200 * S ≤ ℓ' := by
  set x := Real.exp (-t) with hx
  set P := Real.exp (2 * t) with hP
  have hx0 : 0 < x := Real.exp_pos _
  have hx2 : P * x ^ 2 = 1 := by
    rw [hx, hP, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; simp
  have hP1 : 1 ≤ P := Real.one_le_exp (by linarith)
  have hKc' : Kc ≤ 101 * P := by linarith
  have h3 : x * S ≤ (ℓ' + 1) * (101 * P) :=
    calc x * S ≤ ℓ₀ := h₁
      _ ≤ ℓ' * Kc + Kc := h₂
      _ = (ℓ' + 1) * Kc := by ring
      _ ≤ (ℓ' + 1) * (101 * P) := mul_le_mul_of_nonneg_left hKc' (by linarith)
  have h4 : x ^ 3 * S ≤ 101 * (ℓ' + 1) :=
    calc x ^ 3 * S = x ^ 2 * (x * S) := by ring
      _ ≤ x ^ 2 * ((ℓ' + 1) * (101 * P)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 101 * (ℓ' + 1) * (P * x ^ 2) := by ring
      _ = 101 * (ℓ' + 1) := by rw [hx2, mul_one]
  have hx3 : x ^ 3 = Real.exp (-3 * t) := by
    rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hem1 : Real.exp (-1) ≤ 1 / 2 := by
    have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_pos (-1)
    nlinarith
  have hy : Real.exp (-3 * t₁) ≤ x ^ 3 / 2 := by
    have e1 : Real.exp (-3 * t₁) = Real.exp (-3 * t) * Real.exp (-3 * t₁ + 3 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, hx3]
    have e2 : Real.exp (-3 * t₁ + 3 * t) ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr (by linarith)).trans hem1
    have := Real.exp_pos (-3 * t)
    nlinarith
  have hZ : 1000 ≤ x ^ 3 * S := by
    have e1 : Real.exp (t₁ - 3 * t) = Real.exp (-3 * t) * Real.exp t₁ := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp 10 ≤ Real.exp (t₁ - 3 * t) := Real.exp_le_exp.mpr (by linarith)
    have e3 : Real.exp (-3 * t) * Real.exp t₁ ≤ Real.exp (-3 * t) * S :=
      mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le
    rw [hx3]
    linarith [exp_ten_ge]
  have hyS : Real.exp (-3 * t₁) / 200 * S ≤ (x ^ 3 * S) / 400 := by
    have hS0 : 0 ≤ S := (Real.exp_pos _).le.trans hS
    calc Real.exp (-3 * t₁) / 200 * S ≤ (x ^ 3 / 2) / 200 * S := by gcongr
      _ = (x ^ 3 * S) / 400 := by ring
  linarith

theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  nlinarith

/-- the means of `ΠΦ` differ by `ρ / (4 r³) ≥ e^{-T}`. -/
theorem diff_bound {ρ t₁ t r T : ℝ} (hr : 1 ≤ r) (hrt : r ≤ Real.exp t)
    (hρ : Real.exp (-t₁) ≤ ρ) (hT : t₁ + 3 * t + 2 ≤ T) : Real.exp (-T) ≤ ρ / (4 * r ^ 3) := by
  have hr0 : 0 < r := by linarith
  rw [le_div_iff₀ (by positivity)]
  have h1 : r ^ 3 ≤ Real.exp (3 * t) := by
    calc r ^ 3 ≤ Real.exp t ^ 3 := pow_le_pow_left₀ hr0.le hrt 3
      _ = Real.exp (3 * t) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h2 : 4 * r ^ 3 ≤ Real.exp (3 * t + 2) := by
    rw [Real.exp_add]
    nlinarith [four_le_exp_two, Real.exp_pos (3 * t)]
  calc Real.exp (-T) * (4 * r ^ 3) ≤ Real.exp (-T) * Real.exp (3 * t + 2) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (-T + (3 * t + 2)) := by rw [← Real.exp_add]
    _ ≤ Real.exp (-t₁) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ ρ := hρ

/-- the first branch of the dichotomy: a large visible size. -/
theorem vis_bound {ρ v t₁ t₄ B : ℝ} (hρ : Real.exp (-t₁) ≤ ρ)
    (hv : ρ / 8 < Real.exp t₄ * v) (hB : t₁ + t₄ + 3 ≤ B) : (Real.exp B)⁻¹ ≤ v := by
  have he4 := Real.exp_pos t₄
  have h1 : (Real.exp B)⁻¹ = Real.exp (-B) := (Real.exp_neg B).symm
  rw [h1]
  have h2 : Real.exp (-B) * (Real.exp t₄ * 8) ≤ ρ := by
    calc Real.exp (-B) * (Real.exp t₄ * 8) ≤ Real.exp (-B) * (Real.exp t₄ * Real.exp 3) := by
          gcongr; exact eight_le_exp_three
      _ = Real.exp (-B + t₄ + 3) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-t₁) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ ρ := hρ
  by_contra hcon
  rw [not_le] at hcon
  have : Real.exp t₄ * v ≤ Real.exp t₄ * Real.exp (-B) := mul_le_mul_of_nonneg_left hcon.le he4.le
  nlinarith [Real.exp_pos (-B)]

theorem exp_neg_le {t₁ T : ℝ} (hT : 3 * t₁ + 10 ≤ T) : Real.exp (-T) ≤ Real.exp (-3 * t₁) / 200 := by
  have h1 : Real.exp (-T) ≤ Real.exp (-3 * t₁) * Real.exp (-10) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-10) ≤ 1 / 200 := by
    have e1 : Real.exp (-10) * Real.exp 10 = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_pos (-10)
    nlinarith [exp_ten_ge]
  calc Real.exp (-T) ≤ Real.exp (-3 * t₁) * Real.exp (-10) := h1
    _ ≤ Real.exp (-3 * t₁) * (1 / 200) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by ring

section Split
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι] {b : Module.Basis ι ℚ L} {A : Var → ℝ}

/-- the same splitting with a weaker slowness parameter. -/
noncomputable def relax {B B' : ℝ} {m : ℕ} {U : MGSub F} {q : AMap F} (Sp : Splitting b A B m U q)
    (hA : ∀ i, 0 < A i) (hB : B ≤ B') : Splitting b A B' m U q where
  E := Sp.E
  Φ := Sp.Φ
  R := Sp.R
  mul_eq := Sp.mul_eq
  E_norm := Sp.E_norm
  R_norm := Sp.R_norm
  slow := TauAux.isSlow_mono_bound hA Sp.slow hB
  mid := Sp.mid
  rat := Sp.rat

theorem phi_normalized {B : ℝ} {m : ℕ} {U : MGSub F} {q : AMap F} (Sp : Splitting b A B m U q)
    (hq : q.Normalized) : Sp.Φ.Normalized := by
  have h : Sp.Φ = Sp.E⁻¹ * q * Sp.R⁻¹ := by
    have hm := Sp.mul_eq
    calc Sp.Φ = Sp.E⁻¹ * (Sp.E * Sp.Φ * Sp.R) * Sp.R⁻¹ := by group
      _ = Sp.E⁻¹ * q * Sp.R⁻¹ := by rw [hm]
  rw [h]
  exact W66D.normalized_mul (W66D.normalized_mul (W66D.normalized_inv Sp.E_norm) hq)
    (W66D.normalized_inv Sp.R_norm)

end Split

theorem sides_pos {S T₀ : ℕ} (hS : 0 < S) (hT : 0 < T₀) : ∀ i, 0 < sides S T₀ i := by
  intro i; fin_cases i <;> simp [sides, hS, hT]

section Concl
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

/-- `MotionConcl` is monotone in the parameter. -/
theorem motionConcl_mono {B B' : ℝ} {q : AMap D.filtration} {S T₀ : ℕ} (hS : 0 < S) (hT : 0 < T₀)
    (hB : 0 < B) (hBB : B ≤ B') (h : MotionConcl D B q S T₀) : MotionConcl D B' q S T₀ := by
  obtain ⟨m, U, Sp, hm0, hmB, hU, E', hE', hvis⟩ := h
  have hA := sides_pos hS hT
  refine ⟨m, U, relax Sp hA hBB, hm0, hmB.trans hBB, heightLE_mono hU (Real.log_le_log hB hBB),
    E', hE', ?_⟩
  exact (inv_anti₀ hB hBB).trans hvis

end Concl

end W70A

end MultilinearJumps.Nilseq

end
