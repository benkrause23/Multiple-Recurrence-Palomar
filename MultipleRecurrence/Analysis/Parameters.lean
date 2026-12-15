module

public import MultipleRecurrence.Analysis.DescentTree
public import MultipleRecurrence.Analysis.DescentValues
public import MultipleRecurrence.Analysis.ParametersPoly
public import Mathlib.Tactic

/-! # The parameter choices of Theorem 8.1

All parameters of the proof of Theorem 8.1 (source lines 776–830) are chosen as explicit functions
of `U = 2 + p + d + B + D + δ⁻¹`, each polynomially bounded in `U` (a `PolyB` function), and the
inequalities required by the proof are verified (`exists_parameters`). -/

@[expose] public section

namespace MultilinearJumps.Progression.Params

theorem PolyB.congr {f g : ℝ → ℝ} (h : PolyB f) (he : ∀ U, 4 ≤ U → f U = g U) : PolyB g := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, hK, fun U hU => by rw [← he U hU]; exact h U hU⟩

/-- Number of start coordinates. -/
noncomputable def tU (m : ℕ) (U : ℝ) : ℕ := ⌈((100 : ℝ) + 4 * m) * U⌉₊

/-- Number of levels. -/
noncomputable def LvU (m : ℕ) (U : ℝ) : ℕ :=
  1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + tU m U)⌉₊

/-- Trials per batch. -/
noncomputable def RtU (m : ℕ) (U : ℝ) : ℕ := ⌈(10 : ℝ) ^ 6 * (m : ℝ) ^ 2 * U ^ 10⌉₊

/-- Upper bound for the number of coefficient values. -/
noncomputable def PuU (m : ℕ) (U : ℝ) : ℕ :=
  (2 + m ^ 2 * (RtU m U + 1)) * (m ^ 3 + 1) ^ LvU m U

/-- The quantity whose logarithm controls `J`. -/
noncomputable def ZU (m : ℕ) (U : ℝ) : ℝ :=
  m * (PuU m U : ℝ) ^ tU m U * (3 * (LvU m U : ℝ) * PuU m U) ^ (3 * (m - 1))

/-- Number of batches per level. -/
noncomputable def JU (m : ℕ) (U : ℝ) : ℕ :=
  ⌈3 * Real.log (ZU m U * (3 * (m - 1)).factorial)⌉₊ + 1

/-- Bound for the dimension. -/
noncomputable def rU (m : ℕ) (U : ℝ) : ℕ :=
  ⌈U⌉₊ * m * ((1 + tU m U * PuU m U) ^ (2 * (m - 1)) *
    (1 + LvU m U * JU m U * 2 * PuU m U) ^ (3 * (m - 1)))

/-- Bound for the records per label. -/
noncomputable def P1U (m : ℕ) (U : ℝ) : ℕ :=
  m * (⌈U⌉₊ * ⌈U⌉₊ * m *
    ((m + 1) ^ LvU m U * (1 + LvU m U * JU m U * 2 * PuU m U) ^ (3 * (m - 1))))

/-- The separation gap. -/
noncomputable def G0U (m : ℕ) (Csep : ℝ) (U : ℝ) : ℕ :=
  ⌈(U + ((rU m U + (rU m U + 1) * P1U m U : ℕ) : ℝ)) ^ Csep⌉₊

/-- Number of steps. -/
noncomputable def AU (m : ℕ) (U : ℝ) : ℕ := ⌈(100 : ℝ) * m * U ^ 3⌉₊ + 1

variable {m : ℕ}

theorem polyB_t : PolyB (fun U => (tU m U : ℝ)) :=
  (((PolyB.const (by positivity : (0 : ℝ) ≤ 100 + 4 * m)).mul PolyB.id).ceil).congr
    (fun U _ => rfl)

theorem polyB_two_add_t : PolyB (fun U => 2 + (tU m U : ℝ)) :=
  (PolyB.const (by norm_num : (0 : ℝ) ≤ 2)).add polyB_t

theorem polyB_Lv (hm : 2 ≤ m) : PolyB (fun U => (LvU m U : ℝ)) := by
  have hm1 : (0 : ℝ) ≤ 2 * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 := (polyB_two_add_t (m := m)).log (fun U _ => by
    have : (0 : ℝ) ≤ tU m U := by positivity
    linarith)
  have h2 := (((PolyB.const hm1).mul h1).ceil).add (PolyB.const zero_le_one)
  refine (h2.add (PolyB.const zero_le_one)).mono (fun U _ => by positivity) (fun U hU => ?_)
  unfold LvU
  push_cast
  linarith

theorem polyB_pow_Lv (hm : 2 ≤ m) (c : ℕ) (hc : 1 ≤ c) :
    PolyB (fun U => (c : ℝ) ^ LvU m U) := by
  have hm1 : (0 : ℝ) ≤ 2 * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc'
  have h1 := (polyB_two_add_t (m := m)).rpow (e := 2 * ((m : ℝ) - 1) * Real.log c)
    (by positivity)
  refine ((PolyB.const (by positivity : (0 : ℝ) ≤ (c : ℝ) ^ 2)).mul h1).mono
    (fun U _ => by positivity) (fun U hU => ?_)
  have ht : (0 : ℝ) ≤ tU m U := by positivity
  have hy : 0 ≤ 2 * ((m : ℝ) - 1) * Real.log (2 + tU m U) :=
    mul_nonneg hm1 (Real.log_nonneg (by linarith))
  have hL : (LvU m U : ℝ) ≤ 2 + 2 * ((m : ℝ) - 1) * Real.log (2 + tU m U) := by
    have := Nat.ceil_lt_add_one hy
    unfold LvU; push_cast; linarith
  rw [← Real.rpow_natCast]
  calc (c : ℝ) ^ (LvU m U : ℝ)
      ≤ (c : ℝ) ^ (2 + 2 * ((m : ℝ) - 1) * Real.log (2 + tU m U)) :=
        Real.rpow_le_rpow_of_exponent_le hc' hL
    _ = (c : ℝ) ^ 2 * (2 + tU m U : ℝ) ^ (2 * ((m : ℝ) - 1) * Real.log c) := by
        rw [Real.rpow_add (by linarith), Real.rpow_two]
        congr 1
        rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
        congr 1; ring

theorem polyB_Rt : PolyB (fun U => (RtU m U : ℝ)) :=
  (((PolyB.const (by positivity : (0 : ℝ) ≤ 10 ^ 6 * (m : ℝ) ^ 2)).mul
    (PolyB.id.pow 10)).ceil).congr (fun U _ => by unfold RtU; ring_nf)

theorem polyB_Pu (hm : 2 ≤ m) : PolyB (fun U => (PuU m U : ℝ)) := by
  have h1 := (PolyB.const (by positivity : (0 : ℝ) ≤ 2)).add
    ((PolyB.const (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)).mul
      ((polyB_Rt (m := m)).add (PolyB.const zero_le_one)))
  have h2 := polyB_pow_Lv hm (m ^ 3 + 1) (by omega)
  exact (h1.mul h2).congr (fun U _ => by unfold PuU; push_cast; ring)

theorem one_le_Pu (U : ℝ) : 1 ≤ PuU m U := by
  unfold PuU
  have h1 : 1 ≤ 2 + m ^ 2 * (RtU m U + 1) := by omega
  have h2 : 1 ≤ (m ^ 3 + 1) ^ LvU m U := Nat.one_le_pow _ _ (by omega)
  exact Nat.mul_le_mul h1 h2 |>.trans' (by simp)

theorem one_le_Lv (U : ℝ) : 1 ≤ LvU m U := by unfold LvU; omega

theorem polyB_J (hm : 2 ≤ m) : PolyB (fun U => (JU m U : ℝ)) := by
  have hPu : ∀ U : ℝ, (1 : ℝ) ≤ PuU m U := fun U => by exact_mod_cast one_le_Pu U
  have hLv : ∀ U : ℝ, (1 : ℝ) ≤ LvU m U := fun U => by exact_mod_cast one_le_Lv U
  have hm1 : (1 : ℝ) ≤ m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hlogPu := (polyB_Pu hm).log (fun U _ => hPu U)
  have hlogQ := (((PolyB.const (by norm_num : (0 : ℝ) ≤ 3)).mul (polyB_Lv hm)).mul
    (polyB_Pu hm)).log (fun U _ => by nlinarith [hPu U, hLv U])
  have hE : PolyB (fun U => 3 * (Real.log m + tU m U * Real.log (PuU m U) +
      ((3 * (m - 1) : ℕ) : ℝ) * Real.log (3 * (LvU m U : ℝ) * PuU m U) +
      Real.log ((3 * (m - 1)).factorial : ℝ)) + 2) := by
    refine PolyB.add (PolyB.const (by norm_num) |>.mul ?_) (PolyB.const (by norm_num))
    have hf : (1 : ℝ) ≤ ((3 * (m - 1)).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 := (PolyB.const (Real.log_nonneg hm1)).add ((polyB_t (m := m)).mul hlogPu)
    have h2 := h1.add ((PolyB.const (by positivity : (0 : ℝ) ≤ ((3 * (m - 1) : ℕ) : ℝ))).mul hlogQ)
    exact h2.add (PolyB.const (Real.log_nonneg hf))
  refine hE.mono (fun U _ => by positivity) (fun U hU => ?_)
  have hm0 : (0 : ℝ) < m := by linarith
  have hP := hPu U
  have hL := hLv U
  have hk : (0 : ℝ) < ((3 * (m - 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hlog : Real.log (ZU m U * ((3 * (m - 1)).factorial : ℝ)) =
      Real.log m + tU m U * Real.log (PuU m U) +
      ((3 * (m - 1) : ℕ) : ℝ) * Real.log (3 * (LvU m U : ℝ) * PuU m U) +
      Real.log ((3 * (m - 1)).factorial : ℝ) := by
    unfold ZU
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h0 : 0 ≤ Real.log (ZU m U * ((3 * (m - 1)).factorial : ℝ)) := by
    unfold ZU
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ (PuU m U : ℝ) ^ tU m U := one_le_pow₀ hP
    have h2 : (1 : ℝ) ≤ (3 * (LvU m U : ℝ) * PuU m U) ^ (3 * (m - 1)) :=
      one_le_pow₀ (by nlinarith)
    have h3 : (1 : ℝ) ≤ ((3 * (m - 1)).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have := mul_le_mul hm1 h1 zero_le_one hm0.le
    have := mul_le_mul (by simpa using this) h2 zero_le_one (by positivity)
    nlinarith
  have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ 3 * Real.log (ZU m U *
    ((3 * (m - 1)).factorial : ℝ)))
  unfold JU
  rw [Nat.cast_add, Nat.cast_one]
  rw [hlog] at hc ⊢
  linarith

theorem polyB_ceilU : PolyB (fun U => (⌈U⌉₊ : ℝ)) := PolyB.id.ceil

theorem polyB_JB (hm : 2 ≤ m) :
    PolyB (fun U => (1 + (LvU m U : ℝ) * JU m U * 2 * PuU m U)) :=
  (PolyB.const zero_le_one).add
    ((((polyB_Lv hm).mul (polyB_J hm)).mul (PolyB.const (by norm_num : (0 : ℝ) ≤ 2))).mul
      (polyB_Pu hm))

theorem polyB_r (hm : 2 ≤ m) : PolyB (fun U => (rU m U : ℝ)) := by
  have h1 := (PolyB.const zero_le_one).add ((polyB_t (m := m)).mul (polyB_Pu hm))
  have h2 := ((polyB_ceilU.mul (PolyB.const (Nat.cast_nonneg m))).mul
    ((h1.pow (2 * (m - 1))).mul ((polyB_JB hm).pow (3 * (m - 1)))))
  exact h2.congr (fun U _ => by unfold rU; push_cast; ring)

theorem polyB_P1 (hm : 2 ≤ m) : PolyB (fun U => (P1U m U : ℝ)) := by
  have h1 := (polyB_pow_Lv hm (m + 1) (by omega)).mul ((polyB_JB hm).pow (3 * (m - 1)))
  have h2 := (PolyB.const (Nat.cast_nonneg m : (0 : ℝ) ≤ m)).mul
    (((polyB_ceilU.mul polyB_ceilU).mul (PolyB.const (Nat.cast_nonneg m))).mul h1)
  exact h2.congr (fun U _ => by unfold P1U; push_cast; ring)

theorem polyB_G0 (hm : 2 ≤ m) {Csep : ℝ} (hC : 0 ≤ Csep) :
    PolyB (fun U => (G0U m Csep U : ℝ)) := by
  have h1 := PolyB.id.add ((polyB_r (m := m) hm).add (((polyB_r (m := m) hm).add
    (PolyB.const zero_le_one)).mul (polyB_P1 hm)))
  have h2 := (h1.rpow hC).ceil
  exact h2.congr (fun U _ => by unfold G0U; push_cast; ring_nf)

theorem polyB_A : PolyB (fun U => (AU m U : ℝ)) := by
  have h1 := (((PolyB.const (by positivity : (0 : ℝ) ≤ 100 * m)).mul (PolyB.id.pow 3)).ceil).add
    (PolyB.const zero_le_one)
  exact h1.congr (fun U _ => by unfold AU; push_cast; ring_nf)

theorem two_pow_t (U : ℝ) (hU : 4 ≤ U) :
    Real.exp ((50 + 2 * m) * U) ≤ (2 : ℝ) ^ tU m U := by
  have ht : ((100 : ℝ) + 4 * m) * U ≤ tU m U := Nat.le_ceil _
  rw [← Real.rpow_natCast]
  calc Real.exp ((50 + 2 * m) * U) ≤ Real.exp (Real.log 2 * (((100 : ℝ) + 4 * m) * U)) := by
        apply Real.exp_le_exp.mpr
        have := Real.log_two_gt_d9
        have h0 : (0 : ℝ) ≤ ((100 : ℝ) + 4 * m) * U := by positivity
        nlinarith
    _ = (2 : ℝ) ^ (((100 : ℝ) + 4 * m) * U) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
    _ ≤ (2 : ℝ) ^ (tU m U : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht

theorem big_lt (U : ℝ) (hU : 4 ≤ U) :
    4 * 10 ^ 8 * (m : ℝ) ^ 5 * U ^ 14 * Real.exp (3 * U) < Real.exp ((50 + 2 * m) * U) := by
  have h1 : (4 : ℝ) * 10 ^ 8 ≤ Real.exp 25 := by
    have h : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have : (2.7 : ℝ) ^ 25 ≤ Real.exp 1 ^ 25 := pow_le_pow_left₀ (by norm_num) h 25
    rw [← Real.exp_nat_mul] at this
    norm_num at this ⊢
    linarith
  have h2 : (m : ℝ) ^ 5 ≤ Real.exp (5 * m) := by
    have : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
    calc (m : ℝ) ^ 5 ≤ Real.exp m ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg m) this 5
      _ = Real.exp (5 * m) := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : U ^ 14 ≤ Real.exp (14 * U) := by
    have : U ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
    calc U ^ 14 ≤ Real.exp U ^ 14 := pow_le_pow_left₀ (by linarith) this 14
      _ = Real.exp (14 * U) := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have h5 : (4 : ℝ) * 10 ^ 8 * (m : ℝ) ^ 5 * U ^ 14 * Real.exp (3 * U) ≤
      Real.exp 25 * Real.exp (5 * m) * Real.exp (14 * U) * Real.exp (3 * U) := by
    gcongr
  have h6 : Real.exp 25 * Real.exp (5 * m) * Real.exp (14 * U) * Real.exp (3 * U) =
      Real.exp (25 + 5 * m + 14 * U + 3 * U) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
  refine lt_of_le_of_lt (h5.trans h6.le) (Real.exp_lt_exp.mpr ?_)
  nlinarith

theorem start_cond (hm : 1 ≤ m) {p d B D δ N U : ℝ}
    (hU : U = 2 + p + d + B + D + δ⁻¹) (hp : 2 ≤ p) (hd : 1 ≤ d) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hN : N ≤ m * Real.exp p) :
    4 * N * d ^ 2 / (2 ^ tU m U * (δ / (100 * m * d) *
      (δ * Real.exp (-p) / (100 * m * D)) / (d * D)) ^ 2) < 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hU4 : 4 ≤ U := by rw [hU]; linarith
  have hdU : d ≤ U := by rw [hU]; linarith
  have hDU : D ≤ U := by rw [hU]; linarith
  have hδU : δ⁻¹ ≤ U := by rw [hU]; linarith
  have hpU : p ≤ U := by rw [hU]; linarith
  set W : ℝ := 10 ^ 4 * (m : ℝ) ^ 2 * (d * D) ^ 2 * Real.exp p * (δ⁻¹) ^ 2 with hW
  have hWpos : 0 < W := by positivity
  have hQ : (δ / (100 * m * d) * (δ * Real.exp (-p) / (100 * m * D)) / (d * D)) = W⁻¹ := by
    rw [hW, Real.exp_neg]
    field_simp
    norm_num
  have hWle : W ≤ 10 ^ 4 * (m : ℝ) ^ 2 * U ^ 6 * Real.exp p := by
    have h1 : (d * D) ^ 2 ≤ (U * U) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul hdU hDU (by linarith) (by linarith)
    have h2 : (δ⁻¹) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hδi.le hδU 2
    have h3 : 0 < Real.exp p := Real.exp_pos p
    calc W = 10 ^ 4 * (m : ℝ) ^ 2 * Real.exp p * ((d * D) ^ 2 * (δ⁻¹) ^ 2) := by rw [hW]; ring
      _ ≤ 10 ^ 4 * (m : ℝ) ^ 2 * Real.exp p * ((U * U) ^ 2 * U ^ 2) := by gcongr
      _ = _ := by ring
  have hkey : 4 * N * d ^ 2 * W ^ 2 < 2 ^ tU m U := by
    have hNd : 4 * N * d ^ 2 ≤ 4 * (m * Real.exp p) * U ^ 2 := by
      have : d ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) hdU 2
      gcongr
    have hW2 : W ^ 2 ≤ (10 ^ 4 * (m : ℝ) ^ 2 * U ^ 6 * Real.exp p) ^ 2 :=
      pow_le_pow_left₀ hWpos.le hWle 2
    have he : Real.exp p ≤ Real.exp U := Real.exp_le_exp.mpr hpU
    have he0 : 0 < Real.exp p := Real.exp_pos p
    have hp3 : Real.exp p * Real.exp p ^ 2 = Real.exp (3 * p) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hp3' : Real.exp (3 * p) ≤ Real.exp (3 * U) := Real.exp_le_exp.mpr (by linarith)
    calc 4 * N * d ^ 2 * W ^ 2
        ≤ 4 * (m * Real.exp p) * U ^ 2 * (10 ^ 4 * (m : ℝ) ^ 2 * U ^ 6 * Real.exp p) ^ 2 := by
          gcongr
      _ = 4 * 10 ^ 8 * (m : ℝ) ^ 5 * U ^ 14 * (Real.exp p * Real.exp p ^ 2) := by ring
      _ ≤ 4 * 10 ^ 8 * (m : ℝ) ^ 5 * U ^ 14 * Real.exp (3 * U) := by
          rw [hp3]; gcongr
      _ < Real.exp ((50 + 2 * m) * U) := big_lt U hU4
      _ ≤ 2 ^ tU m U := two_pow_t U hU4
  rw [hQ, div_lt_one (by positivity)]
  calc 4 * N * d ^ 2 = 4 * N * d ^ 2 * W ^ 2 * (W⁻¹) ^ 2 := by field_simp
    _ < 2 ^ tU m U * (W⁻¹) ^ 2 := by gcongr

theorem Rt_cond {p d B D δ U : ℝ}
    (hU : U = 2 + p + d + B + D + δ⁻¹) (hp : 2 ≤ p) (hd : 1 ≤ d) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hδ : 0 < δ) :
    100 * d ^ 2 / (δ / (100 * m * d) / (d * D)) ^ 2 ≤ RtU m U := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hdU : d ≤ U := by rw [hU]; linarith
  have hDU : D ≤ U := by rw [hU]; linarith
  have hδU : δ⁻¹ ≤ U := by rw [hU]; linarith
  have hmpos : (m : ℝ) ≠ 0 ∨ (m : ℝ) = 0 := by tauto
  rcases hmpos with hm0 | hm0
  · have h1 : 100 * d ^ 2 / (δ / (100 * m * d) / (d * D)) ^ 2 =
        10 ^ 6 * (m : ℝ) ^ 2 * (d ^ 6 * D ^ 2 * (δ⁻¹) ^ 2) := by
      field_simp
      norm_num
    rw [h1]
    refine le_trans ?_ (Nat.le_ceil _)
    have h2 : d ^ 6 * D ^ 2 * (δ⁻¹) ^ 2 ≤ U ^ 6 * U ^ 2 * U ^ 2 := by
      have a1 : d ^ 6 ≤ U ^ 6 := pow_le_pow_left₀ (by linarith) hdU 6
      have a2 : D ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) hDU 2
      have a3 : (δ⁻¹) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hδi.le hδU 2
      gcongr
    calc 10 ^ 6 * (m : ℝ) ^ 2 * (d ^ 6 * D ^ 2 * (δ⁻¹) ^ 2)
        ≤ 10 ^ 6 * (m : ℝ) ^ 2 * (U ^ 6 * U ^ 2 * U ^ 2) := by gcongr
      _ = 10 ^ 6 * (m : ℝ) ^ 2 * U ^ 10 := by ring
  · have h1 : 100 * d ^ 2 / (δ / (100 * m * d) / (d * D)) ^ 2 = 0 := by
      rw [hm0]; simp
    rw [h1]; exact Nat.cast_nonneg _

theorem J_cond (hm : 2 ≤ m) (U : ℝ) (P₀ : ℕ) (hP : P₀ ≤ PuU m U) :
    1 ≤ JU m U ∧
    ((m * P₀ ^ tU m U * (1 + LvU m U * JU m U * 2 * P₀) ^ (3 * (m - 1)) : ℕ) : ℝ) *
      (1 / 4 : ℝ) ^ JU m U < 1 := by
  have hPu : (1 : ℝ) ≤ PuU m U := by exact_mod_cast one_le_Pu U
  have hLv : (1 : ℝ) ≤ LvU m U := by exact_mod_cast one_le_Lv U
  have hm1 : (1 : ℝ) ≤ m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨by unfold JU; omega, ?_⟩
  have hJ1 : (1 : ℝ) ≤ JU m U := by
    have : 1 ≤ JU m U := by unfold JU; omega
    exact_mod_cast this
  have hP' : (P₀ : ℝ) ≤ PuU m U := by exact_mod_cast hP
  have hP0 : (0 : ℝ) ≤ P₀ := Nat.cast_nonneg _
  have hZ : (1 : ℝ) ≤ ZU m U := by
    unfold ZU
    have h1 : (1 : ℝ) ≤ (PuU m U : ℝ) ^ tU m U := one_le_pow₀ hPu
    have h2 : (1 : ℝ) ≤ (3 * (LvU m U : ℝ) * PuU m U) ^ (3 * (m - 1)) :=
      one_le_pow₀ (by nlinarith)
    have := mul_le_mul hm1 h1 zero_le_one (by linarith)
    have := mul_le_mul (by simpa using this) h2 zero_le_one (by positivity)
    simpa using this
  have hmain := exists_J_aux (ZU m U) hZ (3 * (m - 1))
  have h3 : (1 + (LvU m U : ℝ) * JU m U * 2 * P₀) ≤ 3 * (LvU m U : ℝ) * PuU m U * JU m U := by
    have a : (1 : ℝ) ≤ (LvU m U : ℝ) * PuU m U * JU m U :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hLv hPu) hJ1
    have b : (LvU m U : ℝ) * JU m U * 2 * P₀ ≤ 2 * ((LvU m U : ℝ) * PuU m U * JU m U) := by
      have : (LvU m U : ℝ) * JU m U * P₀ ≤ (LvU m U : ℝ) * JU m U * PuU m U := by gcongr
      nlinarith
    nlinarith
  push_cast
  calc (m : ℝ) * (P₀ : ℝ) ^ tU m U * (1 + (LvU m U : ℝ) * JU m U * 2 * P₀) ^ (3 * (m - 1)) *
        (1 / 4 : ℝ) ^ JU m U
      ≤ (m : ℝ) * (PuU m U : ℝ) ^ tU m U *
        ((3 * (LvU m U : ℝ) * PuU m U) ^ (3 * (m - 1)) * (JU m U : ℝ) ^ (3 * (m - 1))) *
        (1 / 4 : ℝ) ^ JU m U := by
        rw [← mul_pow]
        gcongr
    _ = ZU m U * (JU m U : ℝ) ^ (3 * (m - 1)) * (1 / 4 : ℝ) ^ JU m U := by
        unfold ZU; ring
    _ < 1 := hmain

theorem polyB_F (hm : 2 ≤ m) {Csep : ℝ} (hC : 0 ≤ Csep) :
    PolyB (fun U => 2 * ((AU m U : ℝ) + 1) * (((rU m U + 2) * G0U m Csep U : ℕ) : ℝ) * U) := by
  have h1 := ((PolyB.const (by norm_num : (0 : ℝ) ≤ 2)).mul
    ((polyB_A (m := m)).add (PolyB.const zero_le_one))).mul
    (((polyB_r (m := m) hm).add (PolyB.const (by norm_num : (0 : ℝ) ≤ 2))).mul
      (polyB_G0 hm hC)) |>.mul PolyB.id
  exact h1.congr (fun U _ => by push_cast; ring)

end MultilinearJumps.Progression.Params

namespace MultilinearJumps.Progression

open MultilinearJumps.Descent MultilinearJumps.Progression.Params

variable {m : ℕ}

theorem exists_parameters (b : Fin m → ℤ) (hm : 2 ≤ m) (Csep : ℝ) (hCsep : 1 ≤ Csep) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (p : ℝ) (d : ℕ) (B D δ : ℝ) (N : ℕ), 2 ≤ p → 1 ≤ d → 1 ≤ B → 1 ≤ D →
      0 < δ → δ < 1 → (N : ℝ) ≤ m * Real.exp p →
      ∃ (A t Lv J Rt r P₁ G₀ : ℕ),
        1 ≤ A ∧ 100 * m * d * B / δ ≤ A ∧
        (A : ℝ) ≤ (2 + p + d + B + D + δ⁻¹) ^ C₀ ∧
        4 * (N : ℝ) * d ^ 2 / (2 ^ t * (δ / (100 * m * d) *
          (δ * Real.exp (-p) / (100 * m * D)) / (d * D)) ^ 2) < 1 ∧
        1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + t)⌉₊ ≤ Lv ∧
        100 * (d : ℝ) ^ 2 / (δ / (100 * m * d) / (d * D)) ^ 2 ≤ Rt ∧
        (Rt : ℝ) < (2 + p + d + B + D + δ⁻¹) ^ C₀ ∧
        (∀ a i, ((|b a - b i| : ℤ) : ℝ) < (2 + p + d + B + D + δ⁻¹) ^ C₀) ∧
        ((m * (valSet b Rt Lv).card ^ t *
          (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1)) : ℕ) : ℝ) * (1 / 4) ^ J < 1 ∧
        d * m * ((1 + t * (valSet b Rt Lv).card) ^ (2 * (m - 1)) *
          (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1))) ≤ r ∧
        m * (d * d * m * ((m + 1) ^ Lv *
          (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1)))) ≤ P₁ ∧
        1 ≤ G₀ ∧ (2 + p + d + ((r + (r + 1) * P₁ : ℕ) : ℝ)) ^ Csep ≤ G₀ ∧
        2 * ((A : ℝ) + 1) * (((r + 2) * G₀ : ℕ) : ℝ) * B ≤
          δ * (2 + p + d + B + D + δ⁻¹) ^ C₀ := by
  have hC0 : 0 ≤ Csep := by linarith
  obtain ⟨KA, hKA0, hKA⟩ := polyB_A (m := m)
  obtain ⟨KR, hKR0, hKR⟩ := polyB_Rt (m := m)
  obtain ⟨KF, hKF0, hKF⟩ := polyB_F hm hC0
  set M : ℝ := ∑ a, ∑ i, ((|b a - b i| : ℤ) : ℝ) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun i _ => by positivity))
  obtain ⟨KM, hKM0, hKM⟩ := PolyB.const hM0
  refine ⟨KA + KR + KM + KF + 1, by positivity, ?_⟩
  intro p d B D δ N hp hd hB hD hδ hδ1 hN
  set U : ℝ := 2 + p + d + B + D + δ⁻¹ with hU
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hU4 : 4 ≤ U := by rw [hU]; linarith
  have hU1 : (1 : ℝ) < U := by linarith
  have hdU : (d : ℝ) ≤ U := by rw [hU]; linarith
  have hBU : B ≤ U := by rw [hU]; linarith
  have hδU : δ⁻¹ ≤ U := by rw [hU]; linarith
  have hbase : 2 + p + d ≤ U := by rw [hU]; linarith
  have hexp : ∀ K : ℝ, K ≤ KA + KR + KM + KF + 1 → U ^ K ≤ U ^ (KA + KR + KM + KF + 1) :=
    fun K h => Real.rpow_le_rpow_of_exponent_le hU1.le h
  have hexp' : ∀ K : ℝ, K + 1 ≤ KA + KR + KM + KF + 1 → U ^ K < U ^ (KA + KR + KM + KF + 1) :=
    fun K h => Real.rpow_lt_rpow_of_exponent_lt hU1 (by linarith)
  have hPcard : (valSet b (RtU m U) (LvU m U)).card ≤ PuU m U := by
    unfold PuU; exact card_valSet_le b _ _
  have hdc : d ≤ ⌈U⌉₊ := Nat.cast_le.mp (hdU.trans (Nat.le_ceil U))
  have hbm : ∀ ⦃x : ℝ⦄, 0 ≤ x → x ≤ U → 0 ≤ x := fun x h _ => h
  refine ⟨AU m U, tU m U, LvU m U, JU m U, RtU m U, rU m U, P1U m U, G0U m Csep U, ?_⟩
  refine ⟨by unfold AU; omega, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 100 m d B / δ ≤ A
    have h1 : 100 * (m : ℝ) * d * B / δ = 100 * m * (d * B * δ⁻¹) := by
      rw [div_eq_mul_inv]; ring
    have h2 : (d : ℝ) * B * δ⁻¹ ≤ U ^ 3 := by
      have := mul_le_mul (mul_le_mul hdU hBU (by linarith) (by linarith)) hδU hδi.le
        (by positivity)
      nlinarith
    rw [h1]
    unfold AU
    push_cast
    have := Nat.le_ceil ((100 : ℝ) * m * U ^ 3)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  · exact ((hKA U hU4).2).trans (hexp _ (by linarith))
  · exact start_cond (by omega) hU hp hd' hB hD hδ hN
  · exact Rt_cond hU hp hd' hB hD hδ
  · exact lt_of_le_of_lt (hKR U hU4).2 (hexp' _ (by linarith))
  · intro a i
    have h1 : ((|b a - b i| : ℤ) : ℝ) ≤ M := by
      have := Finset.single_le_sum (f := fun i => ((|b a - b i| : ℤ) : ℝ))
        (fun i _ => by positivity) (Finset.mem_univ i)
      refine this.trans ?_
      exact Finset.single_le_sum (f := fun a => ∑ i, ((|b a - b i| : ℤ) : ℝ))
        (fun a _ => Finset.sum_nonneg (fun i _ => by positivity)) (Finset.mem_univ a)
    exact lt_of_le_of_lt (h1.trans (hKM U hU4).2) (hexp' _ (by linarith))
  · exact (J_cond hm U _ hPcard).2
  · unfold rU
    gcongr
  · unfold P1U
    gcongr
  · unfold G0U
    refine Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos ?_ _)
    have : (0 : ℝ) ≤ ((rU m U + (rU m U + 1) * P1U m U : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have hnn : (0 : ℝ) ≤ 2 + p + d + ((rU m U + (rU m U + 1) * P1U m U : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((rU m U + (rU m U + 1) * P1U m U : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    refine le_trans ?_ (Nat.le_ceil _)
    exact Real.rpow_le_rpow hnn (by linarith) hC0
  · have hF := (hKF U hU4).2
    have hnn : (0 : ℝ) ≤ 2 * ((AU m U : ℝ) + 1) * (((rU m U + 2) * G0U m Csep U : ℕ) : ℝ) := by
      positivity
    have h1 : 2 * ((AU m U : ℝ) + 1) * (((rU m U + 2) * G0U m Csep U : ℕ) : ℝ) * B ≤
        2 * ((AU m U : ℝ) + 1) * (((rU m U + 2) * G0U m Csep U : ℕ) : ℝ) * U :=
      mul_le_mul_of_nonneg_left hBU hnn
    refine h1.trans (hF.trans ?_)
    have hδU1 : 1 ≤ δ * U := by
      have := mul_le_mul_of_nonneg_left hδU hδ.le
      rw [mul_inv_cancel₀ hδ.ne'] at this
      exact this
    have hKF' : KF ≤ KA + KR + KM + KF + 1 - 1 := by linarith
    have h2 : U ^ KF ≤ U ^ (KA + KR + KM + KF + 1 - 1) :=
      Real.rpow_le_rpow_of_exponent_le hU1.le hKF'
    have h3 : U ^ (KA + KR + KM + KF + 1) = U ^ (KA + KR + KM + KF + 1 - 1) * U := by
      rw [← Real.rpow_add_one (by linarith)]; ring_nf
    have h4 : 0 ≤ U ^ (KA + KR + KM + KF + 1 - 1) := Real.rpow_nonneg (by linarith) _
    rw [h3]
    nlinarith

end MultilinearJumps.Progression

end
