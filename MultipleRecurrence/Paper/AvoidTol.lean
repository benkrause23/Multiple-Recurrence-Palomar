module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MultipleRecurrence.Paper.AvoidDefs

/-! # Lemma `avoid`: the tolerance arithmetic

`exp_absorb`, `step_eps_prime`, `step_budget`, `step_R0_poly` and `one_slot_tolerances`: the
numerical side of the induction step and of the one-slot case of Lemma `avoid`.  All explicit
tolerances are polynomial in `W = Cstar Q`; the only analytic input is `exp_absorb`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

/-- (D8-iv c) analytic absorption: for fixed `c, m', cst`, `cst W^c (e^q+1)^{m'} e^{-Λ/2} ≤ 1` once
`Cstar` is large, uniformly in `q ≥ 2, K ≥ 1, 0 < ξ < 1` (`Λ = Cstar Q²`, `Q ≥ 6`, `W = Cstar Q`,
`Λ/2 ≥ 3W`, so `W^c e^{m'Q} e^{-3W} ≤ 1` for `W ≥ W₀(c, m', cst)`). -/
theorem exp_absorb (c m' : ℕ) (cst : ℝ) (hcst : 0 ≤ cst) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ Cstar q K ξ : ℝ, Cs ≤ Cstar → 2 ≤ q → 1 ≤ K → 0 < ξ → ξ < 1 →
      cst * (Cstar * (2 + q + K + ξ⁻¹)) ^ c * (Real.exp q + 1) ^ m' *
        Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2) / 2) ≤ 1 := by
  set N : ℝ := cst * (c.factorial : ℝ) * 2 ^ m' with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨max 1 (max (m' : ℝ) N), le_max_left _ _, ?_⟩
  intro Cstar q K ξ hC hq hK hξ0 hξ1
  have hC1 : 1 ≤ Cstar := le_trans (le_max_left _ _) hC
  have hCm : (m' : ℝ) ≤ Cstar := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hCN : N ≤ Cstar := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  set Q : ℝ := 2 + q + K + ξ⁻¹ with hQ
  have hξi : 1 < ξ⁻¹ := one_lt_inv_iff₀.2 ⟨hξ0, hξ1⟩
  have hQ6 : 6 ≤ Q := by rw [hQ]; linarith
  have hqQ : q ≤ Q := by rw [hQ]; linarith [inv_pos.2 hξ0]
  have hW0 : 0 ≤ Cstar * Q := by positivity
  have h1 : (Cstar * Q) ^ c ≤ (c.factorial : ℝ) * Real.exp (Cstar * Q) := by
    have := Real.pow_div_factorial_le_exp (Cstar * Q) hW0 c
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : (Real.exp q + 1) ^ m' ≤ 2 ^ m' * Real.exp (m' * Q) := by
    have : Real.exp q + 1 ≤ 2 * Real.exp Q := by
      have := Real.exp_le_exp.2 hqQ
      have h1 : 1 ≤ Real.exp Q := Real.one_le_exp (by linarith)
      linarith
    calc (Real.exp q + 1) ^ m' ≤ (2 * Real.exp Q) ^ m' :=
          pow_le_pow_left₀ (by positivity) this m'
      _ = 2 ^ m' * Real.exp (m' * Q) := by rw [mul_pow, ← Real.exp_nat_mul]
  have h3 : cst * (Cstar * Q) ^ c * (Real.exp q + 1) ^ m' ≤
      cst * ((c.factorial : ℝ) * Real.exp (Cstar * Q)) * (2 ^ m' * Real.exp (m' * Q)) := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc cst * (Cstar * Q) ^ c * (Real.exp q + 1) ^ m'
        = cst * ((Cstar * Q) ^ c * (Real.exp q + 1) ^ m') := by ring
      _ ≤ cst * ((c.factorial : ℝ) * Real.exp (Cstar * Q) * (2 ^ m' * Real.exp (m' * Q))) :=
          mul_le_mul_of_nonneg_left this hcst
      _ = _ := by ring
  have h4 : cst * ((c.factorial : ℝ) * Real.exp (Cstar * Q)) * (2 ^ m' * Real.exp (m' * Q)) *
      Real.exp (-(Cstar * Q ^ 2) / 2) = N * Real.exp (Cstar * Q + m' * Q - Cstar * Q ^ 2 / 2) := by
    rw [hN, show Cstar * Q + m' * Q - Cstar * Q ^ 2 / 2 =
      Cstar * Q + m' * Q + (-(Cstar * Q ^ 2) / 2) by ring, Real.exp_add, Real.exp_add]
    ring
  have h5 : Cstar * Q + m' * Q - Cstar * Q ^ 2 / 2 ≤ -N := by
    have : Cstar * Q ^ 2 / 2 ≥ 3 * (Cstar * Q) := by nlinarith
    nlinarith
  calc cst * (Cstar * Q) ^ c * (Real.exp q + 1) ^ m' * Real.exp (-(Cstar * Q ^ 2) / 2)
      ≤ cst * ((c.factorial : ℝ) * Real.exp (Cstar * Q)) * (2 ^ m' * Real.exp (m' * Q)) *
        Real.exp (-(Cstar * Q ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = N * Real.exp (Cstar * Q + m' * Q - Cstar * Q ^ 2 / 2) := h4
    _ ≤ N * Real.exp (-N) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) hN0
    _ ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp N]

namespace AvoidTol

section PB


variable {ι : Type*} {W : ι → ℝ} {R : ι → Prop}

/-- `f` is bounded by a power of `W` (and nonnegative) on `R`. -/
def PB (W : ι → ℝ) (R : ι → Prop) (f : ι → ℝ) : Prop :=
  ∃ k : ℕ, ∀ i, R i → 0 ≤ f i ∧ f i ≤ W i ^ k

theorem PB.mono_k {f : ι → ℝ} (hW : ∀ i, R i → 2 ≤ W i) (h : PB W R f) (k' : ℕ) :
    ∃ k ≥ k', ∀ i, R i → 0 ≤ f i ∧ f i ≤ W i ^ k := by
  obtain ⟨k, hk⟩ := h
  refine ⟨max k k', le_max_right _ _, fun i hi => ⟨(hk i hi).1, (hk i hi).2.trans ?_⟩⟩
  exact pow_le_pow_right₀ (by linarith [hW i hi]) (le_max_left _ _)

theorem PB.const (hW : ∀ i, R i → 2 ≤ W i) (c : ℝ) (hc : 0 ≤ c) : PB W R (fun _ => c) := by
  refine ⟨⌈c⌉₊, fun i hi => ⟨hc, ?_⟩⟩
  have h1 : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have h2 : ((⌈c⌉₊ : ℕ) : ℝ) ≤ 2 ^ ⌈c⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) (hW i hi) _))

theorem PB.self (hW : ∀ i, R i → 2 ≤ W i) : PB W R W :=
  ⟨1, fun i hi => ⟨by linarith [hW i hi], by simp⟩⟩

theorem PB.add {f g : ι → ℝ} (hW : ∀ i, R i → 2 ≤ W i) (hf : PB W R f) (hg : PB W R g) :
    PB W R (fun i => f i + g i) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨k', hk'⟩ := hg
  refine ⟨max k k' + 1, fun i hi => ⟨add_nonneg (hk i hi).1 (hk' i hi).1, ?_⟩⟩
  have hw := hW i hi
  have h1 : W i ^ k ≤ W i ^ max k k' := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have h2 : W i ^ k' ≤ W i ^ max k k' := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  have h3 : 0 ≤ W i ^ max k k' := by positivity
  calc f i + g i ≤ W i ^ k + W i ^ k' := add_le_add (hk i hi).2 (hk' i hi).2
    _ ≤ W i ^ max k k' + W i ^ max k k' := add_le_add h1 h2
    _ ≤ W i ^ (max k k' + 1) := by rw [pow_succ]; nlinarith

theorem PB.mul {f g : ι → ℝ} (hW : ∀ i, R i → 2 ≤ W i) (hf : PB W R f) (hg : PB W R g) :
    PB W R (fun i => f i * g i) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨k', hk'⟩ := hg
  refine ⟨k + k', fun i hi => ⟨mul_nonneg (hk i hi).1 (hk' i hi).1, ?_⟩⟩
  rw [pow_add]
  exact mul_le_mul (hk i hi).2 (hk' i hi).2 (hk' i hi).1 (by have := hW i hi; positivity)

theorem PB.pow {f : ι → ℝ} (hf : PB W R f) (n : ℕ) :
    PB W R (fun i => f i ^ n) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k * n, fun i hi => ⟨pow_nonneg (hk i hi).1 _, ?_⟩⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (hk i hi).1 (hk i hi).2 n

theorem PB.max {f g : ι → ℝ} (hW : ∀ i, R i → 2 ≤ W i) (hf : PB W R f) (hg : PB W R g) :
    PB W R (fun i => max (f i) (g i)) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨k', hk'⟩ := hg
  refine ⟨Nat.max k k', fun i hi => ⟨(hk i hi).1.trans (le_max_left _ _), ?_⟩⟩
  have hw := hW i hi
  refine max_le ((hk i hi).2.trans ?_) ((hk' i hi).2.trans ?_)
  · exact pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  · exact pow_le_pow_right₀ (by linarith) (le_max_right _ _)

theorem PB.of_le {f g : ι → ℝ} (hg : PB W R g) (h0 : ∀ i, R i → 0 ≤ f i)
    (h : ∀ i, R i → f i ≤ g i) : PB W R f := by
  obtain ⟨k, hk⟩ := hg
  exact ⟨k, fun i hi => ⟨h0 i hi, (h i hi).trans (hk i hi).2⟩⟩

end PB


/-- The constants fixed before `Cstar`. -/
structure Consts where
  m : ℕ
  C : ℕ
  cb : ℝ
  cC : ℝ
  c₂ : ℝ
  cr : ℝ
  a : ℝ
  μ : ℕ
  hm2 : 2 ≤ m
  hcb : 1 ≤ cb
  hcC : 2 ≤ cC
  hc₂ : 1 ≤ c₂
  hcr : 1 ≤ cr
  ha : 0 < a

/-- The standing regularity hypotheses on the step data. -/
structure Reg (c : Consts) (d : StepData) : Prop where
  dm : d.m = c.m
  dC : d.C = c.C
  dcb : d.cb = c.cb
  dcC : d.cC = c.cC
  dc₂ : d.c₂ = c.c₂
  hCs : 1 ≤ d.Cstar
  hq : 2 ≤ d.q
  hK : 1 ≤ d.K
  hξ0 : 0 < d.ξ
  hξ1 : d.ξ < 1
  hε0 : 0 < d.ε
  hε1 : d.ε < 1
  hεQ : d.ε⁻¹ ≤ d.Q ^ c.a
  hr : 1 ≤ d.r
  hrQ : d.r ≤ c.cr * d.Q
  hMb : 1 ≤ d.Mb
  hMbW : d.Mb ≤ d.W ^ c.μ

variable {c : Consts} {d : StepData}

theorem Reg.Q6 (h : Reg c d) : 6 ≤ d.Q := by
  have : 1 < d.ξ⁻¹ := one_lt_inv_iff₀.2 ⟨h.hξ0, h.hξ1⟩
  unfold StepData.Q
  linarith [h.hq, h.hK]

theorem Reg.QW (h : Reg c d) : d.Q ≤ d.W := by
  have := h.Q6
  unfold StepData.W
  nlinarith [h.hCs]

theorem Reg.W6 (h : Reg c d) : 6 ≤ d.W := h.Q6.trans h.QW

theorem Reg.W2 (h : Reg c d) : 2 ≤ d.W := by linarith [h.W6]

/-- polynomial boundedness of a function of the step data, under the standing hypotheses. -/
def PBd (c : Consts) (f : StepData → ℝ) : Prop := PB StepData.W (Reg c) f

theorem PBd.const (c : Consts) (x : ℝ) (hx : 0 ≤ x) : PBd c (fun _ => x) :=
  PB.const (fun _ h => h.W2) x hx

theorem PBd.W (c : Consts) : PBd c StepData.W := PB.self (fun _ h => h.W2)

theorem PBd.add {f g : StepData → ℝ} (hf : PBd c f) (hg : PBd c g) :
    PBd c (fun d => f d + g d) := PB.add (fun _ h => h.W2) hf hg

theorem PBd.mul {f g : StepData → ℝ} (hf : PBd c f) (hg : PBd c g) :
    PBd c (fun d => f d * g d) := PB.mul (fun _ h => h.W2) hf hg

theorem PBd.pow {f : StepData → ℝ} (hf : PBd c f) (n : ℕ) : PBd c (fun d => f d ^ n) :=
  PB.pow hf n

theorem PBd.max {f g : StepData → ℝ} (hf : PBd c f) (hg : PBd c g) :
    PBd c (fun d => max (f d) (g d)) := PB.max (fun _ h => h.W2) hf hg

theorem PBd.of_le {f g : StepData → ℝ} (hg : PBd c g) (h0 : ∀ d, Reg c d → 0 ≤ f d)
    (h : ∀ d, Reg c d → f d ≤ g d) : PBd c f := PB.of_le hg h0 h

theorem pbd_epsInv (c : Consts) : PBd c (fun d => d.ε⁻¹) := by
  refine ⟨⌈c.a⌉₊, fun d h => ⟨(inv_pos.2 h.hε0).le, ?_⟩⟩
  have hQ1 : 1 ≤ d.Q := by linarith [h.Q6]
  calc d.ε⁻¹ ≤ d.Q ^ c.a := h.hεQ
    _ ≤ d.Q ^ ((⌈c.a⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (Nat.le_ceil c.a)
    _ = d.Q ^ ⌈c.a⌉₊ := Real.rpow_natCast _ _
    _ ≤ d.W ^ ⌈c.a⌉₊ := pow_le_pow_left₀ (by linarith [h.Q6]) h.QW _

theorem pbd_r (c : Consts) : PBd c (fun d => d.r) :=
  ((PBd.const c c.cr (by linarith [c.hcr])).mul (PBd.W c)).of_le
    (fun d h => by linarith [h.hr]) (fun d h => by
      have := h.hrQ
      have := h.QW
      have := c.hcr
      nlinarith)

theorem pbd_Mb (c : Consts) : PBd c (fun d => d.Mb) :=
  ⟨c.μ, fun d h => ⟨by linarith [h.hMb], h.hMbW⟩⟩

theorem pbd_K (c : Consts) : PBd c (fun d => d.K) :=
  (PBd.W c).of_le (fun d h => by linarith [h.hK]) (fun d h => by
    have h1 := h.QW
    have h2 : d.K ≤ d.Q := by
      unfold StepData.Q
      linarith [inv_pos.2 h.hξ0, h.hq]
    linarith)

theorem pbd_rm (c : Consts) : PBd c (fun d => d.r ^ c.m) := (pbd_r c).pow _

theorem pbd_Rt (c : Consts) : PBd c (fun d => (d.Rt : ℝ)) := by
  have hg : PBd c (fun d => (12 * d.r ^ c.m * d.ε⁻¹) ^ 2 + 1) :=
    ((((PBd.const c 12 (by norm_num)).mul (pbd_rm c)).mul (pbd_epsInv c)).pow 2).add
      (PBd.const c 1 (by norm_num))
  refine hg.of_le (fun d _ => Nat.cast_nonneg _) (fun d h => ?_)
  have h1 := (Nat.ceil_lt_add_one (sq_nonneg (12 * d.r ^ d.m / d.ε))).le
  have e : (12 * d.r ^ d.m / d.ε) ^ 2 = (12 * d.r ^ c.m * d.ε⁻¹) ^ 2 := by
    rw [h.dm, div_eq_mul_inv]
  rw [e] at h1
  unfold StepData.Rt
  rw [e]
  exact h1

theorem Reg.A₀_ge (_h : Reg c d) : 1 ≤ d.A₀ := le_max_left _ _

theorem pbd_A₀ (c : Consts) : PBd c (fun d => d.A₀) := by
  have hg : PBd c (fun d => max 1 (12 * (c.m : ℝ) * d.r ^ (c.m + 1) * d.ε⁻¹)) :=
    (PBd.const c 1 (by norm_num)).max
      ((((PBd.const c 12 (by norm_num)).mul (PBd.const c (c.m : ℝ) (Nat.cast_nonneg _))).mul
        ((pbd_r c).pow _)).mul (pbd_epsInv c))
  refine hg.of_le (fun d h => by linarith [h.A₀_ge]) (fun d h => le_of_eq ?_)
  unfold StepData.A₀
  rw [h.dm, div_eq_mul_inv]

theorem pbd_τUinv (c : Consts) : PBd c (fun d => d.τU⁻¹) := by
  have hg : PBd c (fun d => (6 * d.r ^ c.m * d.ε⁻¹) ^ 2) :=
    (((PBd.const c 6 (by norm_num)).mul (pbd_rm c)).mul (pbd_epsInv c)).pow 2
  refine hg.of_le (fun d h => ?_) (fun d h => le_of_eq ?_)
  · unfold StepData.τU
    have := h.hr
    have := h.hε0
    positivity
  · unfold StepData.τU
    rw [← inv_pow, inv_div, h.dm, div_eq_mul_inv]

theorem Reg.τU_pos (h : Reg c d) : 0 < d.τU := by
  unfold StepData.τU
  have := h.hr
  have := h.hε0
  positivity

theorem Reg.A₁_nonneg (h : Reg c d) : 0 ≤ d.A₁ := by
  unfold StepData.A₁
  have := h.hK
  have := h.dcb ▸ c.hcb
  have : (0 : ℝ) ≤ d.m := Nat.cast_nonneg _
  have := h.τU_pos
  positivity

theorem pbd_A₁ (c : Consts) : PBd c (fun d => d.A₁) := by
  have hg : PBd c (fun d => d.K * (2 * c.cb * c.m) * d.τU⁻¹) :=
    ((pbd_K c).mul ((PBd.const c 2 (by norm_num)).mul (PBd.const c c.cb (by linarith [c.hcb]))
      |>.mul (PBd.const c (c.m : ℝ) (Nat.cast_nonneg _)))).mul (pbd_τUinv c)
  refine hg.of_le (fun d h => ?_) (fun d h => le_of_eq ?_)
  · exact h.A₁_nonneg
  · unfold StepData.A₁
    rw [h.dm, h.dcb, div_eq_mul_inv]
    ring

theorem Reg.τE_nonneg (h : Reg c d) : 0 ≤ d.τE := by
  unfold StepData.τE
  have := h.hMb
  have := h.A₀_ge
  have := h.hε0
  have : (0 : ℝ) ≤ d.Rt := Nat.cast_nonneg _
  have : 0 ≤ d.Mb := by linarith
  have : 0 ≤ d.A₀ := by linarith
  positivity

theorem pbd_τEinv (c : Consts) : PBd c (fun d => d.τE⁻¹) := by
  have hg : PBd c (fun d => 6 * (d.Rt : ℝ) * d.Mb * d.A₀ ^ c.m * d.ε⁻¹) :=
    ((((PBd.const c 6 (by norm_num)).mul (pbd_Rt c)).mul (pbd_Mb c)).mul
      ((pbd_A₀ c).pow _)).mul (pbd_epsInv c)
  refine hg.of_le (fun d h => inv_nonneg.2 h.τE_nonneg) (fun d h => le_of_eq ?_)
  unfold StepData.τE
  rw [inv_div, h.dm, div_eq_mul_inv]

theorem pbd_Jb (c : Consts) : PBd c (fun d => d.Jb) := by
  have hg : PBd c (fun d => (2 + d.W) ^ c.C) :=
    ((PBd.const c 2 (by norm_num)).add (PBd.W c)).pow _
  refine hg.of_le (fun d h => ?_) (fun d h => le_of_eq ?_)
  · unfold StepData.Jb
    have := h.W2
    positivity
  · unfold StepData.Jb
    rw [h.dC]

theorem pbd_A₂ (c : Consts) : PBd c (fun d => d.A₂) := by
  have hg : PBd c (fun d => max 1 (3 * c.c₂ * (1 + d.Jb) * (1 + d.A₁) ^ (c.m + 1) * d.τE⁻¹)) :=
    (PBd.const c 1 (by norm_num)).max
      (((((PBd.const c 3 (by norm_num)).mul (PBd.const c c.c₂ (by linarith [c.hc₂]))).mul
        ((PBd.const c 1 (by norm_num)).add (pbd_Jb c))).mul
        (((PBd.const c 1 (by norm_num)).add (pbd_A₁ c)).pow _)).mul (pbd_τEinv c))
  refine hg.of_le (fun d _ => zero_le_one.trans (le_max_left _ _)) (fun d h => le_of_eq ?_)
  unfold StepData.A₂
  rw [h.dm, h.dc₂, div_eq_mul_inv]

theorem pbd_γinv (c : Consts) : PBd c (fun d => d.γ⁻¹) := by
  have hg : PBd c (fun d => 2 + 3 * d.τE⁻¹) :=
    (PBd.const c 2 (by norm_num)).add ((PBd.const c 3 (by norm_num)).mul (pbd_τEinv c))
  refine hg.of_le (fun d h => ?_) (fun d h => ?_)
  · unfold StepData.γ
    exact inv_nonneg.2 (le_min (by norm_num) (div_nonneg h.τE_nonneg (by norm_num)))
  · have h0 : 0 ≤ d.τE⁻¹ := inv_nonneg.2 h.τE_nonneg
    unfold StepData.γ
    rcases le_total (1 / 2) (d.τE / 3) with h1 | h1
    · rw [min_eq_left h1]
      norm_num
      linarith
    · rw [min_eq_right h1, inv_div, div_eq_mul_inv]
      linarith

theorem Reg.A₂_ge (_h : Reg c d) : 1 ≤ d.A₂ := le_max_left _ _

theorem pbd_P (c : Consts) : PBd c (fun d => d.P) := by
  have hc₂ : PBd c (fun _ => c.c₂) := PBd.const c c.c₂ (by linarith [c.hc₂])
  have hg : PBd c (fun d => (2 + d.W + c.c₂ * d.A₁ * d.A₀ ^ c.m +
      c.c₂ * (1 + d.Jb) * d.A₂ ^ c.m + d.γ⁻¹) ^ c.C) :=
    ((((((PBd.const c 2 (by norm_num)).add (PBd.W c)).add
      ((hc₂.mul (pbd_A₁ c)).mul ((pbd_A₀ c).pow _))).add
      ((hc₂.mul ((PBd.const c 1 (by norm_num)).add (pbd_Jb c))).mul ((pbd_A₂ c).pow _))).add
      (pbd_γinv c))).pow _
  refine hg.of_le (fun d h => ?_) (fun d h => le_of_eq ?_)
  · unfold StepData.P
    have h1 := h.W2
    have h2 := h.A₀_ge
    have h3 := h.A₂_ge
    have h4 : 0 ≤ d.γ⁻¹ :=
      inv_nonneg.2 (le_min (by norm_num) (div_nonneg h.τE_nonneg (by norm_num)))
    have h5 := h.A₁_nonneg
    have h6 : 0 ≤ d.Jb := by
      unfold StepData.Jb
      positivity
    have h7 : 0 ≤ d.c₂ := by rw [h.dc₂]; linarith [c.hc₂]
    have h8 : 0 ≤ d.W := by linarith
    have h9 : 0 ≤ d.A₀ := by linarith
    have h10 : 0 ≤ d.A₂ := by linarith
    positivity
  · unfold StepData.P
    rw [h.dm, h.dC, h.dc₂]

theorem Reg.P_nonneg (h : Reg c d) : 0 ≤ d.P := by
  have := (pbd_P c)
  obtain ⟨k, hk⟩ := this
  exact (hk d h).1

theorem Reg.P_ge_one (h : Reg c d) : 1 ≤ d.P := by
  unfold StepData.P
  have h1 := h.W2
  have h2 := h.A₀_ge
  have h3 := h.A₂_ge
  have h4 : 0 ≤ d.γ⁻¹ := inv_nonneg.2 (le_min (by norm_num) (div_nonneg h.τE_nonneg (by norm_num)))
  have h5 := h.A₁_nonneg
  have h6 : 0 ≤ d.Jb := by
    unfold StepData.Jb
    positivity
  have h7 : 0 ≤ d.c₂ := by rw [h.dc₂]; linarith [c.hc₂]
  have h9 : 0 ≤ d.A₀ := by linarith
  have h10 : 0 ≤ d.A₂ := by linarith
  have h11 : 0 ≤ d.c₂ * d.A₁ * d.A₀ ^ d.m := by positivity
  have h12 : 0 ≤ d.c₂ * (1 + d.Jb) * d.A₂ ^ d.m := by positivity
  exact one_le_pow₀ (by linarith)

theorem pbd_D₁ (c : Consts) : PBd c (fun d => (d.D₁ : ℝ)) := by
  have hg : PBd c (fun d => 2 * d.P + 1) :=
    ((PBd.const c 2 (by norm_num)).mul (pbd_P c)).add (PBd.const c 1 (by norm_num))
  refine hg.of_le (fun d _ => Nat.cast_nonneg _) (fun d h => ?_)
  have h1 := (Nat.ceil_lt_add_one (by linarith [h.P_nonneg] : (0 : ℝ) ≤ 2 * d.P)).le
  exact h1

theorem pbd_t₁ (c : Consts) : PBd c (fun d => (d.t₁ : ℝ)) := by
  have hg : PBd c (fun d => max 1 (12 * (d.Rt : ℝ) * d.A₀ ^ c.m * (d.D₁ : ℝ) * c.cC * d.ε⁻¹ + 1)) :=
    (PBd.const c 1 (by norm_num)).max
      (((((((PBd.const c 12 (by norm_num)).mul (pbd_Rt c)).mul ((pbd_A₀ c).pow _)).mul
        (pbd_D₁ c)).mul (PBd.const c c.cC (by linarith [c.hcC]))).mul (pbd_epsInv c)).add
        (PBd.const c 1 (by norm_num)))
  refine hg.of_le (fun d _ => Nat.cast_nonneg _) (fun d h => ?_)
  have hx : 0 ≤ 12 * (d.Rt : ℝ) * d.A₀ ^ d.m * (d.D₁ : ℝ) * d.cC / d.ε := by
    have := h.A₀_ge
    have := h.hε0
    have : 0 ≤ d.A₀ := by linarith
    have : 0 ≤ d.cC := by rw [h.dcC]; linarith [c.hcC]
    positivity
  have h1 := (Nat.ceil_lt_add_one hx).le
  have e : 12 * (d.Rt : ℝ) * d.A₀ ^ d.m * (d.D₁ : ℝ) * d.cC / d.ε =
      12 * (d.Rt : ℝ) * d.A₀ ^ c.m * (d.D₁ : ℝ) * c.cC * d.ε⁻¹ := by
    rw [h.dm, h.dcC, div_eq_mul_inv]
  rw [e] at h1
  unfold StepData.t₁
  rw [e, Nat.cast_max, Nat.cast_one]
  exact max_le_max le_rfl h1

theorem pbd_R0 (c : Consts) : PBd c (fun d => d.R0) := by
  have hg : PBd c (fun d => max (max d.P (c.cC * (d.D₁ : ℝ)))
      (max (12 * (d.Rt : ℝ) * d.Mb * d.A₀ ^ c.m * (d.D₁ : ℝ) * c.cC * d.ε⁻¹)
        ((d.t₁ : ℝ) * d.Mb))) :=
    ((pbd_P c).max ((PBd.const c c.cC (by linarith [c.hcC])).mul (pbd_D₁ c))).max
      (((((((PBd.const c 12 (by norm_num)).mul (pbd_Rt c)).mul (pbd_Mb c)).mul
        ((pbd_A₀ c).pow _)).mul (pbd_D₁ c)).mul (PBd.const c c.cC (by linarith [c.hcC]))).mul
        (pbd_epsInv c) |>.max ((pbd_t₁ c).mul (pbd_Mb c)))
  refine hg.of_le (fun d h => ?_) (fun d h => ?_)
  · unfold StepData.R0
    exact (h.P_nonneg).trans ((le_max_left _ _).trans (le_max_left _ _))
  · unfold StepData.R0
    rw [h.dm, h.dcC, div_eq_mul_inv]

theorem Reg.hrm (h : Reg c d) : 1 ≤ d.r ^ d.m := one_le_pow₀ h.hr

theorem Reg.Rt_pos (h : Reg c d) : 0 < d.Rt := by
  unfold StepData.Rt
  apply Nat.ceil_pos.2
  have := h.hrm
  have := h.hε0
  positivity

theorem Reg.Rt_real_pos (h : Reg c d) : (0 : ℝ) < d.Rt := by exact_mod_cast h.Rt_pos

theorem Reg.τE_pos (h : Reg c d) : 0 < d.τE := by
  unfold StepData.τE
  have := h.hMb
  have := h.A₀_ge
  have := h.hε0
  have := h.Rt_real_pos
  have : 0 < d.Mb := by linarith
  have : 0 < d.A₀ := by linarith
  positivity

theorem Reg.τU_le_one (h : Reg c d) : d.τU ≤ 1 := by
  unfold StepData.τU
  have := h.hrm
  have := h.hε1
  have h0 := h.hε0
  have : d.ε / (6 * d.r ^ d.m) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have : 0 ≤ d.ε / (6 * d.r ^ d.m) := by positivity
  nlinarith

theorem Reg.one_le_A₁ (h : Reg c d) : 1 ≤ d.A₁ := by
  unfold StepData.A₁
  have hτ := h.τU_pos
  have hτ1 := h.τU_le_one
  have hcb : 1 ≤ d.cb := by rw [h.dcb]; exact c.hcb
  have hm2 : (2 : ℝ) ≤ d.m := by rw [h.dm]; exact_mod_cast c.hm2
  refine one_le_mul_of_one_le_of_one_le h.hK ?_
  rw [one_le_div hτ]
  nlinarith

theorem Reg.one_le_t₁ (_h : Reg c d) : 1 ≤ d.t₁ := le_max_left _ _

theorem Reg.one_le_R0 (h : Reg c d) : 1 ≤ d.R0 := by
  have h1 : (1 : ℝ) ≤ d.t₁ := by exact_mod_cast h.one_le_t₁
  have h2 : (d.t₁ : ℝ) * d.Mb ≤ d.R0 := by
    unfold StepData.R0
    exact (le_max_right _ _).trans (le_max_right _ _)
  nlinarith [h.hMb]

theorem Reg.D₁_pos (h : Reg c d) : (0 : ℝ) < d.D₁ := by
  have h1 : 2 * d.P ≤ d.D₁ := Nat.le_ceil _
  have := h.P_ge_one
  linarith

theorem Reg.hD (h : Reg c d) : d.cC * (1 / d.R0) ≤ 1 / d.D₁ := by
  have hR := h.one_le_R0
  have hD := h.D₁_pos
  have : d.cC * d.D₁ ≤ d.R0 := by
    unfold StepData.R0
    exact (le_max_right _ _).trans (le_max_left _ _)
  rw [mul_one_div, div_le_div_iff₀ (by linarith) hD]
  linarith

theorem Reg.n1 (h : Reg c d) :
    ((d.m : ℝ) + 1) * Real.sqrt d.eps' * d.r ^ d.m ≤ d.ε / 6 := by
  have hrm := h.hrm
  have hm0 : (0 : ℝ) ≤ d.m := Nat.cast_nonneg _
  have hε := h.hε0
  have hD : 0 < 6 * ((d.m : ℝ) + 1) * d.r ^ d.m := by positivity
  have : Real.sqrt d.eps' = d.ε / (6 * ((d.m : ℝ) + 1) * d.r ^ d.m) := by
    unfold StepData.eps'
    exact Real.sqrt_sq (by positivity)
  rw [this]
  apply le_of_eq
  field_simp

theorem Reg.n2 (h : Reg c d) :
    d.r ^ d.m / Real.sqrt d.Rt + d.m * d.r ^ (d.m + 1) / d.A₀ ≤ d.ε / 6 := by
  have hrm := h.hrm
  have hε := h.hε0
  have hA := h.A₀_ge
  have hRt := h.Rt_real_pos
  have hx : 0 ≤ 12 * d.r ^ d.m / d.ε := by positivity
  have h1 : 12 * d.r ^ d.m / d.ε ≤ Real.sqrt d.Rt := by
    exact Real.le_sqrt_of_sq_le (Nat.le_ceil _)
  have hsq : 0 < Real.sqrt d.Rt := Real.sqrt_pos.2 hRt
  have h1' : 12 * d.r ^ d.m ≤ Real.sqrt d.Rt * d.ε := (div_le_iff₀ hε).1 h1
  have e1 : d.r ^ d.m / Real.sqrt d.Rt ≤ d.ε / 12 := by
    rw [div_le_iff₀ hsq]
    linarith
  have h2 : 12 * (d.m : ℝ) * d.r ^ (d.m + 1) / d.ε ≤ d.A₀ := le_max_right _ _
  have h2' : 12 * (d.m : ℝ) * d.r ^ (d.m + 1) ≤ d.A₀ * d.ε := (div_le_iff₀ hε).1 h2
  have e2 : d.m * d.r ^ (d.m + 1) / d.A₀ ≤ d.ε / 12 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

theorem Reg.n4 (h : Reg c d) :
    d.Rt * d.A₀ ^ d.m * d.D₁ * d.cC / d.t₁ +
      d.Rt * d.Mb * d.A₀ ^ d.m * d.D₁ * d.cC * (1 / d.R0) ≤ d.ε / 6 := by
  have hε := h.hε0
  have ht : (0 : ℝ) < d.t₁ := by exact_mod_cast h.one_le_t₁
  have hR := h.one_le_R0
  have h1 : 12 * (d.Rt : ℝ) * d.A₀ ^ d.m * d.D₁ * d.cC / d.ε ≤ d.t₁ := by
    have h3 : ⌈12 * (d.Rt : ℝ) * d.A₀ ^ d.m * d.D₁ * d.cC / d.ε⌉₊ ≤ d.t₁ := le_max_right _ _
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 h3)
  have h1' := (div_le_iff₀ hε).1 h1
  have h2 : 12 * (d.Rt : ℝ) * d.Mb * d.A₀ ^ d.m * d.D₁ * d.cC / d.ε ≤ d.R0 := by
    unfold StepData.R0
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h2' := (div_le_iff₀ hε).1 h2
  have e1 : d.Rt * d.A₀ ^ d.m * d.D₁ * d.cC / d.t₁ ≤ d.ε / 12 := by
    rw [div_le_iff₀ ht]
    linarith
  have e2 : d.Rt * d.Mb * d.A₀ ^ d.m * d.D₁ * d.cC * (1 / d.R0) ≤ d.ε / 12 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  linarith

theorem Reg.n3 (h : Reg c d) (C₁p : ℝ)
    (hexp : 2 * d.cb * C₁p * d.τU⁻¹ * ((Real.exp d.q + 1) ^ d.m * Real.exp (-d.lam / 2)) ≤ 1) :
    d.r ^ d.m * Real.sqrt (badFracBound d.m d.cb d.K d.A₁ d.q C₁p d.lam) ≤ d.ε / 6 := by
  have hτ := h.τU_pos
  have hcb : 1 ≤ d.cb := by rw [h.dcb]; exact c.hcb
  have hm2 : (2 : ℝ) ≤ d.m := by rw [h.dm]; exact_mod_cast c.hm2
  have hm0 : d.m ≠ 0 := by have := h.dm ▸ c.hm2; omega
  have hK := h.hK
  have hrm := h.hrm
  have hε := h.hε0
  have ht : d.K / d.A₁ = d.τU / (2 * d.cb * d.m) := by
    unfold StepData.A₁
    field_simp
  have ht0 : 0 ≤ d.K / d.A₁ := by rw [ht]; positivity
  have ht1 : d.K / d.A₁ ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    nlinarith [h.τU_le_one]
  have hp1 : d.cb * (d.m * (d.K / d.A₁) ^ (4 * d.m)) ≤ d.τU / 2 := by
    have h4 : (d.K / d.A₁) ^ (4 * d.m) ≤ d.K / d.A₁ :=
      pow_le_of_le_one ht0 ht1 (by omega)
    calc d.cb * (d.m * (d.K / d.A₁) ^ (4 * d.m)) ≤ d.cb * (d.m * (d.K / d.A₁)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
      _ = d.τU / 2 := by rw [ht]; field_simp
  have hE : 0 ≤ (Real.exp d.q + 1) ^ d.m * Real.exp (-d.lam / 2) := by positivity
  have hp2 : d.cb * (Real.exp (d.lam / 2) *
      ((Real.exp d.q + 1) ^ d.m * C₁p * Real.exp (-d.lam))) ≤ d.τU / 2 := by
    have e1 : Real.exp (d.lam / 2) * Real.exp (-d.lam) = Real.exp (-d.lam / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : d.cb * (Real.exp (d.lam / 2) *
        ((Real.exp d.q + 1) ^ d.m * C₁p * Real.exp (-d.lam))) =
        d.cb * C₁p * ((Real.exp d.q + 1) ^ d.m * Real.exp (-d.lam / 2)) := by
      rw [← e1]; ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ d.τU / 2)
    calc d.cb * C₁p * ((Real.exp d.q + 1) ^ d.m * Real.exp (-d.lam / 2))
        = d.τU / 2 * (2 * d.cb * C₁p * d.τU⁻¹ *
          ((Real.exp d.q + 1) ^ d.m * Real.exp (-d.lam / 2))) := by field_simp
      _ ≤ d.τU / 2 * 1 := this
      _ = d.τU / 2 := by ring
  have hb : badFracBound d.m d.cb d.K d.A₁ d.q C₁p d.lam ≤ d.τU := by
    unfold badFracBound
    rw [mul_add]
    linarith
  have hs : Real.sqrt d.τU = d.ε / (6 * d.r ^ d.m) := by
    unfold StepData.τU
    exact Real.sqrt_sq (by positivity)
  calc d.r ^ d.m * Real.sqrt (badFracBound d.m d.cb d.K d.A₁ d.q C₁p d.lam)
      ≤ d.r ^ d.m * Real.sqrt d.τU :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (by positivity)
    _ = d.ε / 6 := by rw [hs]; field_simp

theorem Reg.n5 (h : Reg c d)
    (hexp : 3 * d.c₂ * (1 + d.Jb) * d.τE⁻¹ *
      ((Real.exp d.q + 1) * Real.exp (-d.lam / 2)) ≤ 1) :
    d.Rt * d.Mb * d.A₀ ^ d.m * d.Eb ≤ d.ε / 6 := by
  have hτ := h.τE_pos
  have hε := h.hε0
  have hRt := h.Rt_real_pos
  have hMb := h.hMb
  have hA := h.A₀_ge
  have hc₂ : 1 ≤ d.c₂ := by rw [h.dc₂]; exact c.hc₂
  have hJ : 0 ≤ d.Jb := by unfold StepData.Jb; have := h.W2; positivity
  have hA₁ := h.A₁_nonneg
  have hA₂ := h.A₂_ge
  have hZ : 0 < (d.Rt : ℝ) * d.Mb * d.A₀ ^ d.m := by
    have : 0 < d.Mb := by linarith
    have : 0 < d.A₀ := by linarith
    positivity
  have hZτ : (d.Rt : ℝ) * d.Mb * d.A₀ ^ d.m * d.τE = d.ε / 6 := by
    unfold StepData.τE
    field_simp
  have hγ : d.γ ≤ d.τE / 3 := min_le_right _ _
  have hX0 : 0 ≤ d.c₂ * (1 + d.Jb) * (1 + d.A₁) ^ (d.m + 1) := by positivity
  have hT3 : d.c₂ * (1 + d.Jb) * d.A₂⁻¹ * (1 + d.A₁) ^ (d.m + 1) ≤ d.τE / 3 := by
    have h1 : 3 * d.c₂ * (1 + d.Jb) * (1 + d.A₁) ^ (d.m + 1) / d.τE ≤ d.A₂ := le_max_right _ _
    rw [div_le_iff₀ hτ] at h1
    have e : d.c₂ * (1 + d.Jb) * d.A₂⁻¹ * (1 + d.A₁) ^ (d.m + 1) =
        (d.c₂ * (1 + d.Jb) * (1 + d.A₁) ^ (d.m + 1)) / d.A₂ := by
      field_simp
    rw [e, div_le_iff₀ (by linarith)]
    nlinarith
  have hT2 : (d.c₂ * (1 + d.Jb) * Real.exp d.q + 1) * Real.exp (-d.lam / 2) ≤ d.τE / 3 := by
    have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ d.τE / 3)
    have e : d.τE / 3 * (3 * d.c₂ * (1 + d.Jb) * d.τE⁻¹ *
        ((Real.exp d.q + 1) * Real.exp (-d.lam / 2))) =
        d.c₂ * (1 + d.Jb) * ((Real.exp d.q + 1) * Real.exp (-d.lam / 2)) := by
      field_simp
    rw [e] at h1
    have hq : 0 ≤ Real.exp d.q := (Real.exp_pos _).le
    have hl : 0 < Real.exp (-d.lam / 2) := Real.exp_pos _
    have hcJ : 1 ≤ d.c₂ * (1 + d.Jb) := by nlinarith
    have : (d.c₂ * (1 + d.Jb) * Real.exp d.q + 1) ≤ d.c₂ * (1 + d.Jb) * (Real.exp d.q + 1) := by
      nlinarith
    calc (d.c₂ * (1 + d.Jb) * Real.exp d.q + 1) * Real.exp (-d.lam / 2)
        ≤ d.c₂ * (1 + d.Jb) * (Real.exp d.q + 1) * Real.exp (-d.lam / 2) :=
          mul_le_mul_of_nonneg_right this hl.le
      _ = d.c₂ * (1 + d.Jb) * ((Real.exp d.q + 1) * Real.exp (-d.lam / 2)) := by ring
      _ ≤ 1 * (d.τE / 3) := by linarith
      _ = d.τE / 3 := by ring
  have hEb : d.Eb ≤ d.τE := by
    unfold StepData.Eb
    linarith
  calc (d.Rt : ℝ) * d.Mb * d.A₀ ^ d.m * d.Eb
      ≤ (d.Rt : ℝ) * d.Mb * d.A₀ ^ d.m * d.τE := mul_le_mul_of_nonneg_left hEb hZ.le
    _ = d.ε / 6 := hZτ

theorem Reg.budget (h : Reg c d) (C₁p : ℝ)
    (h3 : 2 * d.cb * C₁p * d.τU⁻¹ * ((Real.exp d.q + 1) ^ d.m * Real.exp (-d.lam / 2)) ≤ 1)
    (h5 : 3 * d.c₂ * (1 + d.Jb) * d.τE⁻¹ * ((Real.exp d.q + 1) * Real.exp (-d.lam / 2)) ≤ 1) :
    d.Budget C₁p where
  hr := h.hr
  hε0 := h.hε0
  hA₀ := h.A₀_ge
  hA₁ := h.one_le_A₁
  hA₂ := h.A₂_ge
  hγ0 := lt_min (by norm_num) (div_pos h.τE_pos (by norm_num))
  hγ1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  hRt := h.Rt_pos
  ht₁ := h.one_le_t₁
  hMb := h.hMb
  hJb0 := by unfold StepData.Jb; have := h.W2; positivity
  hR0 := h.one_le_R0
  hP := (le_max_left _ _).trans (le_max_left _ _)
  h2P := Nat.le_ceil _
  hD := h.hD
  n1 := h.n1
  n2 := h.n2
  n3 := h.n3 C₁p h3
  n4 := h.n4
  n5 := h.n5 h5

/-! ### The one-slot case -/

/-- the data of the one-slot case. -/
structure OneD where
  Cstar : ℝ
  q : ℝ
  K : ℝ
  ξ : ℝ
  ε : ℝ

/-- `Q = 2 + q + K + ξ⁻¹`. -/
noncomputable def OneD.Q (o : OneD) : ℝ := 2 + o.q + o.K + o.ξ⁻¹
/-- `W = Cstar Q`. -/
noncomputable def OneD.W (o : OneD) : ℝ := o.Cstar * o.Q

/-- the standing hypotheses of the one-slot case. -/
structure OneReg (a : ℝ) (o : OneD) : Prop where
  hCs : 1 ≤ o.Cstar
  hq : 2 ≤ o.q
  hK : 1 ≤ o.K
  hξ0 : 0 < o.ξ
  hξ1 : o.ξ < 1
  hε0 : 0 < o.ε
  hε1 : o.ε < 1
  hεQ : o.ε⁻¹ ≤ o.Q ^ a

theorem OneReg.Q6 {a : ℝ} {o : OneD} (h : OneReg a o) : 6 ≤ o.Q := by
  have : 1 < o.ξ⁻¹ := one_lt_inv_iff₀.2 ⟨h.hξ0, h.hξ1⟩
  unfold OneD.Q
  linarith [h.hq, h.hK]

theorem OneReg.QW {a : ℝ} {o : OneD} (h : OneReg a o) : o.Q ≤ o.W := by
  have := h.Q6
  unfold OneD.W
  nlinarith [h.hCs]

theorem OneReg.W2 {a : ℝ} {o : OneD} (h : OneReg a o) : 2 ≤ o.W := by linarith [h.Q6, h.QW]

theorem one_poly (cst : ℝ) (hcst : 0 < cst) (C : ℕ) (a : ℝ) :
    PB OneD.W (OneReg a)
      (fun o => oneR0 cst (oneSlotPhi o.q o.K ((2 + o.W) ^ C)) o.ε) := by
  have hW : ∀ o, OneReg a o → 2 ≤ o.W := fun _ h => h.W2
  have hconst : ∀ x : ℝ, 0 ≤ x → PB OneD.W (OneReg a) (fun _ => x) := fun x hx => PB.const hW x hx
  have hε : PB OneD.W (OneReg a) (fun o => o.ε⁻¹) := by
    refine ⟨⌈a⌉₊, fun o h => ⟨(inv_pos.2 h.hε0).le, ?_⟩⟩
    have hQ1 : 1 ≤ o.Q := by linarith [h.Q6]
    calc o.ε⁻¹ ≤ o.Q ^ a := h.hεQ
      _ ≤ o.Q ^ ((⌈a⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (Nat.le_ceil a)
      _ = o.Q ^ ⌈a⌉₊ := Real.rpow_natCast _ _
      _ ≤ o.W ^ ⌈a⌉₊ := pow_le_pow_left₀ (by linarith [h.Q6]) h.QW _
  have hq : PB OneD.W (OneReg a) (fun o => o.q) :=
    (PB.self hW).of_le (fun o h => by linarith [h.hq]) (fun o h => by
      have h1 := h.QW
      have h2 : o.q ≤ o.Q := by
        unfold OneD.Q
        linarith [inv_pos.2 h.hξ0, h.hK]
      linarith)
  have hK : PB OneD.W (OneReg a) (fun o => o.K) :=
    (PB.self hW).of_le (fun o h => by linarith [h.hK]) (fun o h => by
      have h1 := h.QW
      have h2 : o.K ≤ o.Q := by
        unfold OneD.Q
        linarith [inv_pos.2 h.hξ0, h.hq]
      linarith)
  have hJ : PB OneD.W (OneReg a) (fun o => (2 + o.W) ^ C) :=
    (PB.add hW (hconst 2 (by norm_num)) (PB.self hW)).pow C
  have hJ1 := PB.add hW hJ (hconst 1 (by norm_num))
  have hPhi : PB OneD.W (OneReg a) (fun o => oneSlotPhi o.q o.K ((2 + o.W) ^ C)) := by
    have : PB OneD.W (OneReg a) (fun o => 40 * ((2 + o.W) ^ C + 1) * (o.K + 1) *
        (1 + o.q + (2 + o.W) ^ C)) :=
      PB.mul hW (PB.mul hW (PB.mul hW (hconst 40 (by norm_num)) hJ1)
        (PB.add hW hK (hconst 1 (by norm_num))))
        (PB.add hW (PB.add hW (hconst 1 (by norm_num)) hq) hJ)
    exact this.of_le (fun o h => by
      unfold oneSlotPhi
      have := h.W2
      have := h.hq
      have := h.hK
      positivity) (fun o _ => le_of_eq (by unfold oneSlotPhi; rfl))
  have hx : PB OneD.W (OneReg a)
      (fun o => 2 * cst * oneSlotPhi o.q o.K ((2 + o.W) ^ C) * o.ε⁻¹ + 1) :=
    PB.add hW (PB.mul hW (PB.mul hW (PB.mul hW (hconst 2 (by norm_num)) (hconst cst hcst.le))
      hPhi) hε) (hconst 1 (by norm_num))
  have hP : ∀ o, OneReg a o → 0 ≤ oneSlotPhi o.q o.K ((2 + o.W) ^ C) := by
    intro o h
    unfold oneSlotPhi
    have := h.W2
    have := h.hq
    have := h.hK
    positivity
  have hx0 : ∀ o, OneReg a o → 0 ≤ 2 * cst * oneSlotPhi o.q o.K ((2 + o.W) ^ C) / o.ε := by
    intro o h
    have := h.hε0
    have := hP o h
    positivity
  refine hx.of_le (fun o h => ?_) (fun o h => ?_)
  · unfold oneR0
    exact le_trans (hx0 o h) (le_max_right _ _)
  · unfold oneR0 oneM
    have hx0 := hx0 o h
    have e : 2 * cst * oneSlotPhi o.q o.K ((2 + o.W) ^ C) / o.ε =
        2 * cst * oneSlotPhi o.q o.K ((2 + o.W) ^ C) * o.ε⁻¹ := div_eq_mul_inv _ _
    have hc := (Nat.ceil_lt_add_one hx0).le
    refine max_le ?_ (by rw [← e]; linarith)
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by rw [← e]; linarith) (by rw [← e]; linarith)

end AvoidTol

/-- (D8-iv b) the tolerance `ε'` handed to the induction hypothesis: `0 < ε' < 1`, the total of the
subtuple deletions is `(m+1)√ε' r^m = ε/6` (see `Budget.n1`), and `ε'⁻¹ ≤ Q^{a'}` with `a'`
depending only on `a_star, m, cr` (`ε'⁻¹ = 36 (m+1)² r^{2m} ε⁻²`, `r ≤ cr Q`, `Q ≥ 6`). -/
theorem step_eps_prime (m : ℕ) (hm : 1 ≤ m) (cr a_star : ℝ) (hcr : 1 ≤ cr) (ha : 0 < a_star) :
    ∃ a' : ℝ, 0 < a' ∧ ∀ d : StepData, d.m = m → 2 ≤ d.q → 1 ≤ d.K → 0 < d.ξ → d.ξ < 1 →
      0 < d.ε → d.ε < 1 → d.ε⁻¹ ≤ d.Q ^ a_star → 1 ≤ d.r → d.r ≤ cr * d.Q →
      0 < d.eps' ∧ d.eps' < 1 ∧ d.eps'⁻¹ ≤ d.Q ^ a' := by
  have _ := hm
  set n : ℕ := ⌈6 * ((m : ℝ) + 1) * cr ^ m⌉₊ with hn
  refine ⟨((n : ℝ) + m + a_star) * 2, by positivity, ?_⟩
  intro d hdm hq hK hξ0 hξ1 hε0 hε1 hεQ hr hrQ
  have hξi : 1 < d.ξ⁻¹ := one_lt_inv_iff₀.2 ⟨hξ0, hξ1⟩
  have hQ6 : 6 ≤ d.Q := by unfold StepData.Q; linarith
  have hr0 : 0 < d.r := by linarith
  have hrm : 1 ≤ d.r ^ d.m := one_le_pow₀ hr
  have hD : 6 ≤ 6 * ((d.m : ℝ) + 1) * d.r ^ d.m := by
    have : (1 : ℝ) ≤ (d.m : ℝ) + 1 := by have : (0 : ℝ) ≤ d.m := Nat.cast_nonneg _; linarith
    nlinarith
  have hD0 : 0 < 6 * ((d.m : ℝ) + 1) * d.r ^ d.m := by linarith
  have hlt : d.ε / (6 * ((d.m : ℝ) + 1) * d.r ^ d.m) < 1 := by
    rw [div_lt_one hD0]; linarith
  refine ⟨by unfold StepData.eps'; positivity, ?_, ?_⟩
  · unfold StepData.eps'
    exact pow_lt_one₀ (by positivity) hlt two_ne_zero
  · have hQ0 : 0 < d.Q := by linarith
    have e : d.eps'⁻¹ = ((6 * ((d.m : ℝ) + 1) * d.r ^ d.m) * d.ε⁻¹) ^ 2 := by
      unfold StepData.eps'
      rw [← inv_pow, inv_div, div_eq_mul_inv]
    have h1 : 6 * ((d.m : ℝ) + 1) * d.r ^ d.m * d.ε⁻¹ ≤ d.Q ^ ((n : ℝ) + m + a_star) := by
      have hc : 6 * ((m : ℝ) + 1) * cr ^ m ≤ d.Q ^ n := by
        have h2 : ((n : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
        exact (Nat.le_ceil _).trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))
      have hrm' : d.r ^ d.m ≤ cr ^ m * d.Q ^ m := by
        rw [hdm, ← mul_pow]
        exact pow_le_pow_left₀ hr0.le hrQ _
      have hDq : 6 * ((d.m : ℝ) + 1) * d.r ^ d.m ≤ d.Q ^ n * d.Q ^ m := by
        rw [hdm]
        calc 6 * ((m : ℝ) + 1) * d.r ^ m ≤ 6 * ((m : ℝ) + 1) * (cr ^ m * d.Q ^ m) :=
              mul_le_mul_of_nonneg_left (hdm ▸ hrm') (by positivity)
          _ = (6 * ((m : ℝ) + 1) * cr ^ m) * d.Q ^ m := by ring
          _ ≤ d.Q ^ n * d.Q ^ m := mul_le_mul_of_nonneg_right hc (by positivity)
      rw [Real.rpow_add hQ0, Real.rpow_add hQ0, Real.rpow_natCast, Real.rpow_natCast]
      exact mul_le_mul hDq hεQ (inv_nonneg.2 hε0.le) (by positivity)
    rw [e]
    have : ((n : ℝ) + m + a_star) * 2 = ((n : ℝ) + m + a_star) * ((2 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_mul_natCast hQ0.le]
    exact pow_le_pow_left₀ (by positivity) h1 2

/-- (D8-iv e) `R0 ≤ W^CR₁` with `CR₁` independent of `Cstar`: every tolerance is a polynomial in
`W = Cstar Q` (using `Cstar ≥ 1`, `Q ≥ 6`, `ε⁻¹ ≤ Q^{a_star}`, `r ≤ cr Q`, `Mb ≤ W^μ`,
`J̄ ≤ (2W)^C`); also `t₁ Mb ≤ R0` (by definition). -/
theorem step_R0_poly (m C : ℕ) (cb cC c₂ cr a_star : ℝ) (μ : ℕ) (hm : 2 ≤ m) (hcb : 1 ≤ cb)
    (hcC : 2 ≤ cC) (hc₂ : 1 ≤ c₂) (hcr : 1 ≤ cr) (ha : 0 < a_star) :
    ∃ CR₁ : ℕ, ∀ d : StepData, d.m = m → d.C = C → d.cb = cb → d.cC = cC → d.c₂ = c₂ →
      1 ≤ d.Cstar → 2 ≤ d.q → 1 ≤ d.K → 0 < d.ξ → d.ξ < 1 → 0 < d.ε → d.ε < 1 →
      d.ε⁻¹ ≤ d.Q ^ a_star → 1 ≤ d.r → d.r ≤ cr * d.Q → 1 ≤ d.Mb → d.Mb ≤ d.W ^ μ →
      d.R0 ≤ d.W ^ CR₁ ∧ d.t₁ * d.Mb ≤ d.R0 := by
  obtain ⟨k, hk⟩ := AvoidTol.pbd_R0 ⟨m, C, cb, cC, c₂, cr, a_star, μ, hm, hcb, hcC, hc₂, hcr, ha⟩
  refine ⟨k, fun d dm dC dcb dcC dc₂ hCs hq hK hξ0 hξ1 hε0 hε1 hεQ hr hrQ hMb hMbW => ?_⟩
  refine ⟨(hk d ⟨dm, dC, dcb, dcC, dc₂, hCs, hq, hK, hξ0, hξ1, hε0, hε1, hεQ, hr, hrQ, hMb,
    hMbW⟩).2, ?_⟩
  unfold StepData.R0
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- (D8-iv d) the budget: for `Cstar` large (depending only on the constants and on the exponent
`μ` of `Mb ≤ W^μ`), the explicit tolerances `d.eps' … d.R0` satisfy every inequality of
`StepData.Budget`.  All inequalities except `n3`, `n5` are elementary (ceilings and maxima chosen
to make them true); `n3` and `n5` need `exp_absorb` (for `n3`: `2 cb (e^q+1)^m C₁p e^{-Λ/2} ≤ τU`
with `τU⁻¹ ≤ 36 (cr Q)^{2m} Q^{2a}`; for `n5`: `3 (c₂(1+J̄)e^q+1) e^{-Λ/2} ≤ τE`, with
`τE⁻¹ = 6 Rt Mb A₀^m/ε` polynomial in `W`). -/
theorem step_budget (m C : ℕ) (cb cC c₂ cr C₁p a_star : ℝ) (μ : ℕ) (hm : 2 ≤ m) (hcb : 1 ≤ cb)
    (hcC : 2 ≤ cC) (hc₂ : 1 ≤ c₂) (hcr : 1 ≤ cr) (hC₁p : 0 ≤ C₁p) (ha : 0 < a_star) :
    ∃ Cs₁ : ℝ, 1 ≤ Cs₁ ∧ ∀ d : StepData, d.m = m → d.C = C → d.cb = cb → d.cC = cC →
      d.c₂ = c₂ → Cs₁ ≤ d.Cstar → 2 ≤ d.q → 1 ≤ d.K → 0 < d.ξ → d.ξ < 1 → 0 < d.ε → d.ε < 1 →
      d.ε⁻¹ ≤ d.Q ^ a_star → 1 ≤ d.r → d.r ≤ cr * d.Q → 1 ≤ d.Mb → d.Mb ≤ d.W ^ μ →
      d.Budget C₁p := by
  let c : AvoidTol.Consts := ⟨m, C, cb, cC, c₂, cr, a_star, μ, hm, hcb, hcC, hc₂, hcr, ha⟩
  obtain ⟨k₃, hk₃⟩ := AvoidTol.pbd_τUinv c
  obtain ⟨k₅, hk₅⟩ : AvoidTol.PBd c (fun d => 3 * c₂ * (1 + d.Jb) * d.τE⁻¹) := by
    have hc : AvoidTol.PBd c (fun _ => 3 * c₂) :=
      AvoidTol.PBd.const c _ (by linarith)
    exact (hc.mul ((AvoidTol.PBd.const c 1 (by norm_num)).add (AvoidTol.pbd_Jb c))).mul
      (AvoidTol.pbd_τEinv c)
  obtain ⟨Cs₃, hCs₃, hab₃⟩ := exp_absorb k₃ m (2 * cb * C₁p) (by positivity)
  obtain ⟨Cs₅, hCs₅, hab₅⟩ := exp_absorb k₅ 1 1 zero_le_one
  refine ⟨max Cs₃ Cs₅, le_trans hCs₃ (le_max_left _ _), ?_⟩
  intro d dm dC dcb dcC dc₂ hCs hq hK hξ0 hξ1 hε0 hε1 hεQ hr hrQ hMb hMbW
  have hCs3 : Cs₃ ≤ d.Cstar := (le_max_left _ _).trans hCs
  have hCs5 : Cs₅ ≤ d.Cstar := (le_max_right _ _).trans hCs
  have hreg : AvoidTol.Reg c d := ⟨dm, dC, dcb, dcC, dc₂, hCs₃.trans hCs3, hq, hK, hξ0, hξ1, hε0,
    hε1, hεQ, hr, hrQ, hMb, hMbW⟩
  have hE3 : 0 ≤ (Real.exp d.q + 1) ^ d.m * Real.exp (-d.lam / 2) := by positivity
  have hE5 : 0 ≤ (Real.exp d.q + 1) * Real.exp (-d.lam / 2) := by positivity
  refine hreg.budget C₁p ?_ ?_
  · have h1 := hab₃ d.Cstar d.q d.K d.ξ hCs3 hq hK hξ0 hξ1
    have h2 : 2 * d.cb * C₁p * d.τU⁻¹ ≤ 2 * cb * C₁p * d.W ^ k₃ := by
      rw [dcb]
      exact mul_le_mul_of_nonneg_left (hk₃ d hreg).2 (by positivity)
    have hE3' : 0 ≤ (Real.exp d.q + 1) ^ m * Real.exp (-d.lam / 2) := by positivity
    rw [dm]
    refine le_trans (mul_le_mul_of_nonneg_right h2 hE3') ?_
    have eW : d.W = d.Cstar * (2 + d.q + d.K + d.ξ⁻¹) := rfl
    have el : d.lam = d.Cstar * (2 + d.q + d.K + d.ξ⁻¹) ^ 2 := rfl
    rw [eW, el]
    linarith
  · have h1 := hab₅ d.Cstar d.q d.K d.ξ hCs5 hq hK hξ0 hξ1
    have h2 : 3 * d.c₂ * (1 + d.Jb) * d.τE⁻¹ ≤ d.W ^ k₅ := by
      rw [dc₂]
      exact (hk₅ d hreg).2
    refine le_trans (mul_le_mul_of_nonneg_right h2 hE5) ?_
    have eW : d.W = d.Cstar * (2 + d.q + d.K + d.ξ⁻¹) := rfl
    have el : d.lam = d.Cstar * (2 + d.q + d.K + d.ξ⁻¹) ^ 2 := rfl
    rw [eW, el]
    linarith

/-- (D8-one b) the tolerances of the one-slot case: `oneR0 ≤ W^CR` with `CR` independent of
`Cstar` (`Phi ≤ 40 (2W+1)^{2C}…`, `ε⁻¹ ≤ Q^{a_star}`, `cst` a constant), and
`cst (M⁻¹ + 1/R0) Phi ≤ ε`. -/
theorem one_slot_tolerances (cst : ℝ) (hcst : 0 < cst) (C : ℕ) (a_star : ℝ) (ha : 0 < a_star) :
    ∃ CR : ℕ, ∀ (Cstar q K ξ ε Phi : ℝ), 1 ≤ Cstar → 2 ≤ q → 1 ≤ K → 0 < ξ → ξ < 1 → 0 < ε →
      ε < 1 → ε⁻¹ ≤ (2 + q + K + ξ⁻¹) ^ a_star →
      Phi = oneSlotPhi q K ((2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C) →
      oneR0 cst Phi ε ≤ (Cstar * (2 + q + K + ξ⁻¹)) ^ CR ∧
        cst * (((oneM cst Phi ε : ℕ) : ℝ)⁻¹ + 1 / oneR0 cst Phi ε) * Phi ≤ ε := by
  have _ := ha
  obtain ⟨k, hk⟩ := AvoidTol.one_poly cst hcst C a_star
  refine ⟨k, ?_⟩
  intro Cstar q K ξ ε Phi hCs hq hK hξ0 hξ1 hε0 hε1 hεQ hPhi
  have hreg : AvoidTol.OneReg a_star ⟨Cstar, q, K, ξ, ε⟩ :=
    ⟨hCs, hq, hK, hξ0, hξ1, hε0, hε1, hεQ⟩
  subst hPhi
  refine ⟨(hk _ hreg).2, ?_⟩
  have hW2 := hreg.W2
  have hP : 0 < oneSlotPhi q K ((2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C) := by
    unfold oneSlotPhi
    have h1 : 2 ≤ Cstar * (2 + q + K + ξ⁻¹) := hW2
    positivity
  set Phi := oneSlotPhi q K ((2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C) with hPdef
  have hx : 0 < 2 * cst * Phi / ε := by positivity
  have hxM : 2 * cst * Phi / ε ≤ (oneM cst Phi ε : ℝ) := by
    have h1 : ⌈2 * cst * Phi / ε⌉₊ ≤ oneM cst Phi ε := le_max_right _ _
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
  have hxR : 2 * cst * Phi / ε ≤ oneR0 cst Phi ε := le_max_right _ _
  have h1 : ((oneM cst Phi ε : ℕ) : ℝ)⁻¹ ≤ (2 * cst * Phi / ε)⁻¹ := inv_anti₀ hx hxM
  have h2 : 1 / oneR0 cst Phi ε ≤ (2 * cst * Phi / ε)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hx hxR
  have h3 : cst * (((oneM cst Phi ε : ℕ) : ℝ)⁻¹ + 1 / oneR0 cst Phi ε) * Phi ≤
      cst * ((2 * cst * Phi / ε)⁻¹ + (2 * cst * Phi / ε)⁻¹) * Phi := by
    have : 0 ≤ cst * Phi := by positivity
    nlinarith
  refine h3.trans (le_of_eq ?_)
  field_simp
  ring

end MultilinearJumps

end
