module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Recovery.AssemblyN3
public import MultipleRecurrence.Tests.Products
public import MultipleRecurrence.Paper.PositiveComparisonAux
public import MultipleRecurrence.Paper.PositiveComparisonPair

/-! # Positive comparison: the induction step
Proposition `ad:comparison` (paper lines 496-508), induction step `d → d + 1` (proof, lines
512-576). By contradiction, many shifts carry a test `T_h` of degree `d` and complexity `p`. Clip
the majorant at height `e^{h₁}`, apply Property N3 to the clipped function, and bound the
reconstruction `∑ A_i B_j C_{ij,h}` from below (tail estimate) and from above (the induction
hypothesis applied to each pair `(i, j)`). -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace PositiveComparison

/-- The clipped function is bounded by `e^v`. -/
theorem clip_bound {N : ℕ} [NeZero N] {p β ε : ℝ} (hp : 2 ≤ p) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (f g : ZMod N → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ Real.exp p)
    (hg : ∀ y, 0 ≤ g y) (y : ZMod N) :
    |clip p β ε f g y| ≤ Real.exp (10 * (p + 1) / β + 3) := by
  have h1 : 10 * (p + 1) ≤ 10 * (p + 1) / β := by
    rw [le_div_iff₀ hβ0]; nlinarith
  set h₁ := 10 * (p + 1) / β with hh₁
  have hT : 0 < Real.exp h₁ := Real.exp_pos _
  have hm0 : 0 ≤ min (g y) (Real.exp h₁) := le_min (hg y) hT.le
  have hm1 : min (g y) (Real.exp h₁) ≤ Real.exp h₁ := min_le_right _ _
  have he3 : Real.exp (h₁ + 3) = Real.exp h₁ * Real.exp 3 := Real.exp_add _ _
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by have := Real.add_one_le_exp (3 : ℝ); linarith
  have hpe : Real.exp p ≤ Real.exp h₁ := Real.exp_le_exp.2 (by linarith)
  unfold clip
  rw [abs_le, he3]
  have hf0 := (hf y).1
  have hf1 := (hf y).2
  constructor
  · nlinarith [mul_nonneg hε0.le hm0, mul_le_mul_of_nonneg_left hm1 (by linarith : (0:ℝ) ≤ 1 + ε)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + ε) hm0]

/-- Lower bound for the retained reconstruction (paper lines 534-546). -/
theorem lower_bound {N : ℕ} [NeZero N] {p β ε v : ℝ} (hp : 2 ≤ p) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv : v = 10 * (p + 1) / β + 3) (f g J S T : ZMod N → ℝ)
    (hJ : ∀ y, 0 ≤ J y ∧ J y ≤ Real.exp p) (hg : ∀ y, 0 ≤ g y)
    (hgn : avgNorm Finset.univ (1 + β) g ≤ Real.exp p)
    (hS0 : ∀ y, 0 ≤ S y) (hS1 : ∀ y, S y ≤ 1) (hT0 : ∀ y, 0 ≤ T y) (hT1 : ∀ y, T y ≤ 1)
    (h : ZMod N)
    (hviol : Real.exp (-p) < 𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * T y)
    (hrec : |𝔼 y, clip p β ε f g y * J (y + h) * (S y - T y)| ≤ Real.exp (-v)) :
    Real.exp (-p) / 2 < 𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * S y := by
  obtain ⟨tS0, tS1⟩ := tail_expect hp hβ0 hβ1 hε0 hε1 f g J S (fun y => (hJ y).1)
    (fun y => (hJ y).2) hg hgn hS0 hS1 h
  obtain ⟨tT0, -⟩ := tail_expect hp hβ0 hβ1 hε0 hε1 f g J T (fun y => (hJ y).1)
    (fun y => (hJ y).2) hg hgn hT0 hT1 h
  have e1 : (𝔼 y, clip p β ε f g y * J (y + h) * S y) =
      (𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * S y) +
        𝔼 y, (clip p β ε f g y - (f y - (1 + ε) * g y)) * J (y + h) * S y := by
    rw [← Finset.expect_add_distrib]; exact Finset.expect_congr rfl fun y _ => by ring
  have e2 : (𝔼 y, clip p β ε f g y * J (y + h) * S y) =
      (𝔼 y, clip p β ε f g y * J (y + h) * T y) +
        𝔼 y, clip p β ε f g y * J (y + h) * (S y - T y) := by
    rw [← Finset.expect_add_distrib]; exact Finset.expect_congr rfl fun y _ => by ring
  have e3 : (𝔼 y, clip p β ε f g y * J (y + h) * T y) =
      (𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * T y) +
        𝔼 y, (clip p β ε f g y - (f y - (1 + ε) * g y)) * J (y + h) * T y := by
    rw [← Finset.expect_add_distrib]; exact Finset.expect_congr rfl fun y _ => by ring
  have hvp : p + 3 ≤ v := by
    have h1 : 10 * (p + 1) ≤ 10 * (p + 1) / β := by
      rw [le_div_iff₀ hβ0]; nlinarith
    linarith
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by have := Real.add_one_le_exp (3 : ℝ); linarith
  have hev : Real.exp (-v) ≤ Real.exp (-p) / 4 := by
    have : Real.exp (-v) ≤ Real.exp (-(p + 3)) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-(p + 3)) = Real.exp (-p) / Real.exp 3 := by
      rw [neg_add, Real.exp_add, Real.exp_neg 3, div_eq_mul_inv]
    rw [h4] at this
    refine this.trans ?_
    have hp0 := Real.exp_pos (-p)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hr := (abs_le.1 hrec).1
  have hp0 := Real.exp_pos (-p)
  linarith

end PositiveComparison

open PositiveComparison

theorem positiveComparison_succ (d : ℕ) (hd : 1 ≤ d) (h : PositiveComparisonStatement d) :
    PositiveComparisonStatement (d + 1) := by
  intro _
  obtain ⟨D0, hD0⟩ := compBody_of hd h
  obtain ⟨C3, hC3⟩ := recovery_at_two_sites (d + 1) (by omega)
  obtain ⟨Cp, hCp⟩ := exists_Nils_prod 2
  obtain ⟨Cd, hCd⟩ := exists_const C3 D0 Cp
  refine ⟨Cd, ?_⟩
  intro p β ε hp hβ0 hβ1 hε0 hε1 N _ hNp hNo hN f g J hf hJ hg hgn hP
  classical
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 10 * (p + 1) / β + 3 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 + v) ^ C3 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 4 * R + 2 * p + 10 := ⟨_, rfl⟩
  set V' : ℝ := 2 + q + ε⁻¹ + β⁻¹ with hV'
  obtain ⟨h3a, h3b, h3c⟩ := hCd p β ε hp hβ0 hβ1 hε0 hε1 v R q V' hv hR hq hV'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hvp : p + 3 ≤ v := by
    have h1 : 10 * (p + 1) ≤ 10 * (p + 1) / β := by
      rw [le_div_iff₀ hβ0]; nlinarith
    linarith
  have hv2 : 2 ≤ v := by linarith
  have hR0 : 0 ≤ R := by rw [hR]; exact pow_nonneg (by linarith) _
  have hpq : p ≤ q := by linarith
  have hV'0 : 0 ≤ V' := by
    have : 0 ≤ ε⁻¹ := (inv_pos.2 hε0).le
    have : 0 ≤ β⁻¹ := (inv_pos.2 hβ0).le
    rw [hV']; linarith
  -- the exceptional shifts
  refine ⟨Finset.univ.filter fun h => ∃ ψ' ∈ Nils d p,
      Real.exp (-p) < 𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * ψ' (y.val : ℤ), ?_, ?_⟩
  swap
  · intro h hh ψ' hψ'
    by_contra hlt
    push Not at hlt
    exact hh (Finset.mem_filter.2 ⟨Finset.mem_univ _, ψ', by simpa using hψ', hlt⟩)
  by_contra hcard
  push Not at hcard
  set Bad := Finset.univ.filter fun h => ∃ ψ' ∈ Nils d p,
      Real.exp (-p) < 𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * ψ' (y.val : ℤ) with hBad
  have hH₀ : Real.exp (-v) * N ≤ Bad.card :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hNpos.le).trans hcard.le
  choose! T hT hcorr using fun h (hh : h ∈ Bad) => (Finset.mem_filter.1 hh).2
  have hJ' : ∀ y, 0 ≤ J y ∧ J y ≤ Real.exp v :=
    fun y => ⟨(hJ y).1, (hJ y).2.trans (Real.exp_le_exp.2 (by linarith))⟩
  have hTv : ∀ h ∈ Bad, T h ∈ Nils (d + 1 - 1) v := fun h hh => by
    rw [Nat.add_sub_cancel]; exact Nils.mono (hT h hh) le_rfl (by linarith)
  have hviol : ∀ h ∈ Bad, Real.exp (-v) < 𝔼 y, clip p β ε f g y * J (y + h) * T h (y.val : ℤ) := by
    intro h hh
    have hTi := hT h hh
    obtain ⟨t0, -⟩ := tail_expect hp hβ0 hβ1 hε0 hε1 f g J (fun y => T h (y.val : ℤ))
      (fun y => (hJ y).1) (fun y => (hJ y).2) hg hgn (fun y => (Nils.mem_Icc hTi _).1)
      (fun y => (Nils.mem_Icc hTi _).2) h
    have e3 : (𝔼 y, clip p β ε f g y * J (y + h) * T h (y.val : ℤ)) =
        (𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * T h (y.val : ℤ)) +
          𝔼 y, (clip p β ε f g y - (f y - (1 + ε) * g y)) * J (y + h) * T h (y.val : ℤ) := by
      rw [← Finset.expect_add_distrib]; exact Finset.expect_congr rfl fun y _ => by ring
    have := hcorr h hh
    have : Real.exp (-v) ≤ Real.exp (-p) := Real.exp_le_exp.2 (by linarith)
    linarith
  obtain ⟨H, hHsub, hHcard, I, K, Ai, Bj, hI, hK, hAi, hBj, hsA, hsB, Cc, hCc, hrec⟩ :=
    hC3 v hv2 N hNp hNo ((Real.exp_le_exp.2 (by rw [← hR] at h3a ⊢; exact h3a)).trans hN)
      (clip p β ε f g) J (fun y => by rw [hv]; exact clip_bound hp hβ0 hβ1 hε0 hε1 f g hf hg y)
      hJ' Bad hH₀ T hTv hviol
  rw [← hR] at hI hK hCc hHcard
  have hRq : Real.exp R * Real.exp R * Real.exp (-q) < Real.exp (-R) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_lt_exp.2 (by linarith)
  have hIK : (I : ℝ) * K ≤ Real.exp R * Real.exp R :=
    mul_le_mul hI hK (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hHbig : (I : ℝ) * K * (Real.exp (-q) * N) < H.card := by
    calc (I : ℝ) * K * (Real.exp (-q) * N) ≤ Real.exp R * Real.exp R * (Real.exp (-q) * N) :=
          mul_le_mul_of_nonneg_right hIK (by positivity)
      _ = (Real.exp R * Real.exp R * Real.exp (-q)) * N := by ring
      _ < Real.exp (-R) * N := mul_lt_mul_of_pos_right hRq hNpos
      _ ≤ H.card := hHcard
  -- degree and complexity bookkeeping for the pairs
  have hprem : ∀ i, ∀ ψ ∈ Nils d (V' ^ D0),
      𝔼 y, (f y - g y) * Ai i (y.val : ℤ) * ψ (y.val : ℤ) ≤ Real.exp (-(V' ^ D0)) := by
    intro i ψ hψ
    have hM : (2 : ℝ) ≤ R + V' ^ D0 + 2 := by
      have : 0 ≤ V' ^ D0 := pow_nonneg hV'0 _
      linarith
    have hF : ∀ k : Fin 2, (![Ai i, ψ] : Fin 2 → ℤ → ℝ) k ∈ Nils (d + 1) (R + V' ^ D0 + 2) := by
      intro k
      fin_cases k
      · change Ai i ∈ Nils (d + 1) (R + V' ^ D0 + 2)
        exact Nils.mono (hAi i) le_rfl (by
          have : 0 ≤ V' ^ D0 := pow_nonneg hV'0 _
          linarith)
      · change ψ ∈ Nils (d + 1) (R + V' ^ D0 + 2)
        exact Nils.mono hψ (Nat.le_succ d) (by linarith [hR0])
    have hprod := hCp (d + 1) (R + V' ^ D0 + 2) hM _ hF
    have hprod' := Nils.mono hprod le_rfl h3c
    have := hP _ hprod'
    have hle : Real.exp (-((2 + p + ε⁻¹ + β⁻¹) ^ Cd)) ≤ Real.exp (-(V' ^ D0)) :=
      Real.exp_le_exp.2 (neg_le_neg h3b)
    refine le_trans (le_of_eq (Finset.expect_congr rfl fun y _ => ?_)) (this.trans hle)
    simp [Fin.prod_univ_two, mul_assoc]
  obtain ⟨h₀, hh₀H, hgood⟩ := exists_good_shift hD0 hp hpq hβ0 hβ1 hε0 hε1 hNp hNo
    ((Real.exp_le_exp.2 h3b).trans hN)
    f g J hf hJ hg hgn Ai Bj
    (fun i n => Nils.mem_Icc (hAi i) n) (fun j n => Nils.mem_Icc (hBj j) n) hprem H hHbig
  have hh₀B : h₀ ∈ Bad := hHsub hh₀H
  have hlow := lower_bound hp hβ0 hβ1 hε0 hε1 hv f g J
    (fun y => ∑ i, ∑ j, Ai i (y.val : ℤ) * Bj j ((y + h₀).val : ℤ) * Cc h₀ i j (y.val : ℤ))
    (fun y => T h₀ (y.val : ℤ)) hJ hg hgn
    (fun y => (mix_mem_Icc Ai Bj (Cc h₀) (fun i n => Nils.mem_Icc (hAi i) n)
      (fun j n => Nils.mem_Icc (hBj j) n)
      (fun i j n => Nils.mem_Icc (hCc h₀ hh₀H i j) n) hsA hsB h₀ y).1)
    (fun y => (mix_mem_Icc Ai Bj (Cc h₀) (fun i n => Nils.mem_Icc (hAi i) n)
      (fun j n => Nils.mem_Icc (hBj j) n)
      (fun i j n => Nils.mem_Icc (hCc h₀ hh₀H i j) n) hsA hsB h₀ y).2)
    (fun y => (Nils.mem_Icc (hT h₀ hh₀B) _).1) (fun y => (Nils.mem_Icc (hT h₀ hh₀B) _).2) h₀
    (hcorr h₀ hh₀B) (hrec h₀ hh₀H)
  have hCc' : ∀ i j, Cc h₀ i j ∈ Nils (d - 1) q := fun i j => by
    have e2 : d + 1 - 2 = d - 1 := by omega
    have := hCc h₀ hh₀H i j
    rw [e2] at this
    exact Nils.mono this le_rfl (by linarith)
  have hup : (𝔼 y, (f y - (1 + ε) * g y) * J (y + h₀) *
      ∑ i, ∑ j, Ai i (y.val : ℤ) * Bj j ((y + h₀).val : ℤ) * Cc h₀ i j (y.val : ℤ)) ≤
      I * K * Real.exp (-q) := by
    rw [expect_mix (fun y => (f y - (1 + ε) * g y) * J (y + h₀))
      (fun i j y => Ai i (y.val : ℤ) * Bj j ((y + h₀).val : ℤ) * Cc h₀ i j (y.val : ℤ))]
    calc _ ≤ ∑ _i : Fin I, ∑ _j : Fin K, Real.exp (-q) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            refine le_trans (le_of_eq (Finset.expect_congr rfl fun y _ => by ring))
              (hgood i j (Cc h₀ i j) (hCc' i j))
      _ = _ := by simp [mul_assoc]
  have hfin : Real.exp R * Real.exp R * Real.exp (-q) < Real.exp (-p) / 2 := by
    have e : Real.exp R * Real.exp R * Real.exp (-q) =
        Real.exp (-p) * Real.exp (-(2 * R + p + 10)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hq]; ring
    have h10 : (11 : ℝ) ≤ Real.exp 10 := by have := Real.add_one_le_exp (10 : ℝ); linarith
    have h1 : Real.exp (-(2 * R + p + 10)) ≤ Real.exp (-10) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-10) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    rw [e]
    have := Real.exp_pos (-p)
    nlinarith
  have hIK' : (I : ℝ) * K * Real.exp (-q) ≤ Real.exp R * Real.exp R * Real.exp (-q) :=
    mul_le_mul_of_nonneg_right hIK (Real.exp_pos _).le
  linarith

end MultilinearJumps

end
