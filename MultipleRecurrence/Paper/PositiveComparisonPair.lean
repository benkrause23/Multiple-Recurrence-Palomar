module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.PositiveComparisonAux
public import MultipleRecurrence.Tests.Products

/-! # Positive comparison, induction step: the pairs `(i, j)`
The body of Proposition `ad:comparison` at a fixed degree, its application to the damped triple
`(f A_i, g A_i, J B_j)` (paper lines 548-566), and the union of the exceptional sets over all
pairs, which leaves a good retained shift. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace PositiveComparison

/-- The body of `PositiveComparisonStatement d` after the choice of `Cd`. -/
def CompBody (d Cd : ℕ) : Prop :=
  ∀ p β ε : ℝ, 2 ≤ p → 0 < β → β ≤ 1 → 0 < ε → ε < 1 →
  ∀ (N : ℕ) [NeZero N], N.Prime → Odd N →
    Real.exp ((2 + p + ε⁻¹ + β⁻¹) ^ Cd) ≤ N →
  ∀ f g J : ZMod N → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ Real.exp p) →
    (∀ y, 0 ≤ J y ∧ J y ≤ Real.exp p) → (∀ y, 0 ≤ g y) →
    avgNorm Finset.univ (1 + β) g ≤ Real.exp p →
    (∀ ψ ∈ Nils d ((2 + p + ε⁻¹ + β⁻¹) ^ Cd),
      𝔼 y, (f y - g y) * ψ (y.val : ℤ) ≤ Real.exp (-((2 + p + ε⁻¹ + β⁻¹) ^ Cd))) →
  ∃ Bad : Finset (ZMod N), (Bad.card : ℝ) ≤ Real.exp (-p) * N ∧
    ∀ h ∉ Bad, ∀ ψ' ∈ Nils (d - 1) p,
      𝔼 y, (f y - (1 + ε) * g y) * J (y + h) * ψ' (y.val : ℤ) ≤ Real.exp (-p)

theorem compBody_of {d : ℕ} (hd : 1 ≤ d) (h : PositiveComparisonStatement d) :
    ∃ D0, CompBody d D0 := h hd

/-- One pair `(i, j)`: the induction hypothesis for `(f A, g A, J B)`. -/
theorem pair_apply {d D0 : ℕ} (hD0 : CompBody d D0) {p q β ε : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {N : ℕ} [NeZero N] (hNp : N.Prime) (hNo : Odd N)
    (hN : Real.exp ((2 + q + ε⁻¹ + β⁻¹) ^ D0) ≤ N)
    (f g J A B : ZMod N → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ Real.exp p)
    (hJ : ∀ y, 0 ≤ J y ∧ J y ≤ Real.exp p) (hg : ∀ y, 0 ≤ g y)
    (hgn : avgNorm Finset.univ (1 + β) g ≤ Real.exp p)
    (hA : ∀ y, 0 ≤ A y ∧ A y ≤ 1) (hB : ∀ y, 0 ≤ B y ∧ B y ≤ 1)
    (hprem : ∀ ψ ∈ Nils d ((2 + q + ε⁻¹ + β⁻¹) ^ D0),
      𝔼 y, (f y - g y) * A y * ψ (y.val : ℤ) ≤ Real.exp (-((2 + q + ε⁻¹ + β⁻¹) ^ D0))) :
    ∃ Bad : Finset (ZMod N), (Bad.card : ℝ) ≤ Real.exp (-q) * N ∧
      ∀ h ∉ Bad, ∀ ψ' ∈ Nils (d - 1) q,
        𝔼 y, (f y * A y - (1 + ε) * (g y * A y)) * (J (y + h) * B (y + h)) * ψ' (y.val : ℤ) ≤
          Real.exp (-q) := by
  have hq : 2 ≤ q := hp.trans hpq
  have hexp : Real.exp p ≤ Real.exp q := Real.exp_le_exp.2 hpq
  have := hD0 q β ε hq hβ0 hβ1 hε0 hε1 N hNp hNo hN (fun y => f y * A y) (fun y => g y * A y)
    (fun y => J y * B y)
    (fun y => ⟨mul_nonneg (hf y).1 (hA y).1,
      (mul_le_of_le_one_right (hf y).1 (hA y).2).trans ((hf y).2.trans hexp)⟩)
    (fun y => ⟨mul_nonneg (hJ y).1 (hB y).1,
      (mul_le_of_le_one_right (hJ y).1 (hB y).2).trans ((hJ y).2.trans hexp)⟩)
    (fun y => mul_nonneg (hg y) (hA y).1)
    ((avgNorm_mul_le (by linarith) (Real.exp_pos p).le g A (fun y => (hA y).1)
      (fun y => (hA y).2) hgn).trans hexp)
    (fun ψ hψ => by
      have := hprem ψ hψ
      refine le_trans (le_of_eq (Finset.expect_congr rfl fun y _ => by ring)) this)
  obtain ⟨Bad, hBad, hgood⟩ := this
  refine ⟨Bad, hBad, fun h hh ψ' hψ' => ?_⟩
  have := hgood h hh ψ' hψ'
  exact this

/-- The union over all pairs `(i, j)` of the exceptional sets leaves a good retained shift. -/
theorem exists_good_shift {d D0 : ℕ} (hD0 : CompBody d D0) {p q β ε : ℝ} (hp : 2 ≤ p)
    (hpq : p ≤ q) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {N : ℕ} [NeZero N] (hNp : N.Prime) (hNo : Odd N)
    (hN : Real.exp ((2 + q + ε⁻¹ + β⁻¹) ^ D0) ≤ N)
    (f g J : ZMod N → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ Real.exp p)
    (hJ : ∀ y, 0 ≤ J y ∧ J y ≤ Real.exp p) (hg : ∀ y, 0 ≤ g y)
    (hgn : avgNorm Finset.univ (1 + β) g ≤ Real.exp p)
    {I K : ℕ} (Ai : Fin I → ℤ → ℝ) (Bj : Fin K → ℤ → ℝ)
    (hAi : ∀ i n, 0 ≤ Ai i n ∧ Ai i n ≤ 1) (hBj : ∀ j n, 0 ≤ Bj j n ∧ Bj j n ≤ 1)
    (hprem : ∀ i, ∀ ψ ∈ Nils d ((2 + q + ε⁻¹ + β⁻¹) ^ D0),
      𝔼 y, (f y - g y) * Ai i (y.val : ℤ) * ψ (y.val : ℤ) ≤
        Real.exp (-((2 + q + ε⁻¹ + β⁻¹) ^ D0)))
    (H : Finset (ZMod N)) (hH : (I : ℝ) * K * (Real.exp (-q) * N) < H.card) :
    ∃ h ∈ H, ∀ i j, ∀ ψ' ∈ Nils (d - 1) q,
      𝔼 y, (f y * Ai i (y.val : ℤ) - (1 + ε) * (g y * Ai i (y.val : ℤ))) *
        (J (y + h) * Bj j ((y + h).val : ℤ)) * ψ' (y.val : ℤ) ≤ Real.exp (-q) := by
  classical
  have hpair : ∀ ij : Fin I × Fin K, ∃ Bad : Finset (ZMod N),
      (Bad.card : ℝ) ≤ Real.exp (-q) * N ∧
      ∀ h ∉ Bad, ∀ ψ' ∈ Nils (d - 1) q,
        𝔼 y, (f y * Ai ij.1 (y.val : ℤ) - (1 + ε) * (g y * Ai ij.1 (y.val : ℤ))) *
          (J (y + h) * Bj ij.2 ((y + h).val : ℤ)) * ψ' (y.val : ℤ) ≤ Real.exp (-q) :=
    fun ij => pair_apply hD0 hp hpq hβ0 hβ1 hε0 hε1 hNp hNo hN f g J
      (fun y => Ai ij.1 (y.val : ℤ)) (fun y => Bj ij.2 (y.val : ℤ)) hf hJ hg hgn
      (fun y => hAi _ _) (fun y => hBj _ _) (hprem ij.1)
  choose Bad hBadc hBadg using hpair
  have hcard : ((Finset.univ.biUnion Bad).card : ℝ) ≤ I * K * (Real.exp (-q) * N) := by
    have h1 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin I × Fin K))) (t := Bad)
    have h2 : ((Finset.univ.biUnion Bad).card : ℝ) ≤
        ∑ ij : Fin I × Fin K, ((Bad ij).card : ℝ) := by exact_mod_cast h1
    refine h2.trans ?_
    calc _ ≤ ∑ _ij : Fin I × Fin K, Real.exp (-q) * N := Finset.sum_le_sum fun ij _ => hBadc ij
      _ = _ := by simp [mul_assoc]
  have hlt : (Finset.univ.biUnion Bad).card < H.card := by exact_mod_cast hcard.trans_lt hH
  obtain ⟨h, hhH, hhU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨h, hhH, fun i j ψ' hψ' => hBadg (i, j) h ?_ ψ' hψ'⟩
  intro hb
  exact hhU (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, hb⟩)

end PositiveComparison

end MultilinearJumps

end
