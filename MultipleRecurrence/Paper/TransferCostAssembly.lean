module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.TransferDefs
public import MultipleRecurrence.Paper.TransferCostBasic
public import MultipleRecurrence.Paper.TransferCostMarked
public import MultipleRecurrence.Paper.TransferCostUnmarked
public import MultipleRecurrence.Paper.TransferCostCutoff
public import MultipleRecurrence.Paper.TransferCostDecomp
public import MultipleRecurrence.Paper.TransferCostNum
public import MultipleRecurrence.Paper.AvoidGlue

/-! # Proposition `transfer` from Lemmas `twomarks` and `avoid`

The assembly (T6): the cutoff of `CutoffStatement`, the marks of `TwoMarksStatement`, the avoid
lemma with `V = univ` and `ε = ξ / 10`, and the four costs of `transfer_decomp`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCost

theorem avgNorm_mono {α : Type} (E : Finset α) {s : ℝ} (hs : 0 < s) (F G : α → ℝ)
    (h : ∀ x, |F x| ≤ |G x|) : avgNorm E s F ≤ avgNorm E s G := by
  unfold avgNorm
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  exact Real.rpow_le_rpow (abs_nonneg _) (h x) hs.le

theorem sum_h_le_H {q Λ : ℝ} {κ : ℕ} (T : TestSums m q) (cut : ℤ → ℝ)
    (hmem : cut ∈ Nils 1 ((2 + Λ) ^ κ)) (i : Fin m) (y : ℤ) :
    |∑ u, (T.withCut cut hmem).h i u y| ≤ |T.H i y| := by
  have h0 : 0 ≤ ∑ u, (T.withCut cut hmem).h i u y :=
    Finset.sum_nonneg fun u _ => AvoidGlue.h_nonneg (T.withCut cut hmem) i u y
  rw [abs_of_nonneg h0, abs_of_nonneg (H_nonneg T i y)]
  refine Finset.sum_le_sum fun u _ => ?_
  have hc := Nils.mem_Icc hmem y
  have hψ := (Nils.mem_Icc (T.ψ_mem i u) y)
  change |T.coef i u| * T.ψ i u y * cut y ≤ |T.coef i u| * T.ψ i u y
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hψ.1) hc.2

end TransferCost

open Classical in
theorem transfer_of_twoMarks_avoid (b : Fin m → ℤ) (C₀ : ℝ) (κ : ℕ)
    (hcut : CutoffStatement b κ) (h2 : TwoMarksStatement b κ)
    (hav : ∀ (C : ℕ) (C₁ : ℝ), AvoidStatement b C₀ κ C C₁) : TransferStatement b C₀ := by
  intro hm2 hinj hb0 hC₀
  have hm : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨C2, C₁, Cstar₀, h2'⟩ := h2 hm2 hinj hb0
  obtain ⟨Cstar₀', havC⟩ := hav C2 C₁ hm2 hinj hb0 hC₀ 3 (by norm_num)
  obtain ⟨Ccut, hCcut, hcc⟩ := cutoff_cost b hm
  set C1p : ℝ := max C₁ 0 with hC1p
  have hC1p0 : 0 ≤ C1p := le_max_right _ _
  have h5 : 0 ≤ 5 * (2 : ℝ) ^ m * C1p := by positivity
  set Cstar : ℝ := max (max Cstar₀ Cstar₀')
    (4 * (((m : ℝ) + 1) + 10 * Ccut + 5 * 2 ^ m * C1p)) with hCstar
  have hCs2 : Cstar₀ ≤ Cstar := (le_max_left _ _).trans (le_max_left _ _)
  have hCs3 : Cstar₀' ≤ Cstar := (le_max_right _ _).trans (le_max_left _ _)
  have hCs6 : 4 * (((m : ℝ) + 1) + 10 * Ccut + 5 * 2 ^ m * C1p) ≤ Cstar := le_max_right _ _
  have hCs4 : 4 * (((m : ℝ) + 1) + 10 * Ccut) ≤ Cstar := by linarith
  have hCs5 : ((m : ℝ) + 1) + 5 * 2 ^ m * C1p ≤ Cstar := by linarith
  obtain ⟨CR, hCR⟩ := havC Cstar hCs3
  refine ⟨CR, fun q K ξ hq hK hξ hξ1 => ?_⟩
  set X : ℝ := 2 + q + K + ξ⁻¹ with hXdef
  have hξi : 0 < ξ⁻¹ := inv_pos.2 hξ
  have hX5 : 5 ≤ X := by rw [hXdef]; linarith
  have hξX : ξ⁻¹ ≤ X := by rw [hXdef]; linarith
  have hε : (ξ / 10)⁻¹ ≤ X ^ (3 : ℝ) := by
    have e3 : X ^ (3 : ℝ) = X ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e3, inv_div]
    have h25 : 25 ≤ X * X := by
      have := mul_le_mul hX5 hX5 (by norm_num) (by linarith)
      linarith
    have : (10 : ℝ) / ξ = 10 * ξ⁻¹ := by ring
    rw [this]
    have h3 : X ^ 3 = X * (X * X) := by ring
    have h4 := mul_le_mul_of_nonneg_left h25 (by linarith : 0 ≤ X)
    linarith
  obtain ⟨R0, hR0le, hR0⟩ := hCR Finset.univ q K ξ (ξ / 10)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hq hK hξ hξ1 (by positivity) (by linarith) hε
  refine ⟨max R0 1, le_max_right _ _, max_le hR0le (one_le_pow₀ (by linarith)), ?_⟩
  intro T s e hK' L hL hsite hdens
  have hΛ : 0 ≤ Cstar * X ^ 2 := by
    have : 0 ≤ Cstar := by linarith
    positivity
  obtain ⟨cut, hmem, hsupp, hcard⟩ := hcut s e (Cstar * X ^ 2) hΛ
  set S := T.withCut cut hmem with hS
  obtain ⟨J, hJ⟩ := h2' Cstar hCs2 q K ξ hq hK hξ hξ1 S s e
  obtain ⟨Jstar, -, hsmall⟩ := hJ.1
  have hnorm : ∀ i, avgNorm (Finset.Icc s (s + 2 ^ e - 1)) (100 * (m : ℝ))
      (fun y => ∑ u, S.h i u y) ≤ K := fun i =>
    (TransferCost.avgNorm_mono _ (by positivity) _ _
      (fun y => TransferCost.sum_h_le_H T cut hmem i y)).trans (hK' i)
  have hsupp' : ∀ i u, ∀ y ∈ plusInterval b s e, y ∉ Finset.Icc s (s + 2 ^ e - 1) →
      S.h i u y = 0 := by
    intro i u y hy hyA
    change |T.coef i u| * T.ψ i u y * cut y = 0
    rw [hsupp y hy hyA, mul_zero]
  have hAv := hR0 S s e J hJ hnorm hsupp'
  have hR0one : 1 ≤ R0 := by
    obtain ⟨M, hM1, hMR, -⟩ := hAv [] (by simp) (by intro x _; simp)
      (by simp [Paper.occupiedHosts])
    exact le_trans (by exact_mod_cast hM1) hMR
  have hmax : max R0 1 = R0 := max_eq_left hR0one
  rw [hmax] at hdens ⊢
  obtain ⟨M, hM1, hMR, hMk⟩ := hAv L hL hsite hdens
  refine ⟨M, hM1, hMR, fun Lsel hLsel => ?_⟩
  set A := Finset.Icc s (s + 2 ^ e - 1) with hA
  have hAc : (A.card : ℝ) = 2 ^ e := by
    rw [hA, TransferCost.card_root]; push_cast; rfl
  have hApos : 0 < A.card := by
    have : (0 : ℝ) < A.card := by rw [hAc]; positivity
    exact_mod_cast this
  have hw : ∀ a ∈ L, 0 ≤ a.weight := fun a ha => (hL a ha).2.2.2.le
  have hlen1 : ∀ a : Fin L.length, 1 ≤ L[a].len := fun a => (hL _ (List.getElem_mem _)).2.2.1.1
  have hlenpts : ∀ (a : Fin L.length) i, L[a].center + b i * (L[a].len : ℤ) ∈ A := fun a i =>
    Subdivision.subset_of_isDyadicIn (hL _ (List.getElem_mem _)).2.1
      ((hL _ (List.getElem_mem _)).2.2.1.2.2.1 i)
  have hcb : ∀ y, 0 ≤ cut y ∧ cut y ≤ 1 := fun y => Nils.mem_Icc hmem y
  have hcutc : ∀ N : Fin L.length → ℕ, (∀ a, 1 ≤ N a) →
      (∀ a i, L[a].center + b i * (N a : ℤ) ∈ A) →
      ∑ a : Fin L.length, L[a].weight *
        |Paper.intAverage b T.W (N a) L[a].center -
          Paper.intAverage b (fun i y => T.W i y * cut y) (N a) L[a].center| ≤
        ξ / 5 * A.card := by
    intro N hN hpts
    have h := hcc T s e K hK' cut hcb C₀ L hL hsite N hN hpts
    refine h.trans ?_
    have hr0 : 0 ≤ ((A.filter fun y => cut y ≠ 1).card / A.card : ℝ) := by positivity
    have hr : ((A.filter fun y => cut y ≠ 1).card / A.card : ℝ) ≤
        2 * Real.exp (-(Cstar * X ^ 2)) := by
      rw [div_le_iff₀ (by rw [hAc]; positivity), hAc]
      exact hcard
    exact mul_le_mul_of_nonneg_right (TransferCost.cut_term hCcut m hq hK hξ hCs4 hr0 hr)
      (Nat.cast_nonneg _)
  have hc1 := hcutc (fun a => L[a].len) hlen1 hlenpts
  have hc2 := hcutc Lsel (fun a => (hlen1 a).trans (hLsel a).1) (fun a i => (hLsel a).2.2 i)
  have hsmall' : MarksSmall b S s e J Jstar C1p := fun τ hτ =>
    ⟨(hsmall τ hτ).1, (hsmall τ hτ).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  have hu := unmarked_cost b C₀ S s e J Jstar C1p M hsmall' hm hC1p0 L hL hsite
    (fun a => L[a].len) Lsel (fun a => ⟨le_rfl, (hLsel a).1, (hLsel a).2.1⟩)
  have hum : (Real.exp q + 1) ^ m * C1p * Real.exp (-(Cstar * X ^ 2)) ≤ ξ / 5 :=
    TransferCost.unmarked_term hC1p0 m hq hK hξ hCs5
  have hu' : (Real.exp q + 1) ^ m * C1p * Real.exp (-(Cstar * X ^ 2)) * 2 ^ e ≤ ξ / 5 * 2 ^ e :=
    mul_le_mul_of_nonneg_right hum (by positivity)
  have hmk := marked_cost b S J A L M (fun a => L[a].len) Lsel hw hApos
  have hm1 := hMk 1 le_rfl (fun a => L[a].len)
    (fun a => by rw [one_mul]; exact ⟨le_rfl, (hLsel a).1.trans (hLsel a).2.1⟩)
  have hm2 := hMk 1 le_rfl Lsel (fun a => by rw [one_mul]; exact ⟨(hLsel a).1, (hLsel a).2.1⟩)
  rw [one_mul] at hm1 hm2
  have hdec := transfer_decomp b T cut hmem J A L M hw (fun a => L[a].len) Lsel
  have hmkb : (A.card : ℝ) * (markedMass b S J Finset.univ A L M (fun a => L[a].len) +
      markedMass b S J Finset.univ A L M Lsel) ≤ A.card * (ξ / 10 + ξ / 10) :=
    mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (Nat.cast_nonneg _)
  have hfinal : ∀ P : ℝ, 0 ≤ P →
      ξ / 5 * P + ξ / 5 * P + ξ / 5 * P + P * (ξ / 10 + ξ / 10) ≤ ξ * P := fun P hP => by
    linarith only [mul_nonneg hξ.le hP]
  have hf := hfinal (A.card : ℝ) (Nat.cast_nonneg _)
  rw [← hAc] at hu hu'
  linarith only [hdec, hc1, hc2, hu, hu', hmk, hmkb, hf]

end MultilinearJumps

end
