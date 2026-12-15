module

public import MultipleRecurrence.Nilseq.ClosureBCH

/-!
# Closure layer: slow product closure

`slow_product_closure`: a product of at most `k` slow adapted maps is slow, with a bound
`exp((p + C)^C)`.  The proof embeds the maps into `Rg ⊗ L`, uses the BCH coordinate polynomials
and the submultiplicative weighted norm `Rg.wn`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace ClosureAux

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι]

theorem coef_one (b : Module.Basis ι ℚ L) (α : MultiIndex) (i : ι) :
    (1 : AMap F).coef b α i = 0 := by
  simp [AMap.coef, AMap.log, NilpotentLieBCHGroup.coord_one]

theorem xc_one (b : Module.Basis ι ℚ L) (i : ι) : xc b (1 : AMap F) i = 0 := by
  apply Rg.ext
  intro α
  rw [coeff_xc, coef_one, Rg.coeff_zero]

theorem coefNorm_one (b : Module.Basis ι ℚ L) (α : MultiIndex) :
    (1 : AMap F).coefNorm b α = 0 := by
  simp [AMap.coefNorm, coef_one]

theorem visible_one (b : Module.Basis ι ℚ L) (A : Var → ℝ) : (1 : AMap F).visible b A = 0 := by
  simp [AMap.visible, coefNorm_one]

theorem isSlow_one (b : Module.Basis ι ℚ L) (A : Var → ℝ) (hA : ∀ i, 0 < A i) {B : ℝ} (hB : 0 ≤ B) :
    (1 : AMap F).IsSlow b A B := by
  intro α i
  rw [coef_one, abs_zero]
  exact div_nonneg hB (monomialScale_pos A hA α).le

/-- the weighted norm of the coordinates of a slow map -/
theorem wn_xc_le {A : Var → ℝ} (hA : ∀ i, 0 < A i) (b : Module.Basis ι ℚ L) {g : AMap F} {Bs : ℝ}
    (hg : g.IsSlow b A Bs) (i : ι) : Rg.wn A (xc b g i) ≤ ((s + 1) ^ 3 : ℕ) * Bs := by
  rw [Rg.wn_eq_sum hA (supp_xc_subset b g i)]
  calc ∑ α ∈ idxBox s, monomialScale A α * |Rg.coeff α (xc b g i)|
      ≤ ∑ _α ∈ idxBox s, Bs := by
        apply Finset.sum_le_sum
        intro α _
        rw [coeff_xc]
        have := hg α i
        rw [le_div_iff₀ (monomialScale_pos A hA α)] at this
        linarith
    _ = (idxBox s).card * Bs := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((s + 1) ^ 3 : ℕ) * Bs := by
        have hB : 0 ≤ Bs := by
          have h0 := hg 0 i
          rw [monomialScale_zero, div_one] at h0
          exact (abs_nonneg _).trans h0
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_idxBox_le s) hB


/-- padding a list with units to length `k` -/
theorem finRange_map_getD {G : Type*} [Monoid G] (rs : List G) (k : ℕ) (h : rs.length ≤ k) :
    ((List.finRange k).map (fun j : Fin k => rs.getD j 1)).prod = rs.prod := by
  have hmap : (List.finRange k).map (fun j : Fin k => rs.getD j 1) =
      rs ++ List.replicate (k - rs.length) 1 := by
    apply List.ext_getElem
    · simp; omega
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      by_cases hn : n < rs.length
      · rw [List.getElem_append_left hn, List.getD_eq_getElem _ _ hn]
      · replace hn := not_lt.mp hn
        rw [List.getElem_append_right hn, List.getElem_replicate, List.getD_eq_default _ _ hn]
  rw [hmap, List.prod_append, List.prod_replicate, one_pow, mul_one]

theorem getD_slow {A : Var → ℝ} (hA : ∀ i, 0 < A i) (b : Module.Basis ι ℚ L) {B : ℝ} (hB : 0 ≤ B)
    (rs : List (AMap F)) (hrs : ∀ r ∈ rs, r.IsSlow b A B) (j : ℕ) : (rs.getD j 1).IsSlow b A B := by
  by_cases hj : j < rs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact hrs _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
    exact isSlow_one b A hA hB

theorem abs_coef_le_of_wn {A : Var → ℝ} (hA : ∀ i, 0 < A i) (b : Module.Basis ι ℚ L) (g : AMap F)
    (i : ι) {M : ℝ} (hM : Rg.wn A (xc b g i) ≤ M) (γ : MultiIndex) :
    |g.coef b γ i| ≤ M / monomialScale A γ := by
  rw [← coeff_xc]
  exact (Rg.abs_coeff_le_div hA _ γ).trans
    (div_le_div_of_nonneg_right hM (monomialScale_pos A hA γ).le)



theorem card_support_le_real {σ : Type*} {s k : ℕ} {ι : Type*} [Fintype ι] {p : ℝ}
    {Q : MvPolynomial σ ℚ}
    (h : Q.support.card ≤ (s + 1) * (Fintype.card (Fin k) * Fintype.card ι + 1) ^ s)
    (hι : (Fintype.card ι : ℝ) ≤ p) :
    (Q.support.card : ℝ) ≤ (s + 1) * (k * p + 1) ^ s := by
  have h3 : (Q.support.card : ℝ) ≤
      (s + 1) * ((Fintype.card (Fin k) * Fintype.card ι + 1 : ℕ) : ℝ) ^ s := by exact_mod_cast h
  refine h3.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  simp only [Fintype.card_fin]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

end

end ClosureAux

open ClosureAux in
theorem slow_product_closure (s k : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ A : Var → ℝ, (∀ i, 0 < A i) →
      ∀ rs : List (AMap F), rs.length ≤ k → (∀ r ∈ rs, r.IsSlow b A (Real.exp p)) →
        rs.prod.IsSlow b A (Real.exp ((p + C) ^ C)) := by
  obtain ⟨C0, hC0, hpoly⟩ := coord_poly s
  let R : Polynomial ℕ := Polynomial.C (s + 1) * (Polynomial.C k * Polynomial.X + 1) ^ s +
    (Polynomial.X + Polynomial.C (k + C0)) ^ C0 + Polynomial.C (((s + 1) ^ 3) ^ s) +
    Polynomial.C s * Polynomial.X
  obtain ⟨N, hN, hbud⟩ := exists_natPolynomial_eval_budget R
  refine ⟨N, hN, ?_⟩
  intro L ι _ _ _ F b p hp hb A hA rs hlen hrs γ i
  obtain ⟨P, hev, hdeg, hcard, hht⟩ := hpoly F b p k hp hb
  let r : Fin k → AMap F := fun j => rs.getD j 1
  have hexp : (1 : ℝ) ≤ Real.exp p := Real.one_le_exp hp
  have hr : ∀ j, (r j).IsSlow b A (Real.exp p) := fun j => getD_slow hA b (by positivity) rs hrs j
  have hprod : ((List.finRange k).map r).prod = rs.prod := finRange_map_getD rs k hlen
  set Bin : ℝ := ((s + 1) ^ 3 : ℕ) * Real.exp p with hBin
  have hn3 : (1 : ℝ) ≤ ((s + 1) ^ 3 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos s)
  have hBin1 : 1 ≤ Bin := by
    rw [hBin]
    nlinarith
  set E : ℝ := Real.exp ((p + k + C0) ^ C0) with hE
  have hEc : ∀ m, |(((P i).coeff m : ℚ) : ℝ)| ≤ E := fun m =>
    (rational_abs_real_le_numerator _).trans (hht i m).1
  have hwn : Rg.wn A (xc b rs.prod i) ≤ (P i).support.card * E * Bin ^ s := by
    rw [← hprod, hev r i]
    exact Rg.wn_aeval_le hA (P i) _ hBin1 hEc (fun ji => wn_xc_le hA b (hr ji.1) ji.2) (hdeg i)
  have hfin : ((P i).support.card : ℝ) * E * Bin ^ s ≤ Real.exp ((p + N) ^ N) := by
    have hbound := hbud p hp
    have hRev : R.eval₂ (Nat.castRingHom ℝ) p =
        (s + 1) * (k * p + 1) ^ s + (p + (k + C0 : ℕ)) ^ C0 + (((s + 1) ^ 3) ^ s : ℕ) + s * p := by
      simp [R, Polynomial.eval₂_pow]
    rw [hRev] at hbound
    have hc1 : ((P i).support.card : ℝ) ≤ (s + 1) * (k * p + 1) ^ s :=
      card_support_le_real (hcard i) hb.1
    have hc2 : ((s + 1) * (k * p + 1) ^ s : ℝ) ≤ Real.exp ((s + 1) * (k * p + 1) ^ s) := by
      linarith [Real.add_one_le_exp ((s + 1) * (k * p + 1 : ℝ) ^ s)]
    have hnB : ((((s + 1) ^ 3) ^ s : ℕ) : ℝ) ≤ Real.exp ((((s + 1) ^ 3) ^ s : ℕ) : ℝ) := by
      linarith [Real.add_one_le_exp ((((s + 1) ^ 3) ^ s : ℕ) : ℝ)]
    have hBs : Bin ^ s = ((((s + 1) ^ 3) ^ s : ℕ) : ℝ) * Real.exp (s * p) := by
      rw [hBin, mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    calc ((P i).support.card : ℝ) * E * Bin ^ s
        ≤ Real.exp ((s + 1) * (k * p + 1) ^ s) * E *
          (Real.exp ((((s + 1) ^ 3) ^ s : ℕ) : ℝ) * Real.exp (s * p)) := by
          rw [hBs]
          gcongr
          exact hc1.trans hc2
      _ = Real.exp ((s + 1) * (k * p + 1) ^ s + (p + (k + C0 : ℕ)) ^ C0 +
            (((s + 1) ^ 3) ^ s : ℕ) + s * p) := by
          rw [hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          push_cast
          ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr hbound
  exact abs_coef_le_of_wn hA b rs.prod i (hwn.trans hfin) γ

end MultilinearJumps.Nilseq

end
