module

public import MultipleRecurrence.Nilseq.ClosureSlow

/-!
# Closure layer: rational product closure and `AMap.IsRational.mul_right`

`AMap.IsRational.mul_right` (a common denominator `m` is also a common denominator `m n`) and
`rational_product_closure`: a product of at most `k` maps with common denominator `l` has a common
denominator `m` with `l ∣ m` and `m ≤ exp((p + C)^C)`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}

/-- a common denominator `m` is also a common denominator `m n` (grid inclusion; used to compare
`R` and the lift of `R̄` in `motion_lift`). -/
theorem AMap.IsRational.mul_right {ι : Type*} [Fintype ι] {b : Module.Basis ι ℚ L} {m : ℕ}
    {g : AMap F} (h : g.IsRational b m) (n : ℕ) (hn : 0 < n) : g.IsRational b (m * n) := by
  refine ⟨Nat.mul_pos h.1 hn, ?_⟩
  exact realDenominatorGrid_subset_of_dvd h.1 (dvd_mul_right m n) h.2

end

namespace ClosureAux

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι]

theorem gd_of_isRational (b : Module.Basis ι ℚ L) {l : ℕ} {g : AMap F} (h : g.IsRational b l)
    (i : ι) : Rg.Gd l (xc b g i) := by
  intro α
  obtain ⟨z, hz⟩ := h.2
  have := congrFun hz (α, i)
  change (z (α, i) : ℝ) = (l : ℝ) * g.coef b α i at this
  rw [Rg.mem_ZZ_iff] at *
  rw [coeff_xc]
  exact ⟨z (α, i), this⟩

theorem isRational_of_gd (b : Module.Basis ι ℚ L) {m : ℕ} (hm : 0 < m) {g : AMap F}
    (h : ∀ i, Rg.Gd m (xc b g i)) : g.IsRational b m := by
  refine ⟨hm, ?_⟩
  have h' : ∀ z : MultiIndex × ι, ∃ n : ℤ, (n : ℝ) = (m : ℝ) * g.coef b z.1 z.2 := by
    intro z
    have := h z.2 z.1
    rwa [coeff_xc, Rg.mem_ZZ_iff] at this
  choose n hn using h'
  exact ⟨n, funext fun z => hn z⟩

theorem isRational_one (b : Module.Basis ι ℚ L) {l : ℕ} (hl : 0 < l) :
    (1 : AMap F).IsRational b l := by
  apply isRational_of_gd b hl
  intro i
  rw [xc_one]
  intro α
  simp [Rg.ZZ.zero_mem]

theorem getD_rational (b : Module.Basis ι ℚ L) {l : ℕ} (hl : 0 < l) (rs : List (AMap F))
    (hrs : ∀ r ∈ rs, r.IsRational b l) (j : ℕ) : (rs.getD j 1).IsRational b l := by
  by_cases hj : j < rs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact hrs _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
    exact isRational_one b hl

theorem exists_int_of_den_dvd (q : ℚ) (D : ℕ) (h : q.den ∣ D) : ∃ n : ℤ, (D : ℝ) * (q : ℝ) = n := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t * q.num, ?_⟩
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [ht, Rat.cast_def]
  push_cast
  field_simp

end

end ClosureAux

open ClosureAux in
theorem rational_product_closure (s k : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
      ∀ rs : List (AMap F), rs.length ≤ k → (∀ r ∈ rs, r.IsRational b l) →
        rs.prod.IsRational b m := by
  obtain ⟨C0, hC0, hpoly⟩ := coord_poly s
  let R : Polynomial ℕ := Polynomial.X * (Polynomial.C (s + 1) *
      (Polynomial.C k * Polynomial.X + 1) ^ s * (Polynomial.X + Polynomial.C (k + C0)) ^ C0) +
    Polynomial.C (s + 1) * Polynomial.X
  obtain ⟨N, hN, hbud⟩ := exists_natPolynomial_eval_budget R
  refine ⟨N, hN, ?_⟩
  intro L ι _ _ _ F b p hp hb l hl hlp
  obtain ⟨P, hev, hdeg, hcard, hht⟩ := hpoly F b p k hp hb
  let D : ℕ := ∏ i, ∏ m ∈ (P i).support, ((P i).coeff m).den
  have hDpos : 0 < D :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun m _ => ((P i).coeff m).den_pos
  refine ⟨D * l ^ (s + 1), Nat.mul_pos hDpos (pow_pos hl _), ?_,
    dvd_mul_of_dvd_right (dvd_pow_self l (Nat.succ_ne_zero s)) D, ?_⟩
  · have hbound := hbud p hp
    have hRev : R.eval₂ (Nat.castRingHom ℝ) p =
        p * ((s + 1) * (k * p + 1) ^ s * (p + (k + C0 : ℕ)) ^ C0) + (s + 1) * p := by
      simp [R, Polynomial.eval₂_pow]
    rw [hRev] at hbound
    set Eexp : ℝ := Real.exp ((p + k + C0) ^ C0) with hE
    have hE1 : 1 ≤ Eexp := Real.one_le_exp (by positivity)
    have hDle : (D : ℝ) ≤ Eexp ^ (∑ i, (P i).support.card) := by
      calc (D : ℝ) = ∏ i, ∏ m ∈ (P i).support, (((P i).coeff m).den : ℝ) := by simp [D]
        _ ≤ ∏ i, ∏ m ∈ (P i).support, Eexp := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
          · intro i _
            apply Finset.prod_le_prod₀
            · intro m _
              exact Nat.cast_nonneg _
            · intro m _
              exact (hht i m).2
        _ = Eexp ^ (∑ i, (P i).support.card) := by
          simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    have hsum : ((∑ i, (P i).support.card : ℕ) : ℝ) ≤ p * ((s + 1) * (k * p + 1) ^ s) := by
      push_cast
      calc ∑ i, ((P i).support.card : ℝ) ≤ ∑ _i : ι, ((s + 1) * (k * p + 1) ^ s : ℝ) :=
            Finset.sum_le_sum fun i _ => card_support_le_real (hcard i) hb.1
        _ = Fintype.card ι * ((s + 1) * (k * p + 1) ^ s) := by simp
        _ ≤ p * ((s + 1) * (k * p + 1) ^ s) :=
            mul_le_mul_of_nonneg_right hb.1 (by positivity)
    have ha2 : 0 ≤ ((p + (k + C0 : ℕ)) ^ C0 : ℝ) := by positivity
    have hDexp : (D : ℝ) ≤
        Real.exp (p * ((s + 1) * (k * p + 1) ^ s * (p + (k + C0 : ℕ)) ^ C0)) := by
      refine hDle.trans ?_
      rw [hE, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      calc (∑ i, ((P i).support.card : ℝ)) * (p + k + C0) ^ C0
          ≤ (p * ((s + 1) * (k * p + 1) ^ s)) * (p + k + C0) ^ C0 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            push_cast at hsum
            exact hsum
        _ = _ := by ring
    have hl' : (l : ℝ) ^ (s + 1) ≤ Real.exp ((s + 1) * p) := by
      calc (l : ℝ) ^ (s + 1) ≤ (Real.exp p) ^ (s + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hlp _
        _ = Real.exp ((s + 1) * p) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc ((D * l ^ (s + 1) : ℕ) : ℝ) = (D : ℝ) * (l : ℝ) ^ (s + 1) := by push_cast; ring
      _ ≤ Real.exp (p * ((s + 1) * (k * p + 1) ^ s * (p + (k + C0 : ℕ)) ^ C0)) *
          Real.exp ((s + 1) * p) := mul_le_mul hDexp hl' (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (p * ((s + 1) * (k * p + 1) ^ s * (p + (k + C0 : ℕ)) ^ C0) + (s + 1) * p) :=
          (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hbound
  · intro rs hlen hrs
    let r : Fin k → AMap F := fun j => rs.getD j 1
    have hprod : ((List.finRange k).map r).prod = rs.prod := finRange_map_getD rs k hlen
    have hr : ∀ j, (r j).IsRational b l := fun j => getD_rational b hl rs hrs j
    rw [← hprod]
    apply isRational_of_gd b (Nat.mul_pos hDpos (pow_pos hl _))
    intro i
    rw [hev r i]
    have hD : ∀ m, ∃ n : ℤ, (D : ℝ) * (((P i).coeff m : ℚ) : ℝ) = n := by
      intro m
      by_cases hm : m ∈ (P i).support
      · apply exists_int_of_den_dvd
        exact (Finset.dvd_prod_of_mem (fun m => ((P i).coeff m).den) hm).trans
          (Finset.dvd_prod_of_mem (fun i => ∏ m ∈ (P i).support, ((P i).coeff m).den)
            (Finset.mem_univ i))
      · refine ⟨0, ?_⟩
        rw [MvPolynomial.notMem_support_iff.mp hm]
        simp
    have := Rg.Gd_aeval (P i) (fun ji : Fin k × ι => xc b (r ji.1) ji.2) (l := l) (D := D) (s := s)
      (fun ji => gd_of_isRational b (hr ji.1) ji.2) hD (hdeg i)
    have h2 := Rg.Gd_mul_nat this l
    rwa [show D * l ^ s * l = D * l ^ (s + 1) by ring] at h2

end MultilinearJumps.Nilseq

end
