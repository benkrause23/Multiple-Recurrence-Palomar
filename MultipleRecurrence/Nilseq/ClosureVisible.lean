module

public import MultipleRecurrence.Nilseq.ClosureRational

/-!
# Closure layer: visible size of a product

`visible_mul_le`: for slow `x, y`, `𝒱_A(xy) ≤ exp((p+C)^C) (𝒱_A x + 𝒱_A y)`.  Every monomial of a
BCH coordinate polynomial is evaluated at the coordinates of `x` and `y` in `Rg`; the temporal
part of such a product is controlled by the temporal parts of the factors (a Leibniz rule for
`Rg.nu`).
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

theorem visible_nonneg (b : Module.Basis ι ℚ L) (A : Var → ℝ) (g : AMap F) :
    0 ≤ g.visible b A := NNReal.coe_nonneg _

theorem coefNorm_nonneg (b : Module.Basis ι ℚ L) (g : AMap F) (α : MultiIndex) :
    0 ≤ g.coefNorm b α := Real.sqrt_nonneg _

theorem abs_coef_le_coefNorm (b : Module.Basis ι ℚ L) (g : AMap F) (α : MultiIndex) (i : ι) :
    |g.coef b α i| ≤ g.coefNorm b α := by
  unfold AMap.coefNorm
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => g.coef b α j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem coefNorm_le_sum (b : Module.Basis ι ℚ L) (g : AMap F) (α : MultiIndex) :
    g.coefNorm b α ≤ ∑ i, |g.coef b α i| := by
  unfold AMap.coefNorm
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |g.coef b α i|)
    (fun _ _ => abs_nonneg _)
  simpa only [sq_abs] using this

theorem le_visible {A : Var → ℝ} (hA : ∀ i, 0 < A i) (b : Module.Basis ι ℚ L) (g : AMap F)
    {α : MultiIndex} (hα : α ∈ idxBox s) (hT : Temporal α) :
    monomialScale A α * g.coefNorm b α ≤ g.visible b A := by
  unfold AMap.visible
  have hmem : α ∈ (idxBox s).filter Temporal := Finset.mem_filter.mpr ⟨hα, hT⟩
  have h := Finset.le_sup (f := fun α => Real.toNNReal (monomialScale A α * g.coefNorm b α)) hmem
  have h2 := NNReal.coe_le_coe.mpr h
  rw [Real.coe_toNNReal _ (mul_nonneg (monomialScale_pos A hA α).le (coefNorm_nonneg b g α))] at h2
  exact h2

theorem visible_le {A : Var → ℝ} (b : Module.Basis ι ℚ L) (g : AMap F) {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ α ∈ idxBox s, Temporal α → monomialScale A α * g.coefNorm b α ≤ X) :
    g.visible b A ≤ X := by
  unfold AMap.visible
  have : ((idxBox s).filter Temporal).sup
      (fun α => Real.toNNReal (monomialScale A α * g.coefNorm b α)) ≤ X.toNNReal := by
    apply Finset.sup_le
    intro α hα
    rw [Finset.mem_filter] at hα
    exact Real.toNNReal_le_toNNReal (h α hα.1 hα.2)
  have h2 := NNReal.coe_le_coe.mpr this
  rwa [Real.coe_toNNReal _ hX] at h2

/-- temporal size of the coordinates of a map in terms of its visible size -/
theorem nu_xc_le {A : Var → ℝ} (hA : ∀ i, 0 < A i) (b : Module.Basis ι ℚ L) (g : AMap F) (i : ι) :
    Rg.nu A (xc b g i) ≤ ((s + 1) ^ 3 : ℕ) * g.visible b A := by
  unfold Rg.nu
  have hsub : Rg.supp (Rg.tpart (xc b g i)) ⊆ (idxBox s).filter Temporal := by
    intro α hα
    rw [Rg.mem_supp, Rg.coeff_tpart] at hα
    by_cases hT : Temporal α
    · simp only [hT, ↓reduceIte] at hα
      exact Finset.mem_filter.mpr ⟨supp_xc_subset b g i (Rg.mem_supp.mpr hα), hT⟩
    · simp only [hT, ↓reduceIte] at hα
      exact absurd rfl hα
  rw [Rg.wn_eq_sum hA hsub]
  calc ∑ α ∈ (idxBox s).filter Temporal,
        monomialScale A α * |Rg.coeff α (Rg.tpart (xc b g i))|
      ≤ ∑ _α ∈ (idxBox s).filter Temporal, g.visible b A := by
        apply Finset.sum_le_sum
        intro α hα
        rw [Finset.mem_filter] at hα
        rw [Rg.coeff_tpart]; simp only [hα.2, ↓reduceIte]; rw [coeff_xc]
        exact (mul_le_mul_of_nonneg_left (abs_coef_le_coefNorm b g α i)
          (monomialScale_pos A hA α).le).trans (le_visible hA b g hα.1 hα.2)
    _ = ((idxBox s).filter Temporal).card * g.visible b A := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((s + 1) ^ 3 : ℕ) * g.visible b A := by
        apply mul_le_mul_of_nonneg_right _ (visible_nonneg b A g)
        exact_mod_cast (Finset.card_filter_le _ _).trans (card_idxBox_le s)

/-- a temporal coefficient is bounded by the temporal size -/
theorem abs_coef_le_nu {A : Var → ℝ} (hA : ∀ i, 0 < A i) (b : Module.Basis ι ℚ L) (g : AMap F)
    {α : MultiIndex} (hT : Temporal α) (i : ι) :
    monomialScale A α * |g.coef b α i| ≤ Rg.nu A (xc b g i) := by
  have h := Rg.abs_coeff_le hA (Rg.tpart (xc b g i)) α
  rw [Rg.coeff_tpart] at h
  simp only [hT, ↓reduceIte] at h
  rwa [coeff_xc] at h

end

end ClosureAux


open ClosureAux in
/-- product bound for the visible size (used at source lines 301-302): for slow
normalized `x, y`, `𝒱_A(xy) ≤ B (𝒱_A x + 𝒱_A y)`.  Every bracket term of the BCH expansion of a
temporal coefficient contains a temporal factor. -/
theorem visible_mul_le (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ A : Var → ℝ, (∀ i, 0 < A i) →
      ∀ x y : AMap F, x.Normalized → y.Normalized →
        x.IsSlow b A (Real.exp p) → y.IsSlow b A (Real.exp p) →
        (x * y).visible b A ≤ Real.exp ((p + C) ^ C) * (x.visible b A + y.visible b A) := by
  obtain ⟨C0, hC0, hpoly⟩ := coord_poly s
  let R : Polynomial ℕ := Polynomial.X + Polynomial.C (s + 1) *
      (Polynomial.C 2 * Polynomial.X + 1) ^ s + (Polynomial.X + Polynomial.C (2 + C0)) ^ C0 +
    Polynomial.C s + Polynomial.C ((s + 1) ^ 3) + Polynomial.C (((s + 1) ^ 3) ^ s) +
    Polynomial.C s * Polynomial.X
  obtain ⟨N, hN, hbud⟩ := exists_natPolynomial_eval_budget R
  refine ⟨N, hN, ?_⟩
  intro L ι _ _ _ F b p hp hb A hA x y hxn hyn hxs hys
  have _ := hxn
  have _ := hyn
  obtain ⟨P, hev, hdeg, hcard, hht⟩ := hpoly F b p 2 hp hb
  let r : Fin 2 → AMap F := ![x, y]
  have hprod : ((List.finRange 2).map r).prod = x * y := by simp [r, List.finRange_succ]
  have hexp : (1 : ℝ) ≤ Real.exp p := Real.one_le_exp hp
  have hn3 : (1 : ℝ) ≤ ((s + 1) ^ 3 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos s)
  set Bin : ℝ := ((s + 1) ^ 3 : ℕ) * Real.exp p with hBin
  have hBin1 : 1 ≤ Bin := by
    rw [hBin]
    nlinarith
  set W : ℝ := x.visible b A + y.visible b A with hW
  have hW0 : 0 ≤ W := add_nonneg (visible_nonneg b A x) (visible_nonneg b A y)
  set V : ℝ := ((s + 1) ^ 3 : ℕ) * W with hV
  have hV0 : 0 ≤ V := by positivity
  set E : ℝ := Real.exp ((p + 2 + C0) ^ C0) with hE
  have hwnr : ∀ (j : Fin 2) (i : ι), Rg.wn A (xc b (r j) i) ≤ Bin := by
    intro j i
    fin_cases j
    · exact wn_xc_le hA b hxs i
    · exact wn_xc_le hA b hys i
  have hnur : ∀ (j : Fin 2) (i : ι), Rg.nu A (xc b (r j) i) ≤ V := by
    intro j i
    fin_cases j
    · exact (nu_xc_le hA b x i).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (visible_nonneg b A y)) (by positivity))
    · exact (nu_xc_le hA b y i).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (visible_nonneg b A x)) (by positivity))
  -- the constant
  have hK : (Fintype.card ι : ℝ) * (((s + 1) * (2 * p + 1) ^ s : ℝ) * E * (s * Bin ^ s *
      ((s + 1) ^ 3 : ℕ))) ≤ Real.exp ((p + N) ^ N) := by
    have hbound := hbud p hp
    have hRev : R.eval₂ (Nat.castRingHom ℝ) p =
        p + (s + 1) * (2 * p + 1) ^ s + (p + (2 + C0 : ℕ)) ^ C0 + s + (((s + 1) ^ 3 : ℕ) : ℝ) +
          ((((s + 1) ^ 3) ^ s : ℕ) : ℝ) + s * p := by
      simp [R, Polynomial.eval₂_pow]
    rw [hRev] at hbound
    have hex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
    have hBs : Bin ^ s = ((((s + 1) ^ 3) ^ s : ℕ) : ℝ) * Real.exp (s * p) := by
      rw [hBin, mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    have hι : (Fintype.card ι : ℝ) ≤ p := hb.1
    have hQ0 : (0 : ℝ) ≤ (s + 1) * (2 * p + 1) ^ s := by positivity
    calc (Fintype.card ι : ℝ) * (((s + 1) * (2 * p + 1) ^ s : ℝ) * E * (s * Bin ^ s *
          ((s + 1) ^ 3 : ℕ)))
        ≤ Real.exp p * (Real.exp ((s + 1) * (2 * p + 1) ^ s) * E *
          (Real.exp (s : ℝ) * ((Real.exp ((((s + 1) ^ 3) ^ s : ℕ) : ℝ)) * Real.exp (s * p)) *
            Real.exp (((s + 1) ^ 3 : ℕ) : ℝ))) := by
          rw [hBs]
          gcongr
          all_goals first | exact hex _ | exact hι.trans (hex p)
      _ = Real.exp (p + (s + 1) * (2 * p + 1) ^ s + (p + (2 + C0 : ℕ)) ^ C0 + s +
            (((s + 1) ^ 3 : ℕ) : ℝ) + ((((s + 1) ^ 3) ^ s : ℕ) : ℝ) + s * p) := by
          rw [hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add, ← Real.exp_add]
          push_cast
          ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr hbound
  apply visible_le b (x * y) (mul_nonneg (Real.exp_nonneg _) hW0)
  intro α hα hT
  have hT' : monomialScale A α * (x * y).coefNorm b α ≤ ∑ i, Rg.nu A (xc b (x * y) i) := by
    calc monomialScale A α * (x * y).coefNorm b α
        ≤ monomialScale A α * ∑ i, |(x * y).coef b α i| :=
          mul_le_mul_of_nonneg_left (coefNorm_le_sum b _ α) (monomialScale_pos A hA α).le
      _ = ∑ i, monomialScale A α * |(x * y).coef b α i| := Finset.mul_sum _ _ _
      _ ≤ ∑ i, Rg.nu A (xc b (x * y) i) :=
          Finset.sum_le_sum fun i _ => abs_coef_le_nu hA b _ hT i
  refine hT'.trans ?_
  have hEc : ∀ i m, |(((P i).coeff m : ℚ) : ℝ)| ≤ E := fun i m =>
    (rational_abs_real_le_numerator _).trans (hht i m).1
  have hnu : ∀ i, Rg.nu A (xc b (x * y) i) ≤
      ((P i).support.card : ℝ) * E * (s * Bin ^ s * V) := by
    intro i
    rw [← hprod, hev r i]
    exact Rg.nu_aeval_le hA (P i) _ hBin1 hV0 (hEc i) (fun ji => hwnr ji.1 ji.2)
      (fun ji => hnur ji.1 ji.2) (hdeg i)
  have hQ : ∀ i, ((P i).support.card : ℝ) ≤ (s + 1) * (2 * p + 1) ^ s := fun i => by
    have := card_support_le_real (hcard i) hb.1
    simpa using this
  have hE0 : 0 ≤ E := (Real.exp_nonneg _)
  calc ∑ i, Rg.nu A (xc b (x * y) i)
      ≤ ∑ _i : ι, (((s + 1) * (2 * p + 1) ^ s : ℝ) * E * (s * Bin ^ s * V)) := by
        apply Finset.sum_le_sum
        intro i _
        refine (hnu i).trans ?_
        gcongr
        exact hQ i
    _ = (Fintype.card ι : ℝ) * (((s + 1) * (2 * p + 1) ^ s : ℝ) * E * (s * Bin ^ s *
          ((s + 1) ^ 3 : ℕ))) * W := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hV]
        ring
    _ ≤ Real.exp ((p + N) ^ N) * W := mul_le_mul_of_nonneg_right hK hW0

end MultilinearJumps.Nilseq

end
