module

public import MultipleRecurrence.Nilseq.SeparationCoord
public import MultipleRecurrence.Nilseq.CompatUnique
public import MultipleRecurrence.Nilseq.TauQuant
public import MultipleRecurrence.Nilseq.ClosureModel
public import MultipleRecurrence.Nilseq.LabelExt

/-! # Property N4 layer: Step 3, the temporal bound and the contradiction

The abstract part of the separation argument (source lines 332-333): two splittings of the same map
into the same subalgebra, one at the sides `A` and one at the larger sides `A' ≥ A` with
`A_i e^Z ≤ A'_i` for the time sides, have the same normal representative (`compat_unique`), whose
visible size at `A` is then at most `e^{-Z}` times a controlled constant; this contradicts a
visible size `≥ e^{-t}`. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace W72A

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L)

theorem deg_le_of_mem_idxBox {α : MultiIndex} (h : α ∈ idxBox s) : deg α ≤ 3 * s := by
  have h1 : ∀ i, α i ≤ s := by
    intro i
    have := Finset.mem_Iic.mp h i
    simpa using this
  rw [ClosureAux.deg_eq_sum, Fin.sum_univ_three]
  have := h1 0; have := h1 1; have := h1 2
  omega

theorem visible_congr (A : Var → ℝ) {g g' : AMap F} (h : g.AgreeUpTo (3 * s) g') :
    g.visible b A = g'.visible b A := by
  unfold AMap.visible
  congr 1
  apply Finset.sup_congr rfl
  intro α hα
  have hα' := deg_le_of_mem_idxBox (Finset.mem_filter.mp hα).1
  have : g.coefNorm b α = g'.coefNorm b α := by
    unfold AMap.coefNorm AMap.coef
    rw [h α hα']
  rw [this]

theorem coefNorm_le {g : AMap F} (α : MultiIndex) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |g.coef b α i| ≤ c) : g.coefNorm b α ≤ (Fintype.card ι : ℝ) * c := by
  unfold AMap.coefNorm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc ∑ i, g.coef b α i ^ 2 ≤ ∑ _i : ι, c ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := h i
        calc g.coef b α i ^ 2 = |g.coef b α i| ^ 2 := (sq_abs _).symm
          _ ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    _ = (Fintype.card ι : ℝ) * c ^ 2 := by simp
    _ ≤ ((Fintype.card ι : ℝ) * c) ^ 2 := by
        rw [mul_pow]
        have : (1 : ℝ) ≤ Fintype.card ι ∨ (Fintype.card ι : ℝ) = 0 := by
          rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
          · right; simp [h0]
          · left; exact_mod_cast h0
        rcases this with h1 | h0
        · have h2 : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg c)
        · rw [h0]; simp

theorem monomialScale_eq_prod (A : Var → ℝ) (α : MultiIndex) :
    monomialScale A α = ∏ i : Var, A i ^ α i := by
  unfold monomialScale
  exact Finsupp.prod_fintype _ _ (fun i => pow_zero _)

/-- the ratio of two monomial scales at the temporal indices -/
theorem scale_ratio_le {A A' : Var → ℝ} {Z : ℝ} (hA : ∀ i, 0 < A i) (hle : ∀ i, A i ≤ A' i)
    (hrat : ∀ i, i ≠ 0 → A i * Real.exp Z ≤ A' i) {α : MultiIndex} (hα : Temporal α) :
    monomialScale A α / monomialScale A' α ≤ Real.exp (-Z) := by
  have hA' : ∀ i, 0 < A' i := fun i => (hA i).trans_le (hle i)
  rw [monomialScale_eq_prod, monomialScale_eq_prod, ← Finset.prod_div_distrib]
  simp only [← div_pow]
  have hr0 : ∀ i, 0 ≤ A i / A' i := fun i => (div_pos (hA i) (hA' i)).le
  have hr1 : ∀ i, A i / A' i ≤ 1 := fun i => (div_le_one (hA' i)).mpr (hle i)
  have hre : ∀ i, i ≠ 0 → A i / A' i ≤ Real.exp (-Z) := by
    intro i hi
    rw [div_le_iff₀ (hA' i), Real.exp_neg]
    have := hrat i hi
    have hz := Real.exp_pos Z
    rw [inv_mul_eq_div, le_div_iff₀ hz]
    exact this
  have hpow0 : ∀ i, 0 ≤ (A i / A' i) ^ α i := fun i => pow_nonneg (hr0 i) _
  have hpow1 : ∀ i, (A i / A' i) ^ α i ≤ 1 := fun i => pow_le_one₀ (hr0 i) (hr1 i)
  have hex : 0 ≤ Real.exp (-Z) := (Real.exp_pos _).le
  rw [Fin.prod_univ_three]
  have h1 : α 1 ≠ 0 → (A 1 / A' 1) ^ α 1 ≤ Real.exp (-Z) := fun hne =>
    (pow_le_of_le_one (hr0 1) (hr1 1) hne).trans (hre 1 (by decide))
  have h2 : α 2 ≠ 0 → (A 2 / A' 2) ^ α 2 ≤ Real.exp (-Z) := fun hne =>
    (pow_le_of_le_one (hr0 2) (hr1 2) hne).trans (hre 2 (by decide))
  have ha := hpow0 0; have ha1 := hpow1 0
  have hb := hpow0 1; have hb1 := hpow1 1
  have hc := hpow0 2; have hc1 := hpow1 2
  by_cases hα1 : α 1 = 0
  · have hα2 : α 2 ≠ 0 := by
      intro h2'; unfold Temporal at hα; omega
    have := h2 hα2
    calc _ ≤ 1 * (A 2 / A' 2) ^ α 2 :=
          mul_le_mul (by nlinarith) le_rfl hc zero_le_one
      _ = (A 2 / A' 2) ^ α 2 := one_mul _
      _ ≤ _ := this
  · have := h1 hα1
    calc _ ≤ (A 0 / A' 0) ^ α 0 * (A 1 / A' 1) ^ α 1 * 1 :=
          mul_le_mul_of_nonneg_left hc1 (mul_nonneg ha hb)
      _ = (A 0 / A' 0) ^ α 0 * (A 1 / A' 1) ^ α 1 := mul_one _
      _ ≤ 1 * (A 1 / A' 1) ^ α 1 := mul_le_mul_of_nonneg_right ha1 hb
      _ = (A 1 / A' 1) ^ α 1 := one_mul _
      _ ≤ _ := this

theorem visible_le_of_slow {A A' : Var → ℝ} {B Z : ℝ} (hA : ∀ i, 0 < A i) (hle : ∀ i, A i ≤ A' i)
    (hrat : ∀ i, i ≠ 0 → A i * Real.exp Z ≤ A' i) (hB : 0 ≤ B) {g : AMap F}
    (hs : g.IsSlow b A' B) : g.visible b A ≤ (Fintype.card ι : ℝ) * B * Real.exp (-Z) := by
  have hA' : ∀ i, 0 < A' i := fun i => (hA i).trans_le (hle i)
  have hc : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * B * Real.exp (-Z) := by positivity
  unfold AMap.visible
  have hsup : ((idxBox s).filter Temporal).sup
      (fun α => Real.toNNReal (monomialScale A α * g.coefNorm b α)) ≤
        Real.toNNReal ((Fintype.card ι : ℝ) * B * Real.exp (-Z)) := by
    refine Finset.sup_le fun α hα => ?_
    apply Real.toNNReal_le_toNNReal
    have hα' := Finset.mem_filter.mp hα
    have hpos := monomialScale_pos hA α
    have hpos' := monomialScale_pos hA' α
    have hc' : 0 ≤ B / monomialScale A' α := div_nonneg hB hpos'.le
    have h1 := coefNorm_le b α hc' (hs α)
    have hr := scale_ratio_le hA hle hrat hα'.2
    calc monomialScale A α * g.coefNorm b α
        ≤ monomialScale A α * ((Fintype.card ι : ℝ) * (B / monomialScale A' α)) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = (Fintype.card ι : ℝ) * B * (monomialScale A α / monomialScale A' α) := by ring
      _ ≤ (Fintype.card ι : ℝ) * B * Real.exp (-Z) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
  calc _ ≤ ((Real.toNNReal ((Fintype.card ι : ℝ) * B * Real.exp (-Z)) : NNReal) : ℝ) :=
        NNReal.coe_le_coe.mpr hsup
    _ = _ := Real.coe_toNNReal _ hc

theorem bd_mono {p : ℝ} (hp : 0 ≤ p) {C C' : ℕ} (h1 : 1 ≤ C) (hC : C ≤ C') :
    (p + C) ^ C ≤ (p + C') ^ C' := by
  have hb : (1 : ℝ) ≤ p + C := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast h1
    linarith
  have hCC : (C : ℝ) ≤ C' := by exact_mod_cast hC
  calc (p + C) ^ C ≤ (p + C') ^ C := pow_le_pow_left₀ (by linarith) (by linarith) C
    _ ≤ (p + C') ^ C' := pow_le_pow_right₀ (by linarith) hC

end

/-- the contradiction of the separation argument: two splittings of the same map into the same
subalgebra at nested sides have the same normal representative, which is small at the earlier
sides. -/
theorem sep_contradiction (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} {ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ (U : MGSub F), U.HeightLE b p → ∀ (t P : ℝ), 0 ≤ t → t ≤ p →
      0 ≤ P → P ≤ p → ∀ (A A' : Var → ℝ) (Z : ℝ), (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      (∀ i, A i ≤ A' i) → (∀ i, i ≠ 0 → A i * Real.exp Z ≤ A' i) →
      t + (p + C) ^ C + P + p + 1 ≤ Z →
      ∀ (q : AMap F), q.Normalized → ∀ (m m' : ℕ) (Sp : Splitting b A (Real.exp t) m U q)
        (_ : Splitting b A' (Real.exp P) m' U q),
        (m : ℝ) ≤ Real.exp t → (m' : ℝ) ≤ Real.exp P → 0 < m → 0 < m' →
        ∀ E' : AMap F, Sp.E.IsTau b U E' → Real.exp (-t) ≤ E'.visible b A → False := by
  obtain ⟨Cu, hCu, hu⟩ := compat_unique s
  obtain ⟨Ct, hCt, htv⟩ := tau_visible_le s
  refine ⟨Cu + Ct, by omega, ?_⟩
  intro L ι _ _ _ F b p hp hb U hU t P ht0 htp hP0 hPp A A' Z hA hAA' hrat hZ q hq m m' Sp Sp'
    hm hm' hm0 hm0' E' hE' hvis
  have hApos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le (Real.exp_pos _) (hA i)
  have hAu : ∀ i, Real.exp ((p + Cu) ^ Cu) ≤ A i := fun i =>
    (Real.exp_le_exp.mpr (bd_mono hp (by omega) (by omega))).trans (hA i)
  obtain ⟨-, -, hE⟩ := hu F b p hp hb U hU A hAu (3 * s) q q hq hq (fun _ _ => rfl) m m'
    (splitRelax hApos (Real.exp_le_exp.mpr htp) Sp)
    (splitRelax hApos (Real.exp_le_exp.mpr hPp) (splitMonoSides (A := A') (A' := A) hApos hAA' Sp'))
    (hm.trans (Real.exp_le_exp.mpr htp)) (hm'.trans (Real.exp_le_exp.mpr hPp)) hm0 hm0'
  obtain ⟨E₂, hE₂, -⟩ := exists_unique_tau b U Sp'.E Sp'.E_norm
  have hag := hE E' E₂ (by rw [splitRelax_E]; exact hE')
    (by rw [splitRelax_E, splitMonoSides_E]; exact hE₂)
  have hv := visible_congr b A hag
  have hslowE : Sp'.E.IsSlow b A (Real.exp p) := by
    have := (splitRelax hApos (Real.exp_le_exp.mpr hPp)
      (splitMonoSides (A := A') (A' := A) hApos hAA' Sp')).slow
    rwa [splitRelax_E, splitMonoSides_E] at this
  have h1 := htv F b p hp hb U A hApos Sp'.E E₂ Sp'.E_norm hslowE hE₂
  have hZ0 : 0 ≤ Z := by
    have : 0 ≤ (p + ((Cu + Ct : ℕ) : ℝ)) ^ (Cu + Ct) := by positivity
    linarith
  have h2 := visible_le_of_slow b hApos hAA' hrat (Real.exp_pos P).le Sp'.slow
  have hcard : (Fintype.card ι : ℝ) ≤ Real.exp p := hb.1.trans (by linarith [Real.add_one_le_exp p])
  have hQ : (p + Ct) ^ Ct ≤ (p + ((Cu + Ct : ℕ) : ℝ)) ^ (Cu + Ct) := bd_mono hp (by omega) (by omega)
  have h3 : Real.exp (-t) ≤ Real.exp ((p + Ct) ^ Ct) * (Real.exp p * Real.exp P * Real.exp (-Z)) := by
    calc Real.exp (-t) ≤ E'.visible b A := hvis
      _ = E₂.visible b A := hv
      _ ≤ Real.exp ((p + Ct) ^ Ct) * Sp'.E.visible b A := h1
      _ ≤ Real.exp ((p + Ct) ^ Ct) * ((Fintype.card ι : ℝ) * Real.exp P * Real.exp (-Z)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := Real.exp_pos P
          have := Real.exp_pos (-Z)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Real.exp_pos P).le)
            (Real.exp_pos _).le
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h3
  linarith

end W72A

end MultilinearJumps.Nilseq

end
