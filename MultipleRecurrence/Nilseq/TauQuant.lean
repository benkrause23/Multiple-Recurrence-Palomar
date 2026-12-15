module

public import MultipleRecurrence.Nilseq.ClosureVisible
public import MultipleRecurrence.Nilseq.TauHom

/-!
# Normal representative `τ_U`: slowness and visible size

The degree recursion of `TauExists` is run with the quantitative closure lemmas
(`slow_product_closure` for the defect `(e d)_α`, `visible_mul_le` for its temporal part); each
step costs the budget `q ↦ (q + C)^C`, and orthogonal projections are contractions of the Euclidean
norm of the coordinates, so no rationality of `U` is used.  After `s` steps the recursion has
produced `τ_U(E)` with `IsSlow` bound `exp((p+C)^C)` (`tau_slow`) and visible size at most
`exp((p+C)^C) · 𝒱_A(E)` (`tau_visible_le`).
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace TauAux

/-- the budget function `(q + C)^C` -/
noncomputable def bd (C : ℕ) (q : ℝ) : ℝ := (q + C) ^ C

theorem one_le_base {q : ℝ} (hq : 0 ≤ q) {C : ℕ} (hC : 1 ≤ C) : (1 : ℝ) ≤ q + C := by
  have : (1 : ℝ) ≤ C := by exact_mod_cast hC
  linarith

theorem le_bd {q : ℝ} (hq : 0 ≤ q) {C : ℕ} (hC : 1 ≤ C) : q + C ≤ bd C q := by
  unfold bd
  calc q + C = (q + C) ^ 1 := (pow_one _).symm
    _ ≤ (q + C) ^ C := pow_le_pow_right₀ (one_le_base hq hC) hC

theorem le_bd' {q : ℝ} (hq : 0 ≤ q) {C : ℕ} (hC : 1 ≤ C) : q ≤ bd C q := by
  have := le_bd hq hC
  have : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  linarith

theorem one_le_bd {q : ℝ} (hq : 0 ≤ q) {C : ℕ} (hC : 1 ≤ C) : 1 ≤ bd C q := by
  have := le_bd hq hC
  have : (1 : ℝ) ≤ C := by exact_mod_cast hC
  linarith

theorem bd_mono_C {q : ℝ} (hq : 0 ≤ q) {C C' : ℕ} (hC : 1 ≤ C) (h : C ≤ C') : bd C q ≤ bd C' q := by
  unfold bd
  have h1 : q + C ≤ q + C' := by
    have : (C : ℝ) ≤ C' := by exact_mod_cast h
    linarith
  calc (q + C) ^ C ≤ (q + C') ^ C := pow_le_pow_left₀ (by positivity) h1 _
    _ ≤ (q + C') ^ C' := pow_le_pow_right₀ (one_le_base hq (hC.trans h)) h

theorem bd_mono_q {C : ℕ} {q q' : ℝ} (hq : 0 ≤ q) (h : q ≤ q') : bd C q ≤ bd C q' := by
  unfold bd
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem two_bd_add_two_le {q : ℝ} (hq : 0 ≤ q) {C : ℕ} (hC : 2 ≤ C) :
    2 * bd C q + 2 ≤ bd (C + 2) q := by
  unfold bd
  have hx : (2 : ℝ) ≤ q + C := by
    have : (2 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  have hxC : (1 : ℝ) ≤ (q + C) ^ C := one_le_pow₀ (by linarith)
  have h4 : (4 : ℝ) ≤ (q + C) ^ 2 := by nlinarith
  calc 2 * (q + C) ^ C + 2 ≤ 4 * (q + C) ^ C := by linarith
    _ ≤ (q + C) ^ 2 * (q + C) ^ C := mul_le_mul_of_nonneg_right h4 (by linarith)
    _ = (q + C) ^ (C + 2) := by rw [← pow_add, Nat.add_comm 2 C]
    _ ≤ (q + ((C + 2 : ℕ) : ℝ)) ^ (C + 2) := by
        apply pow_le_pow_left₀ (by linarith)
        push_cast
        linarith

theorem bd_comp {p : ℝ} (hp : 0 ≤ p) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    bd m (bd k p) ≤ bd (k * m + k + m) p := by
  unfold bd
  set x := p + k with hx
  have hx1 : 1 ≤ x := one_le_base hp hk
  have hmm : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : x ^ k + m ≤ (x + m) ^ k := by
    have := pow_add_pow_le (show 0 ≤ x by linarith) (show (0 : ℝ) ≤ m by linarith)
      (show k ≠ 0 by omega)
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ k := by
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ k := pow_le_pow_right₀ hmm hk
    linarith
  have h2 : x + m ≤ p + ((k * m + k + m : ℕ) : ℝ) := by
    rw [hx]
    push_cast
    have : (0 : ℝ) ≤ (k : ℝ) * m := by positivity
    linarith
  calc (x ^ k + m) ^ m ≤ ((x + m) ^ k) ^ m :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = (x + m) ^ (k * m) := by rw [← pow_mul]
    _ ≤ (p + ((k * m + k + m : ℕ) : ℝ)) ^ (k * m) :=
        pow_le_pow_left₀ (by positivity) h2 _
    _ ≤ (p + ((k * m + k + m : ℕ) : ℝ)) ^ (k * m + k + m) :=
        pow_le_pow_right₀ (one_le_base hp (by nlinarith)) (by omega)

theorem exp_le_exp_two_bd {q : ℝ} (hq : 0 ≤ q) {C : ℕ} (hC : 2 ≤ C) {X : ℝ}
    (hX : X ≤ 4 * Real.exp (2 * bd C q)) : X ≤ Real.exp (bd (C + 2) q) := by
  refine hX.trans ?_
  have h3 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  calc 4 * Real.exp (2 * bd C q) ≤ Real.exp 2 * Real.exp (2 * bd C q) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = Real.exp (2 * bd C q + 2) := by rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp (bd (C + 2) q) := Real.exp_le_exp.mpr (two_bd_add_two_le hq hC)


section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) {A : Var → ℝ}

theorem coefNorm_eq_vnorm (g : AMap F) (α : MultiIndex) :
    g.coefNorm b α = vnorm b (coefficients g.log α) := by
  rw [vnorm_eq]; rfl

theorem abs_coord_le_of_defect {E G : AMap F} {B₁ B₂ : ℝ}
    (hE : E.IsSlow b A B₁) (hG : G.IsSlow b A B₂) (β : MultiIndex)
    {w y : ℝ ⊗[ℚ] L} (hy : y = coefficients E.log β - coefficients G.log β)
    (hw : vnorm b w ≤ vnorm b y) (i : ι) :
    |(b.baseChange ℝ).repr w i| ≤ (Fintype.card ι : ℝ) * (B₁ + B₂) / monomialScale A β := by
  have h1 := abs_repr_le_vnorm b w i
  have h2 := vnorm_le_sum b y
  have h3 : ∀ k : ι, |(b.baseChange ℝ).repr y k| ≤ (B₁ + B₂) / monomialScale A β := by
    intro k
    rw [hy, map_sub, Finsupp.sub_apply]
    calc |(b.baseChange ℝ).repr (coefficients E.log β) k - (b.baseChange ℝ).repr (coefficients G.log β) k|
        ≤ |(b.baseChange ℝ).repr (coefficients E.log β) k| +
          |(b.baseChange ℝ).repr (coefficients G.log β) k| := abs_sub _ _
      _ ≤ B₁ / monomialScale A β + B₂ / monomialScale A β := add_le_add (hE β k) (hG β k)
      _ = (B₁ + B₂) / monomialScale A β := by rw [add_div]
  calc |(b.baseChange ℝ).repr w i| ≤ vnorm b w := h1
    _ ≤ vnorm b y := hw
    _ ≤ ∑ k, |(b.baseChange ℝ).repr y k| := h2
    _ ≤ ∑ _k : ι, (B₁ + B₂) / monomialScale A β := Finset.sum_le_sum fun k _ => h3 k
    _ = (Fintype.card ι : ℝ) * (B₁ + B₂) / monomialScale A β := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_assoc]

end


theorem exp_le_exp_bd {q : ℝ} (hq : 0 ≤ q) {C : ℕ} (hC : 1 ≤ C) :
    Real.exp q ≤ Real.exp (bd C q) := Real.exp_le_exp.mpr (le_bd' hq hC)

theorem exp_bd_mono {q : ℝ} (hq : 0 ≤ q) {C C' : ℕ} (hC : 1 ≤ C) (h : C ≤ C') :
    Real.exp (bd C q) ≤ Real.exp (bd C' q) := Real.exp_le_exp.mpr (bd_mono_C hq hC h)

theorem slow_step_bound {ι : Type*} [Fintype ι] {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hcard : (Fintype.card ι : ℝ) ≤ p) {C₁ : ℕ} (hC₁ : 2 ≤ C₁) :
    (Fintype.card ι : ℝ) * (Real.exp p + Real.exp (bd C₁ q)) ≤ Real.exp (bd (C₁ + 2) q) := by
  have hq : 0 ≤ q := hp.trans hpq
  have hm : q ≤ bd C₁ q := le_bd' hq (by omega)
  have hι : (Fintype.card ι : ℝ) ≤ Real.exp (bd C₁ q) :=
    (hcard.trans hpq).trans (hm.trans (by linarith [Real.add_one_le_exp (bd C₁ q)]))
  have hp' : Real.exp p ≤ Real.exp (bd C₁ q) := Real.exp_le_exp.mpr (hpq.trans hm)
  apply exp_le_exp_two_bd hq hC₁
  calc (Fintype.card ι : ℝ) * (Real.exp p + Real.exp (bd C₁ q))
      ≤ Real.exp (bd C₁ q) * (Real.exp (bd C₁ q) + Real.exp (bd C₁ q)) := by
        apply mul_le_mul hι (add_le_add hp' le_rfl) (by positivity) (by positivity)
    _ = 2 * Real.exp (2 * bd C₁ q) := by
        rw [two_mul (bd C₁ q), Real.exp_add]; ring
    _ ≤ 4 * Real.exp (2 * bd C₁ q) := by
        have := Real.exp_nonneg (2 * bd C₁ q)
        linarith

theorem vis_step_bound {q : ℝ} (hq : 0 ≤ q) {C₃ : ℕ} (hC₃ : 2 ≤ C₃) {V0 : ℝ} (hV0 : 0 ≤ V0) :
    V0 + Real.exp (bd C₃ q) * (2 * (Real.exp q * V0)) ≤ Real.exp (bd (C₃ + 2) q) * V0 := by
  have hm : q ≤ bd C₃ q := le_bd' hq (by omega)
  have h1 : (1 : ℝ) ≤ Real.exp (2 * bd C₃ q) := by
    apply Real.one_le_exp
    have := one_le_bd hq (show 1 ≤ C₃ by omega)
    linarith
  have h2 : Real.exp (bd C₃ q) ≤ Real.exp (2 * bd C₃ q) :=
    Real.exp_le_exp.mpr (by have := one_le_bd hq (show 1 ≤ C₃ by omega); linarith)
  have h3 : Real.exp q ≤ Real.exp (bd C₃ q) := Real.exp_le_exp.mpr hm
  have h4 : 1 + Real.exp (bd C₃ q) * (2 * Real.exp q) ≤ Real.exp (bd (C₃ + 2) q) := by
    apply exp_le_exp_two_bd hq hC₃
    have h5 : Real.exp (bd C₃ q) * Real.exp (bd C₃ q) = Real.exp (2 * bd C₃ q) := by
      rw [← Real.exp_add]; ring_nf
    have h6 : Real.exp (bd C₃ q) * (2 * Real.exp q) ≤ 2 * Real.exp (2 * bd C₃ q) := by
      calc Real.exp (bd C₃ q) * (2 * Real.exp q)
          ≤ Real.exp (bd C₃ q) * (2 * Real.exp (bd C₃ q)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        _ = 2 * (Real.exp (bd C₃ q) * Real.exp (bd C₃ q)) := by ring
        _ = 2 * Real.exp (2 * bd C₃ q) := by rw [h5]
    linarith
  calc V0 + Real.exp (bd C₃ q) * (2 * (Real.exp q * V0))
      = (1 + Real.exp (bd C₃ q) * (2 * Real.exp q)) * V0 := by ring
    _ ≤ Real.exp (bd (C₃ + 2) q) * V0 := mul_le_mul_of_nonneg_right h4 hV0


section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (U : MGSub F) {A : Var → ℝ}

theorem step_quant {j : ℕ} (hA : ∀ i, 0 < A i) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hcard : (Fintype.card ι : ℝ) ≤ p)
    {E e d : AMap F} (hEs : E.IsSlow b A (Real.exp p))
    (h : TauInv b U j E e d) (hes : e.IsSlow b A (Real.exp q)) (hds : d.IsSlow b A (Real.exp q))
    (hev : e.visible b A ≤ Real.exp q * E.visible b A)
    (hdv : d.visible b A ≤ Real.exp q * E.visible b A)
    {C₁ C₃ : ℕ} (hC₁ : 2 ≤ C₁) (hC₃ : 2 ≤ C₃)
    (hprod : (e * d).IsSlow b A (Real.exp (bd C₁ q)))
    (hvis : (e * d).visible b A ≤ Real.exp (bd C₃ q) * (e.visible b A + d.visible b A)) :
    ∃ e' d' : AMap F, TauInv b U (j + 1) E e' d' ∧
      e'.IsSlow b A (Real.exp (bd (C₁ + C₃ + 2) q)) ∧
      d'.IsSlow b A (Real.exp (bd (C₁ + C₃ + 2) q)) ∧
      e'.visible b A ≤ Real.exp (bd (C₁ + C₃ + 2) q) * E.visible b A ∧
      d'.visible b A ≤ Real.exp (bd (C₁ + C₃ + 2) q) * E.visible b A := by
  have hq : 0 ≤ q := hp.trans hpq
  obtain ⟨e', d', hinv, hne, heq⟩ := step_aux b U h
  have hV0 : 0 ≤ E.visible b A := ClosureAux.visible_nonneg b A E
  have hQ1 : Real.exp (bd (C₁ + 2) q) ≤ Real.exp (bd (C₁ + C₃ + 2) q) :=
    exp_bd_mono hq (by omega) (by omega)
  have hQ3 : Real.exp (bd (C₃ + 2) q) ≤ Real.exp (bd (C₁ + C₃ + 2) q) :=
    exp_bd_mono hq (by omega) (by omega)
  have hqQ : Real.exp q ≤ Real.exp (bd (C₁ + C₃ + 2) q) :=
    (exp_le_exp_bd hq (C := 2) (by omega)).trans (exp_bd_mono hq (C := 2) (by omega) (by omega))
  have hslow := slow_step_bound (ι := ι) hp hpq hcard hC₁
  -- slow bound for a vector `w` of norm at most the defect
  have hsl : ∀ β, ∀ w y : ℝ ⊗[ℚ] L, y = coefficients E.log β - coefficients (e * d).log β →
      vnorm b w ≤ vnorm b y → ∀ i, |(b.baseChange ℝ).repr w i| ≤
        Real.exp (bd (C₁ + C₃ + 2) q) / monomialScale A β := by
    intro β w y hy hw i
    refine (abs_coord_le_of_defect b hEs hprod β hy hw i).trans ?_
    apply div_le_div_of_nonneg_right _ (monomialScale_pos A hA β).le
    exact (hslow.trans hQ1)
  have hvn : ∀ β, ∀ y : ℝ ⊗[ℚ] L, y = coefficients E.log β - coefficients (e * d).log β →
      vnorm b y ≤ E.coefNorm b β + (e * d).coefNorm b β := by
    intro β y hy
    rw [hy, coefNorm_eq_vnorm, coefNorm_eq_vnorm]
    exact vnorm_sub_le b _ _
  refine ⟨e', d', hinv, ?_, ?_, ?_, ?_⟩
  · intro β i
    by_cases hβ : deg β = j + 1
    · obtain ⟨y, hy, he, -⟩ := heq β hβ
      have hw : vnorm b (coefficients e'.log β) ≤ vnorm b y := by
        rw [he]; exact vnorm_sub_proj_le b _ y
      exact hsl β _ y hy hw i
    · rw [AMap.coef, (hne β hβ).1]
      exact (hes β i).trans (div_le_div_of_nonneg_right hqQ (monomialScale_pos A hA β).le)
  · intro β i
    by_cases hβ : deg β = j + 1
    · obtain ⟨y, hy, -, hd⟩ := heq β hβ
      have hw : vnorm b (coefficients d'.log β) ≤ vnorm b y := by
        rw [hd]; exact vnorm_proj_le b _ y
      exact hsl β _ y hy hw i
    · rw [AMap.coef, (hne β hβ).2]
      exact (hds β i).trans (div_le_div_of_nonneg_right hqQ (monomialScale_pos A hA β).le)
  · apply ClosureAux.visible_le b e' (mul_nonneg (Real.exp_nonneg _) hV0)
    intro α hα hT
    by_cases hβ : deg α = j + 1
    · obtain ⟨y, hy, he, hd⟩ := heq α hβ
      have h1 : e'.coefNorm b α ≤ E.coefNorm b α + (e * d).coefNorm b α := by
        rw [coefNorm_eq_vnorm, he]
        exact (vnorm_sub_proj_le b _ y).trans (hvn α y hy)
      have h2 := ClosureAux.le_visible hA b E hα hT
      have h3 := ClosureAux.le_visible hA b (e * d) hα hT
      have h4 : (e * d).visible b A ≤ Real.exp (bd C₃ q) * (2 * (Real.exp q * E.visible b A)) :=
        hvis.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _))
      calc monomialScale A α * e'.coefNorm b α
          ≤ monomialScale A α * (E.coefNorm b α + (e * d).coefNorm b α) :=
            mul_le_mul_of_nonneg_left h1 (monomialScale_pos A hA α).le
        _ = monomialScale A α * E.coefNorm b α + monomialScale A α * (e * d).coefNorm b α := mul_add _ _ _
        _ ≤ E.visible b A + (e * d).visible b A := add_le_add h2 h3
        _ ≤ E.visible b A + Real.exp (bd C₃ q) * (2 * (Real.exp q * E.visible b A)) := by linarith
        _ ≤ Real.exp (bd (C₃ + 2) q) * E.visible b A := vis_step_bound hq hC₃ hV0
        _ ≤ Real.exp (bd (C₁ + C₃ + 2) q) * E.visible b A := mul_le_mul_of_nonneg_right hQ3 hV0
    · have h1 : e'.coefNorm b α = e.coefNorm b α := by
        rw [coefNorm_eq_vnorm, coefNorm_eq_vnorm, (hne α hβ).1]
      rw [h1]
      calc monomialScale A α * e.coefNorm b α ≤ e.visible b A :=
            ClosureAux.le_visible hA b e hα hT
        _ ≤ Real.exp q * E.visible b A := hev
        _ ≤ Real.exp (bd (C₁ + C₃ + 2) q) * E.visible b A := mul_le_mul_of_nonneg_right hqQ hV0
  · apply ClosureAux.visible_le b d' (mul_nonneg (Real.exp_nonneg _) hV0)
    intro α hα hT
    by_cases hβ : deg α = j + 1
    · obtain ⟨y, hy, he, hd⟩ := heq α hβ
      have h1 : d'.coefNorm b α ≤ E.coefNorm b α + (e * d).coefNorm b α := by
        rw [coefNorm_eq_vnorm, hd]
        exact (vnorm_proj_le b _ y).trans (hvn α y hy)
      have h2 := ClosureAux.le_visible hA b E hα hT
      have h3 := ClosureAux.le_visible hA b (e * d) hα hT
      have h4 : (e * d).visible b A ≤ Real.exp (bd C₃ q) * (2 * (Real.exp q * E.visible b A)) :=
        hvis.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _))
      calc monomialScale A α * d'.coefNorm b α
          ≤ monomialScale A α * (E.coefNorm b α + (e * d).coefNorm b α) :=
            mul_le_mul_of_nonneg_left h1 (monomialScale_pos A hA α).le
        _ = monomialScale A α * E.coefNorm b α + monomialScale A α * (e * d).coefNorm b α := mul_add _ _ _
        _ ≤ E.visible b A + (e * d).visible b A := add_le_add h2 h3
        _ ≤ E.visible b A + Real.exp (bd C₃ q) * (2 * (Real.exp q * E.visible b A)) := by linarith
        _ ≤ Real.exp (bd (C₃ + 2) q) * E.visible b A := vis_step_bound hq hC₃ hV0
        _ ≤ Real.exp (bd (C₁ + C₃ + 2) q) * E.visible b A := mul_le_mul_of_nonneg_right hQ3 hV0
    · have h1 : d'.coefNorm b α = d.coefNorm b α := by
        rw [coefNorm_eq_vnorm, coefNorm_eq_vnorm, (hne α hβ).2]
      rw [h1]
      calc monomialScale A α * d.coefNorm b α ≤ d.visible b A :=
            ClosureAux.le_visible hA b d hα hT
        _ ≤ Real.exp q * E.visible b A := hdv
        _ ≤ Real.exp (bd (C₁ + C₃ + 2) q) * E.visible b A := mul_le_mul_of_nonneg_right hqQ hV0

end


theorem isSlow_mono_bound {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {ι : Type*} [Fintype ι] {b : Module.Basis ι ℚ L}
    {A : Var → ℝ} (hA : ∀ i, 0 < A i) {g : AMap F} {B B' : ℝ} (h : g.IsSlow b A B) (hB : B ≤ B') :
    g.IsSlow b A B' := fun α i =>
  (h α i).trans (div_le_div_of_nonneg_right hB (monomialScale_pos A hA α).le)

/-- the sequence of constants of the recursion -/
def cseq (C₅ : ℕ) : ℕ → ℕ
  | 0 => 2
  | j + 1 => cseq C₅ j * C₅ + cseq C₅ j + C₅

theorem two_le_cseq {C₅ : ℕ} (hC₅ : 2 ≤ C₅) (j : ℕ) : 2 ≤ cseq C₅ j := by
  induction j with
  | zero => simp [cseq]
  | succ j ih => simp only [cseq]; nlinarith

theorem basisControlled_mono {L : Type*} [LieRing L] [LieAlgebra ℚ L] {ι : Type*} [Fintype ι]
    {b : Module.Basis ι ℚ L} {p q : ℝ} (h : BasisControlled b p) (hpq : p ≤ q) :
    BasisControlled b q :=
  ⟨h.1.trans hpq, fun i j k => (h.2 i j k).trans hpq⟩

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (U : MGSub F) {A : Var → ℝ}

theorem tau_construct_fixed {C₁ C₃ : ℕ} (hC₁ : 2 ≤ C₁) (hC₃ : 2 ≤ C₃) (hA : ∀ i, 0 < A i)
    {p : ℝ} (hp : 0 ≤ p) (hcard : (Fintype.card ι : ℝ) ≤ p) {E : AMap F} (hEn : E.Normalized)
    (hEs : E.IsSlow b A (Real.exp p))
    (hprod : ∀ q : ℝ, p ≤ q → ∀ x y : AMap F, x.IsSlow b A (Real.exp q) →
      y.IsSlow b A (Real.exp q) → (x * y).IsSlow b A (Real.exp (bd C₁ q)))
    (hvisP : ∀ q : ℝ, p ≤ q → ∀ x y : AMap F, x.Normalized → y.Normalized →
      x.IsSlow b A (Real.exp q) → y.IsSlow b A (Real.exp q) →
      (x * y).visible b A ≤ Real.exp (bd C₃ q) * (x.visible b A + y.visible b A)) (j : ℕ) :
    ∃ e d : AMap F, TauInv b U j E e d ∧
      e.IsSlow b A (Real.exp (bd (cseq (C₁ + C₃ + 2) j) p)) ∧
      d.IsSlow b A (Real.exp (bd (cseq (C₁ + C₃ + 2) j) p)) ∧
      e.visible b A ≤ Real.exp (bd (cseq (C₁ + C₃ + 2) j) p) * E.visible b A ∧
      d.visible b A ≤ Real.exp (bd (cseq (C₁ + C₃ + 2) j) p) * E.visible b A := by
  induction j with
  | zero =>
    refine ⟨1, 1, tauInv_zero b U hEn, ?_, ?_, ?_, ?_⟩
    · exact ClosureAux.isSlow_one b A hA (Real.exp_nonneg _)
    · exact ClosureAux.isSlow_one b A hA (Real.exp_nonneg _)
    · rw [ClosureAux.visible_one]
      exact mul_nonneg (Real.exp_nonneg _) (ClosureAux.visible_nonneg b A E)
    · rw [ClosureAux.visible_one]
      exact mul_nonneg (Real.exp_nonneg _) (ClosureAux.visible_nonneg b A E)
  | succ j ih =>
    obtain ⟨e, d, h, hes, hds, hev, hdv⟩ := ih
    set q := bd (cseq (C₁ + C₃ + 2) j) p with hq
    have hc : 2 ≤ cseq (C₁ + C₃ + 2) j := two_le_cseq (by omega) j
    have hpq : p ≤ q := le_bd' hp (by omega)
    obtain ⟨e', d', h', h1, h2, h3, h4⟩ := step_quant b U hA hp hpq hcard hEs h hes hds hev hdv hC₁ hC₃
      (hprod q hpq e d hes hds)
      (hvisP q hpq e d ((normalized_iff_vanish e).mpr h.e0) ((normalized_iff_vanish d).mpr h.d0)
        hes hds)
    have hle : Real.exp (bd (C₁ + C₃ + 2) q) ≤
        Real.exp (bd (cseq (C₁ + C₃ + 2) (j + 1)) p) := by
      apply Real.exp_le_exp.mpr
      exact bd_comp hp (by omega) (by omega)
    refine ⟨e', d', h', isSlow_mono_bound hA h1 hle, isSlow_mono_bound hA h2 hle, ?_, ?_⟩
    · exact h3.trans (mul_le_mul_of_nonneg_right hle (ClosureAux.visible_nonneg b A E))
    · exact h4.trans (mul_le_mul_of_nonneg_right hle (ClosureAux.visible_nonneg b A E))

end


theorem tau_eq_of_inv {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (U : MGSub F) {E E' e d : AMap F}
    (hEn : E.Normalized) (h : TauInv b U s E e d) (hτ : E.IsTau b U E') : E' = e := by
  obtain ⟨p1, D, hD, e1⟩ := hτ
  have e2 : E = e * d := (eq_of_agree h.agree).symm
  exact eq_of_agree (tau_unique_aux b U hEn p1 hD e1 h.perp h.mid e2 s).1

end TauAux

/-- `τ_U` preserves slowness.  `E.Normalized` is required (for `E` the constant `4x` in a
Heisenberg algebra with `U_{e₁} = ⟨y − z⟩`, `E · exp(d v₁(y−z))⁻¹` is a `τ` for every `d`). -/
theorem tau_slow (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ (U : MGSub F) (A : Var → ℝ), (∀ i, 0 < A i) →
      ∀ E E' : AMap F, E.Normalized → E.IsSlow b A (Real.exp p) → E.IsTau b U E' →
        E'.IsSlow b A (Real.exp ((p + C) ^ C)) := by
  obtain ⟨C₁, hC₁, hslow⟩ := slow_product_closure s 2
  obtain ⟨C₃, hC₃, hvis⟩ := visible_mul_le s
  refine ⟨TauAux.cseq (C₁ + C₃ + 2) s, TauAux.two_le_cseq (by omega) s, ?_⟩
  intro L ι _ _ _ F b p hp hb U A hA E E' hEn hEs hτ
  have hprod : ∀ q : ℝ, p ≤ q → ∀ x y : AMap F, x.IsSlow b A (Real.exp q) →
      y.IsSlow b A (Real.exp q) → (x * y).IsSlow b A (Real.exp (TauAux.bd C₁ q)) := by
    intro q hpq x y hx hy
    have := hslow F b q (hp.trans hpq) (TauAux.basisControlled_mono hb hpq) A hA [x, y] (by simp)
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> assumption)
    simpa [TauAux.bd] using this
  have hvisP : ∀ q : ℝ, p ≤ q → ∀ x y : AMap F, x.Normalized → y.Normalized →
      x.IsSlow b A (Real.exp q) → y.IsSlow b A (Real.exp q) →
      (x * y).visible b A ≤ Real.exp (TauAux.bd C₃ q) * (x.visible b A + y.visible b A) := by
    intro q hpq x y hxn hyn hx hy
    exact hvis F b q (hp.trans hpq) (TauAux.basisControlled_mono hb hpq) A hA x y hxn hyn hx hy
  obtain ⟨e, d, h, hes, -⟩ := TauAux.tau_construct_fixed b U hC₁ hC₃ hA hp hb.1 hEn hEs hprod hvisP s
  rw [TauAux.tau_eq_of_inv b U hEn h hτ]
  exact hes

/-- the quantitative comparison used in `cert:motion#induction-step` (mean value inequality). -/
theorem tau_visible_le (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ (U : MGSub F) (A : Var → ℝ), (∀ i, 0 < A i) →
      ∀ E E' : AMap F, E.Normalized → E.IsSlow b A (Real.exp p) → E.IsTau b U E' →
        E'.visible b A ≤ Real.exp ((p + C) ^ C) * E.visible b A := by
  obtain ⟨C₁, hC₁, hslow⟩ := slow_product_closure s 2
  obtain ⟨C₃, hC₃, hvis⟩ := visible_mul_le s
  refine ⟨TauAux.cseq (C₁ + C₃ + 2) s, TauAux.two_le_cseq (by omega) s, ?_⟩
  intro L ι _ _ _ F b p hp hb U A hA E E' hEn hEs hτ
  have hprod : ∀ q : ℝ, p ≤ q → ∀ x y : AMap F, x.IsSlow b A (Real.exp q) →
      y.IsSlow b A (Real.exp q) → (x * y).IsSlow b A (Real.exp (TauAux.bd C₁ q)) := by
    intro q hpq x y hx hy
    have := hslow F b q (hp.trans hpq) (TauAux.basisControlled_mono hb hpq) A hA [x, y] (by simp)
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> assumption)
    simpa [TauAux.bd] using this
  have hvisP : ∀ q : ℝ, p ≤ q → ∀ x y : AMap F, x.Normalized → y.Normalized →
      x.IsSlow b A (Real.exp q) → y.IsSlow b A (Real.exp q) →
      (x * y).visible b A ≤ Real.exp (TauAux.bd C₃ q) * (x.visible b A + y.visible b A) := by
    intro q hpq x y hxn hyn hx hy
    exact hvis F b q (hp.trans hpq) (TauAux.basisControlled_mono hb hpq) A hA x y hxn hyn hx hy
  obtain ⟨e, d, h, -, -, hev, -⟩ :=
    TauAux.tau_construct_fixed b U hC₁ hC₃ hA hp hb.1 hEn hEs hprod hvisP s
  rw [TauAux.tau_eq_of_inv b U hEn h hτ]
  exact hev

end MultilinearJumps.Nilseq

end
