module

public import MultipleRecurrence.Paper.AvoidLossSetup
public import MultipleRecurrence.Paper.AvoidTruncation

/-! # Lemma `avoid`: the three record-mass losses (A3, A4, A5)

`subtuple_loss` (deleting the records with a marked sub-tuple), `size_truncation_loss`
(large `t_{I_a}` or a large height) and `overlap_loss` (centers in a bad set `U`), each by
Cauchy-Schwarz / Hölder against the record measure `σ`, using the `reads` bound `hnorm`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidLoss

variable (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ)

open Classical in
theorem recMass_eq (V : Finset (Fin m)) (Lsel : Fin X.L.length → ℕ)
    (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop) :
    X.recMass V Lsel P = ∑ p ∈ Idx X Lsel, sg X Lsel p *
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
        if P p.1 p.2 τ then
          ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[p.1].center + b i * p.2)) else 0 := by
  unfold AvoidCtx.recMass
  rw [Finset.sum_sigma']
  rfl

theorem prod_elim_nonneg (p : Σ _ : Fin X.L.length, ℕ) (τ : LabelTuple X.S.Ω) :
    0 ≤ ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[p.1].center + b i * p.2)) :=
  AvoidGlue.prod_nonneg' X.S τ (fun i => X.L[p.1].center + b i * p.2)

end AvoidLoss

open Classical in
/-- Loss from deleting the records whose restriction to `V' ⊆ V` is marked at `M₀`. -/
theorem subtuple_loss (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V V' : Finset (Fin m))
    (hV' : V' ⊆ V) (hne : V'.Nonempty) (M₀ : ℕ) (Lsel : Fin X.L.length → ℕ)
    (hpos : ∀ a, 0 < Lsel a) (hLs : ∀ a, Lsel a ≤ X.A.card) (ε' : ℝ)
    (hε' : markedMass b X.S X.J V' X.A X.L M₀ Lsel ≤ ε') :
    X.recMass V Lsel (fun a _ τ => X.Marked M₀ a (τ.restrict V')) ≤
      Real.sqrt ε' * readsK b K ^ V.card := by
  have _ := hne
  open AvoidLoss in
  set r := readsK b K with hr
  have hr1 : 1 ≤ r := AvoidLoss.one_le_readsK
  set D1 : (Σ _ : Fin X.L.length, ℕ) → ℝ := fun p =>
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V'),
      if X.Marked M₀ p.1 τ then
        ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[p.1].center + b i * p.2)) else 0 with hD1
  set Gp : (Σ _ : Fin X.L.length, ℕ) → ℝ := fun p => ∏ i ∈ V \ V', AvoidLoss.Hh X i p with hGp
  have hrec : X.recMass V Lsel (fun a _ τ => X.Marked M₀ a (τ.restrict V')) =
      ∑ p ∈ AvoidLoss.Idx X Lsel, (AvoidLoss.sg X Lsel p * D1 p) * Gp p := by
    rw [AvoidLoss.recMass_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_assoc]
    congr 1
    have h1 : ∀ τ ∈ Finset.univ.filter
        (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
        (if X.Marked M₀ p.1 (τ.restrict V') then
          ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[p.1].center + b i * p.2)) else 0) =
        (if X.Marked M₀ p.1 (τ.restrict V') then
          ∏ i, ((τ.restrict V') i).elim 1
            (fun u => X.S.h i u (X.L[p.1].center + b i * p.2)) else 0) *
        ∏ i, ((τ.restrict (V \ V')) i).elim 1
          (fun u => X.S.h i u (X.L[p.1].center + b i * p.2)) := by
      intro τ hτ
      have hτ' := (Finset.mem_filter.1 hτ).2
      rw [AvoidLoss.prod_restrict_split (fun i u => X.S.h i u (X.L[p.1].center + b i * p.2))
        V V' hV' τ hτ']
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1]
    rw [AvoidLoss.sum_split V V' hV'
      (fun τ' => if X.Marked M₀ p.1 τ' then
        ∏ i, (τ' i).elim 1 (fun u => X.S.h i u (X.L[p.1].center + b i * p.2)) else 0)
      (fun τ' => ∏ i, (τ' i).elim 1 (fun u => X.S.h i u (X.L[p.1].center + b i * p.2)))]
    congr 1
    exact AvoidLoss.tuple_sum_prod (fun i u => X.S.h i u (X.L[p.1].center + b i * p.2)) (V \ V')
  have hD1nn : ∀ p, 0 ≤ D1 p := fun p => Finset.sum_nonneg fun τ _ => by
    split_ifs
    · exact AvoidLoss.prod_elim_nonneg X p τ
    · exact le_rfl
  have hD1le : ∀ p, D1 p ≤ ∏ i ∈ V', AvoidLoss.Hh X i p := fun p => by
    calc D1 p ≤ ∑ τ ∈ Finset.univ.filter
          (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V'),
          ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[p.1].center + b i * p.2)) := by
          refine Finset.sum_le_sum fun τ _ => ?_
          split_ifs
          · exact le_rfl
          · exact AvoidLoss.prod_elim_nonneg X p τ
      _ = _ := AvoidLoss.tuple_sum_prod (fun i u => X.S.h i u (X.L[p.1].center + b i * p.2)) V'
  have hσ' : ∀ p, 0 ≤ AvoidLoss.sg X Lsel p * D1 p := fun p =>
    mul_nonneg (AvoidLoss.sg_nonneg X Lsel p) (hD1nn p)
  have hcs := RecordMass.cs (AvoidLoss.Idx X Lsel) (fun p => AvoidLoss.sg X Lsel p * D1 p) hσ'
    (fun _ => 1) Gp
  have hfirst : ∑ p ∈ AvoidLoss.Idx X Lsel, AvoidLoss.sg X Lsel p * D1 p * (1 : ℝ) ^ 2 ≤ ε' := by
    have e := AvoidLoss.recMass_eq X V' Lsel (fun a _ τ => X.Marked M₀ a τ)
    simp only [one_pow, mul_one]
    have e2 := markedMass_eq_recMass X V' M₀ Lsel
    rw [e] at e2
    exact e2.symm.le.trans hε' |>.trans' (le_of_eq rfl)
  have hsecond : ∑ p ∈ AvoidLoss.Idx X Lsel, AvoidLoss.sg X Lsel p * D1 p * Gp p ^ 2 ≤
      r ^ (2 * V.card) := by
    refine le_trans ?_ (AvoidLoss.mixed_holder X Lsel hpos hLs V V' hV')
    refine Finset.sum_le_sum fun p _ => ?_
    have hGp2 : Gp p ^ 2 = ∏ i ∈ V \ V', AvoidLoss.Hh X i p ^ 2 := by
      simp only [hGp, Finset.prod_pow]
    rw [hGp2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (AvoidLoss.sg_nonneg X Lsel p)
    exact mul_le_mul_of_nonneg_right (hD1le p)
      (Finset.prod_nonneg fun i _ => sq_nonneg _)
  rw [hrec]
  have hlhs : ∑ p ∈ AvoidLoss.Idx X Lsel, AvoidLoss.sg X Lsel p * D1 p * Gp p =
      ∑ p ∈ AvoidLoss.Idx X Lsel, AvoidLoss.sg X Lsel p * D1 p * (1 * Gp p) := by
    simp
  rw [hlhs]
  refine hcs.trans ?_
  have hrk : Real.sqrt (r ^ (2 * V.card)) = r ^ V.card := by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg (by linarith) _)]
  rw [← hrk]
  exact mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

set_option linter.unusedVariables false in
open Classical in
theorem size_truncation_loss (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (hV : V.Nonempty) (Lsel : Fin X.L.length → ℕ) (hpos : ∀ a, 0 < Lsel a)
    (hLs : ∀ a, Lsel a ≤ X.A.card) (Rt : ℕ) (hRt : 0 < Rt) (A₀ : ℝ) (hA₀ : 0 < A₀) :
    X.recMass V Lsel (fun a n τ => (Rt : ℝ) ≤ pathSum X.A X.L X.L[a].host ∨
        ∃ j ∈ V, A₀ < ∑ u, X.S.h j u (X.L[a].center + b j * n)) ≤
      readsK b K ^ V.card / Real.sqrt Rt + V.card * readsK b K ^ (V.card + 1) / A₀ := by
  obtain ⟨i0, hi0⟩ := hV
  have hm : 0 < m := Fin.pos i0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hRtR : (0 : ℝ) < Rt := by exact_mod_cast hRt
  have hVm : (V.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ V).trans (by simp)
  set E : Finset (Fin X.L.length) :=
    Finset.univ.filter (fun a => (Rt : ℝ) ≤ pathSum X.A X.L X.L[a].host) with hE
  have hEw : ∑ a ∈ E, X.L[a].weight ≤ (X.A.card : ℝ) / Rt := by
    have h := weight_pathSum_ge_le b C₀ X.A X.isDyadicRoot X.L X.hL X.hsite (R := (Rt : ℝ)) hRtR
    rw [AvoidTrunc.list_sum_filter] at h
    calc ∑ a ∈ E, X.L[a].weight
        = ∑ a : Fin X.L.length, (fun e : Paper.Entry =>
            if decide ((Rt : ℝ) ≤ pathSum X.A X.L e.host) = true then e.weight else 0) X.L[a] := by
          rw [hE, Finset.sum_filter]; simp
      _ = _ := AvoidSlot.sum_fin_getElem X.L (fun e : Paper.Entry =>
            if decide ((Rt : ℝ) ≤ pathSum X.A X.L e.host) = true then e.weight else 0)
      _ ≤ _ := h
  have key := record_deletion_cost b V ⟨i0, hi0⟩ X.A X.isDyadicRoot (fun a => X.L[a].center)
    (fun a => AvoidLoss.center_mem_A X a) (fun a => X.L[a].weight)
    (fun a => AvoidLoss.weight_pos X a) (AvoidLoss.site_fin X) (fun _ => X.A)
    (fun a => ⟨AvoidLoss.isDyadicIn_self X, AvoidLoss.center_mem_A X a⟩)
    (fun i _ y => ∑ u, X.S.h i u y)
    (fun i _ y => Finset.sum_nonneg fun u _ => X.h_nonneg i u y) Lsel hpos
    (s := 100 * (m : ℝ)) (t := 2 * (m : ℝ)) (by linarith) (by linarith)
    (K := K) (fun i' _ => AvoidLoss.hK_form X i')
    (fun i a n => if X.L[a].center + b i * n ∈ X.A then
        ∑ u, X.S.h i u (X.L[a].center + b i * n) else 0) (fun _ _ _ => rfl)
    E hRtR hEw hA₀
  rw [Finset.sum_sigma'] at key
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  rotate_left
  · have hM0 : 0 ≤ readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ)) * K :=
      mul_nonneg (AvoidLoss.readsConst_nonneg _ _ (by linarith) (by linarith))
        (AvoidLoss.K_nonneg X i0)
    have hM1 : readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ)) * K ≤ readsK b K :=
      le_max_right _ _
    have hsq : 0 ≤ Real.sqrt (Rt : ℝ) := Real.sqrt_nonneg _
    gcongr
  rw [AvoidLoss.recMass_eq]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hG : ∀ i, (if X.L[p.1].center + b i * p.2 ∈ X.A then
      ∑ u, X.S.h i u (X.L[p.1].center + b i * p.2) else 0) = AvoidLoss.Hh X i p :=
    fun i => AvoidLoss.Hh_eq X Lsel hLs i p hp
  simp only [hG]
  have hE' : p.1 ∈ E ↔ (Rt : ℝ) ≤ pathSum X.A X.L X.L[p.1].host := by simp [hE]
  by_cases hc : (Rt : ℝ) ≤ pathSum X.A X.L X.L[p.1].host ∨
      ∃ j ∈ V, A₀ < ∑ u, X.S.h j u (X.L[p.1].center + b j * p.2)
  · have hc' : p.1 ∈ E ∨ ∃ j ∈ V, A₀ < AvoidLoss.Hh X j p := by
      rcases hc with hc | hc
      · exact Or.inl (hE'.2 hc)
      · exact Or.inr hc
    simp only [hc, hc', ↓reduceIte]
    rw [AvoidLoss.tuple_sum_prod (fun i u => X.S.h i u (X.L[p.1].center + b i * p.2)) V]
    rfl
  · have hc' : ¬ (p.1 ∈ E ∨ ∃ j ∈ V, A₀ < AvoidLoss.Hh X j p) := by
      rintro (h | h)
      · exact hc (Or.inl (hE'.1 h))
      · exact hc (Or.inr h)
    simp only [hc, hc', ↓reduceIte, Finset.sum_const_zero, mul_zero]

open Classical in
theorem overlap_loss (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (hV : V.Nonempty) (Lsel : Fin X.L.length → ℕ) (hpos : ∀ a, 0 < Lsel a)
    (hLs : ∀ a, Lsel a ≤ X.A.card) (U : Finset ℤ) :
    X.recMass V Lsel (fun a _ _ => X.L[a].center ∈ U) ≤
      readsK b K ^ V.card * Real.sqrt ((U.card : ℝ) / X.A.card) := by
  have _ := hV
  set r := readsK b K with hr
  have hr1 : 1 ≤ r := AvoidLoss.one_le_readsK
  set Pr : (Σ _ : Fin X.L.length, ℕ) → ℝ := fun p => ∏ i ∈ V, AvoidLoss.Hh X i p with hPr
  set ι : (Σ _ : Fin X.L.length, ℕ) → ℝ := fun p => if X.L[p.1].center ∈ U then 1 else 0
    with hι
  have hrec : X.recMass V Lsel (fun a _ _ => X.L[a].center ∈ U) =
      ∑ p ∈ AvoidLoss.Idx X Lsel, AvoidLoss.sg X Lsel p * (ι p * Pr p) := by
    rw [AvoidLoss.recMass_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    by_cases hc : X.L[p.1].center ∈ U
    · simp only [hc, ι, ↓reduceIte, one_mul]
      exact AvoidLoss.tuple_sum_prod (fun i u => X.S.h i u (X.L[p.1].center + b i * p.2)) V
    · simp only [hc, ι, ↓reduceIte, Finset.sum_const_zero, zero_mul]
  have hcs := RecordMass.cs (AvoidLoss.Idx X Lsel) (AvoidLoss.sg X Lsel)
    (AvoidLoss.sg_nonneg X Lsel) ι Pr
  have hι2 : ∀ p, ι p ^ 2 = ι p := fun p => by
    simp only [ι]; split_ifs <;> norm_num
  have hfirst : ∑ p ∈ AvoidLoss.Idx X Lsel, AvoidLoss.sg X Lsel p * ι p ^ 2 ≤
      (U.card : ℝ) / X.A.card := by
    simp only [hι2]
    have hH : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
    have e := RecordMass.sum_sigma_eq hH (fun a : Fin X.L.length => X.L[a].weight) Lsel hpos
      (fun a : Fin X.L.length => if X.L[a].center ∈ U then (1 : ℝ) else 0)
    have e' : ∑ p ∈ AvoidLoss.Idx X Lsel, AvoidLoss.sg X Lsel p * ι p =
        (∑ a : Fin X.L.length, X.L[a].weight * (if X.L[a].center ∈ U then 1 else 0)) /
          X.A.card := e
    rw [e']
    refine div_le_div_of_nonneg_right ?_ hH.le
    have hss := site_sum_le X.A (fun a : Fin X.L.length => X.L[a].center)
      (fun a : Fin X.L.length => X.L[a].weight)
      (fun a => (AvoidLoss.weight_pos X a).le) (fun a => AvoidLoss.center_mem_A X a)
      (AvoidLoss.site_fin X) (fun y => if y ∈ U then 1 else 0) (fun y => by split_ifs <;> norm_num)
    refine hss.trans ?_
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card (fun y hy => (Finset.mem_filter.1 hy).2)
  have hsecond : ∑ p ∈ AvoidLoss.Idx X Lsel, AvoidLoss.sg X Lsel p * Pr p ^ 2 ≤
      r ^ (2 * V.card) := by
    have h := AvoidLoss.mixed_holder X Lsel hpos hLs V ∅ (Finset.empty_subset V)
    simp only [Finset.prod_empty, Finset.sdiff_empty, one_mul] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hPr, Finset.prod_pow]
  rw [hrec]
  refine hcs.trans ?_
  have hrk : Real.sqrt (r ^ (2 * V.card)) = r ^ V.card := by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg (by linarith) _)]
  calc _ ≤ Real.sqrt ((U.card : ℝ) / X.A.card) * Real.sqrt (r ^ (2 * V.card)) :=
        mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := by rw [hrk, mul_comm]

end MultilinearJumps

end
