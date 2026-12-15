module

public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidGlue
public import MultipleRecurrence.Paper.AvoidSlotLeaf

/-! # Lemma `avoid`, one slot: polynomial bound for the maximal-function sum

`∑_l |A|⁻¹ ∑_{y ∈ A} 𝓜U_l(y)` is at most `oneSlotPhi q K J̄` with `J̄ = (2 + C_* Q)^C`, from (A2b),
(A2c), the mark bound `|J_{(u)}| ≤ J_*`, `‖U_l‖_∞ ≤ e^q` and the hypothesis `hK`.

The hypothesis `0 < ξ` in `one_slot_sum_le_of_xi_pos` is essential.
For `ξ < 0` the bound `J̄` can be negative. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidSlot

theorem one_slot_arith (T : Finset ℕ) (a F : ℕ → ℝ) (q K Jb : ℝ) (hq : 2 ≤ q) (hK : 1 ≤ K)
    (hJ : 1 ≤ Jb) (ha : ∀ l ∈ T, 0 < a l)
    (hF : ∀ l ∈ T, F l ≤ a l * (13 + 6 * Real.logb 2 (Real.exp q / a l)))
    (hcard : (T.card : ℝ) ≤ Real.exp q * Jb) (hS : ∑ l ∈ T, a l ≤ Jb * K) :
    ∑ l ∈ T, F l ≤ oneSlotPhi q K Jb := by
  have hL2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL2pos : 0 < Real.log 2 := by linarith
  have hPhi : 0 ≤ oneSlotPhi q K Jb := by
    unfold oneSlotPhi; have : 0 ≤ 1 + q + Jb := by linarith
    positivity
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simpa using hPhi
  set S := ∑ l ∈ T, a l with hSdef
  have hSpos : 0 < S := Finset.sum_pos ha hT
  have hcpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  -- logb rewrite
  have hlogb : ∀ l ∈ T, Real.logb 2 (Real.exp q / a l) =
      (q + Real.log (1 / a l)) / Real.log 2 := by
    intro l hl
    rw [Real.logb, Real.log_div (Real.exp_pos q).ne' (ha l hl).ne', Real.log_exp, one_div,
      Real.log_inv]
    ring
  have h1 : ∑ l ∈ T, F l ≤ ∑ l ∈ T, (13 * a l + (6 / Real.log 2) * (a l * q +
      a l * Real.log (1 / a l))) := by
    refine Finset.sum_le_sum fun l hl => ?_
    refine (hF l hl).trans (le_of_eq ?_)
    rw [hlogb l hl]; field_simp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul] at h1
  rw [← hSdef] at h1
  have h2 := sum_mul_log_le T a ha hT
  rw [← hSdef] at h2
  -- bound S log(card/S)
  have h3 : S * Real.log (T.card / S) ≤ S * (q + Jb) + 1 := by
    have hlogc : Real.log T.card ≤ q + Jb := by
      calc Real.log T.card ≤ Real.log (Real.exp q * Jb) :=
            Real.log_le_log hcpos hcard
        _ = q + Real.log Jb := by
            rw [Real.log_mul (Real.exp_pos q).ne' (by linarith), Real.log_exp]
        _ ≤ q + Jb := by linarith [Real.log_le_sub_one_of_pos (show 0 < Jb by linarith)]
    have hlS : 1 - 1 / S ≤ Real.log S := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 / S by positivity)
      rw [one_div, Real.log_inv] at this
      rw [one_div]; linarith
    rw [Real.log_div hcpos.ne' hSpos.ne']
    have : S * (1 - 1 / S) = S - 1 := by field_simp
    nlinarith
  have hc : 6 / Real.log 2 ≤ 8.7 := by
    rw [div_le_iff₀ hL2pos]; nlinarith
  have hc0 : 0 ≤ 6 / Real.log 2 := by positivity
  have hq0 : 0 ≤ q := by linarith
  -- combine
  have h4 : ∑ l ∈ T, F l ≤ 13 * S + (6 / Real.log 2) * (S * q + (S * (q + Jb) + 1)) := by
    refine h1.trans ?_
    have : (6 / Real.log 2) * (S * q + ∑ x ∈ T, a x * Real.log (1 / a x)) ≤
        (6 / Real.log 2) * (S * q + (S * (q + Jb) + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hc0
      linarith [h2, h3]
    linarith
  have h5 : ∑ l ∈ T, F l ≤ 13 * S + 8.7 * (S * q + (S * (q + Jb) + 1)) := by
    refine h4.trans ?_
    have : 0 ≤ S * q + (S * (q + Jb) + 1) := by positivity
    nlinarith
  have hJK : 0 ≤ Jb * K := by positivity
  have h6 : ∑ l ∈ T, F l ≤ (Jb * K) * (13 + 17.4 * q + 8.7 * Jb) + 8.7 := by
    refine h5.trans ?_
    have e : 13 * S + 8.7 * (S * q + (S * (q + Jb) + 1)) =
        S * (13 + 17.4 * q + 8.7 * Jb) + 8.7 := by ring
    rw [e]
    have : 0 ≤ 13 + 17.4 * q + 8.7 * Jb := by positivity
    nlinarith
  refine h6.trans ?_
  unfold oneSlotPhi
  have hP : 1 ≤ 1 + q + Jb := by linarith
  have hKJ : Jb * K + 1 ≤ (Jb + 1) * (K + 1) := by nlinarith
  have e1 : (Jb * K) * (13 + 17.4 * q + 8.7 * Jb) ≤ 40 * (Jb * K) * (1 + q + Jb) := by
    have : 0 ≤ Jb * K := hJK
    nlinarith
  have e2 : 8.7 ≤ 40 * (1 + q + Jb) := by linarith
  calc (Jb * K) * (13 + 17.4 * q + 8.7 * Jb) + 8.7
      ≤ 40 * (Jb * K) * (1 + q + Jb) + 40 * (1 + q + Jb) := by linarith
    _ = 40 * (Jb * K + 1) * (1 + q + Jb) := by ring
    _ ≤ 40 * ((Jb + 1) * (K + 1)) * (1 + q + Jb) := by
        have : 0 ≤ 1 + q + Jb := by linarith
        gcongr
    _ = _ := by ring


theorem mean_le_avgNorm {α : Type} (E : Finset α) (hE : E.Nonempty) (s : ℝ) (hs : 1 ≤ s)
    (F : α → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (E.card : ℝ)⁻¹ * ∑ x ∈ E, F x ≤ avgNorm E s F := by
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have h1 := Real.rpow_arith_mean_le_arith_mean_rpow E (fun _ => (E.card : ℝ)⁻¹) F
    (fun _ _ => inv_nonneg.2 hc.le) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun x _ => hF x) hs
  simp only [← Finset.mul_sum] at h1
  unfold avgNorm
  have hs0 : 0 < s := by linarith
  have h2 : ((E.card : ℝ)⁻¹ * ∑ x ∈ E, F x) =
      (((E.card : ℝ)⁻¹ * ∑ x ∈ E, F x) ^ s) ^ (1 / s) := by
    rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.2 hc.le) (Finset.sum_nonneg fun x _ => hF x)),
      mul_one_div_cancel hs0.ne', Real.rpow_one]
  rw [h2]
  refine Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hc.le)
    (Finset.sum_nonneg fun x _ => hF x)) _) ?_ (by positivity)
  refine h1.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [abs_of_nonneg (hF x)]

variable (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (i : Fin m)

theorem h_le_coef (u : X.S.Ω i) (y : ℤ) : X.S.h i u y ≤ |X.S.coef i u| := by
  unfold Summands.h
  have h1 := Nils.mem_Icc (X.S.ψ_mem i u) y
  have h2 := Nils.mem_Icc X.S.cut_mem y
  have h0 := abs_nonneg (X.S.coef i u)
  calc |X.S.coef i u| * X.S.ψ i u y * X.S.cut y ≤ |X.S.coef i u| * 1 * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1.2 h0) h2.2 h2.1 (by positivity)
    _ = _ := by ring

theorem Ul_nonneg (l : ℕ) (y : ℤ) : 0 ≤ X.Ul i l y := by
  unfold AvoidCtx.Ul
  exact Finset.sum_nonneg fun u _ => by
    split_ifs
    · exact AvoidGlue.h_nonneg X.S i u y
    · exact le_rfl

theorem Ul_le_sum (l : ℕ) (y : ℤ) : X.Ul i l y ≤ ∑ u, X.S.h i u y := by
  unfold AvoidCtx.Ul
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs
  · exact le_rfl
  · exact AvoidGlue.h_nonneg X.S i u y

theorem sum_h_le_exp (y : ℤ) : ∑ u, X.S.h i u y ≤ Real.exp q :=
  (Finset.sum_le_sum fun u _ => h_le_coef X i u y).trans (X.S.coef_sum i)

theorem Ul_le_exp (l : ℕ) (y : ℤ) : X.Ul i l y ≤ Real.exp q :=
  (Ul_le_sum X i l y).trans (sum_h_le_exp X i y)

theorem sum_Ul_le (Jb : ℝ)
    (hJ : ∀ u : X.S.Ω i, ((X.J (Function.update (fun _ => none) i (some u))).card : ℝ) ≤ Jb)
    (y : ℤ) :
    ∑ l ∈ Finset.range (X.e + 1), X.Ul i l y ≤ Jb * ∑ u, X.S.h i u y := by
  classical
  unfold AvoidCtx.Ul
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hh := AvoidGlue.h_nonneg X.S i u y
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hh
  refine le_trans ?_ (hJ u)
  exact_mod_cast Finset.card_le_card (fun l hl => (Finset.mem_filter.1 hl).2)

theorem Ul_pos_mem (l : ℕ) (y : ℤ) (h : X.Ul i l y ≠ 0) :
    ∃ u : X.S.Ω i, l ∈ X.J (Function.update (fun _ => none) i (some u)) := by
  classical
  unfold AvoidCtx.Ul at h
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨u, ?_⟩
  by_contra hn
  simp [hn] at hu

theorem one_slot_sum_aux (hm : 1 ≤ m) (hq : 2 ≤ q) (hK : 1 ≤ K)
    (hJb : 1 ≤ (2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C) :
    ∑ l ∈ Finset.range (X.e + 1), (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A,
        (maximalFn (fun z => if z ∈ X.A then X.Ul i l z else 0) y).toReal ≤
      oneSlotPhi q K ((2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C) := by
  classical
  set Jb : ℝ := (2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C with hJbdef
  obtain ⟨⟨Jstar, hJs, hsmall⟩, -⟩ := X.marks
  have hJu : ∀ u : X.S.Ω i,
      ((X.J (Function.update (fun _ => none) i (some u))).card : ℝ) ≤ Jb := by
    intro u
    have hτ : ∃ j, ((Function.update (fun j => (none : Option (X.S.Ω j))) i (some u)) j).isSome =
        true := ⟨i, by rw [Function.update_self]; rfl⟩
    have := (hsmall _ hτ).1
    exact this.trans hJs
  have hApos : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hAne : X.A.Nonempty := Finset.card_pos.1 X.card_pos
  set G : ℕ → ℤ → ℝ := fun l z => if z ∈ X.A then X.Ul i l z else 0 with hG
  have hGnn : ∀ l y, 0 ≤ G l y := fun l y => by
    simp only [hG]; split_ifs
    · exact Ul_nonneg X i l y
    · exact le_rfl
  have hGsupp : ∀ l y, y ∉ X.A → G l y = 0 := fun l y hy => by simp only [hG]; split_ifs; rfl
  have hGfin : ∀ l, (Function.support (G l)).Finite := fun l =>
    X.A.finite_toSet.subset fun y hy => by
      by_contra hn
      exact hy (hGsupp l y hn)
  have hGB : ∀ l y, G l y ≤ Real.exp q := fun l y => by
    simp only [hG]; split_ifs
    · exact Ul_le_exp X i l y
    · exact (Real.exp_pos q).le
  set a : ℕ → ℝ := fun l => (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, X.Ul i l y with ha
  have hann : ∀ l, 0 ≤ a l := fun l =>
    mul_nonneg (inv_nonneg.2 hApos.le) (Finset.sum_nonneg fun y _ => Ul_nonneg X i l y)
  set T := (Finset.range (X.e + 1)).filter (fun l => 0 < a l) with hT
  have hsumG : ∀ l, ∑ y ∈ X.A, G l y = X.A.card * a l := fun l => by
    simp only [hG, ha]
    rw [← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul]
    exact Finset.sum_congr rfl fun y hy => by simp [hy]
  -- terms outside T vanish
  have hzero : ∀ l ∈ Finset.range (X.e + 1), l ∉ T →
      (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, (maximalFn (G l) y).toReal = 0 := by
    intro l hl hlT
    have hal : a l = 0 := by
      have : ¬ 0 < a l := fun h => hlT (Finset.mem_filter.2 ⟨hl, h⟩)
      exact le_antisymm (not_lt.1 this) (hann l)
    have hGz : ∀ y, G l y = 0 := by
      intro y
      by_cases hy : y ∈ X.A
      · have hs : ∑ y ∈ X.A, X.Ul i l y = 0 := by
          have := hal
          simp only [ha] at this
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h (inv_ne_zero hApos.ne')
          · exact h
        have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Ul_nonneg X i l y).1 hs y hy
        simp only [hG]; split_ifs; exact this
      · exact hGsupp l y hy
    have hGfun : G l = fun _ => 0 := funext hGz
    have : ∀ y, maximalFn (G l) y = 0 := by
      intro y
      rw [hGfun]
      unfold maximalFn
      simp
    simp [this]
  have hLHS : ∑ l ∈ Finset.range (X.e + 1), (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A,
        (maximalFn (fun z => if z ∈ X.A then X.Ul i l z else 0) y).toReal =
      ∑ l ∈ T, (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, (maximalFn (G l) y).toReal := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hlT => ?_
    exact hzero l hl hlT
  rw [hLHS]
  have hFl : ∀ l ∈ T, (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, (maximalFn (G l) y).toReal ≤
      a l * (13 + 6 * Real.logb 2 (Real.exp q / a l)) := by
    intro l hl
    have hlpos : 0 < a l := (Finset.mem_filter.1 hl).2
    have hpos : 0 < ∑ y ∈ X.A, G l y := by rw [hsumG]; positivity
    have h2b := sum_maximalFn_le (G l) X.A (hGfin l) (hGsupp l) (hGnn l) (Real.exp q) (hGB l) hpos
    rw [hsumG] at h2b
    have e : Real.exp q * X.A.card / (X.A.card * a l) = Real.exp q / a l := by
      field_simp
    rw [e] at h2b
    calc (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, (maximalFn (G l) y).toReal
        ≤ (X.A.card : ℝ)⁻¹ * ((X.A.card * a l) *
          (13 + 6 * Real.logb 2 (Real.exp q / a l))) :=
          mul_le_mul_of_nonneg_left h2b (inv_nonneg.2 hApos.le)
      _ = _ := by field_simp
  have hcardT : (T.card : ℝ) ≤ Real.exp q * Jb := by
    have hsub : T ⊆ (Finset.univ : Finset (X.S.Ω i)).biUnion
        (fun u => X.J (Function.update (fun _ => none) i (some u))) := by
      intro l hl
      have hlpos : 0 < a l := (Finset.mem_filter.1 hl).2
      have : ∃ y ∈ X.A, X.Ul i l y ≠ 0 := by
        by_contra hn
        push Not at hn
        have : a l = 0 := by
          simp only [ha]
          rw [Finset.sum_eq_zero hn, mul_zero]
        linarith
      obtain ⟨y, -, hy⟩ := this
      obtain ⟨u, hu⟩ := Ul_pos_mem X i l y hy
      exact Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _, hu⟩
    have h1 : T.card ≤ ∑ u : X.S.Ω i, (X.J (Function.update (fun _ => none) i (some u))).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : (T.card : ℝ) ≤ ∑ u : X.S.Ω i, Jb := by
      calc (T.card : ℝ) ≤ ∑ u : X.S.Ω i, ((X.J (Function.update (fun _ => none) i
            (some u))).card : ℝ) := by exact_mod_cast h1
        _ ≤ _ := Finset.sum_le_sum fun u _ => hJu u
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (X.S.card_le i) (by linarith))
  have hSle : ∑ l ∈ T, a l ≤ Jb * K := by
    have h1 : ∑ l ∈ T, a l ≤ ∑ l ∈ Finset.range (X.e + 1), a l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => hann l
    refine h1.trans ?_
    have h2 : ∑ l ∈ Finset.range (X.e + 1), a l ≤
        Jb * ((X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, ∑ u, X.S.h i u y) := by
      simp only [ha]
      rw [← Finset.mul_sum, Finset.sum_comm]
      calc (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, ∑ l ∈ Finset.range (X.e + 1), X.Ul i l y
          ≤ (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, Jb * ∑ u, X.S.h i u y :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => sum_Ul_le X i Jb hJu y)
              (inv_nonneg.2 hApos.le)
        _ = _ := by rw [← Finset.mul_sum]; ring
    have h3 := mean_le_avgNorm X.A hAne (100 * (m : ℝ)) (by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith) (fun y => ∑ u, X.S.h i u y)
      (fun y => Finset.sum_nonneg fun u _ => AvoidGlue.h_nonneg X.S i u y)
    have h4 := X.hK i
    refine h2.trans ?_
    exact mul_le_mul_of_nonneg_left (h3.trans h4) (by linarith)
  have := AvoidSlot.one_slot_arith T a (fun l => (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A,
    (maximalFn (G l) y).toReal) q K Jb hq hK hJb
    (fun l hl => (Finset.mem_filter.1 hl).2) hFl hcardT hSle
  exact this

end AvoidSlot

/-- (D8-one a) the maximal-function sum of the one-slot case is polynomial. Variant with the
hypothesis `0 < ξ` (needed: see the report). -/
theorem one_slot_sum_le_of_xi_pos (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hm : 1 ≤ m)
    (hCs : 0 ≤ Cstar) (hq : 2 ≤ q) (hK : 1 ≤ K) (hξ : 0 < ξ) (i : Fin m) :
    ∑ l ∈ Finset.range (X.e + 1), (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A,
        (maximalFn (fun z => if z ∈ X.A then X.Ul i l z else 0) y).toReal ≤
      oneSlotPhi q K ((2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C) := by
  refine AvoidSlot.one_slot_sum_aux X i hm hq hK ?_
  have hQ : 0 ≤ 2 + q + K + ξ⁻¹ := by
    have : 0 ≤ ξ⁻¹ := inv_nonneg.2 hξ.le
    linarith
  exact one_le_pow₀ (by nlinarith [mul_nonneg hCs hQ])

end MultilinearJumps

end
