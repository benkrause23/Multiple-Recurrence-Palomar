module

public import MultipleRecurrence.Paper.AvoidTupleCmp

/-! # Lemma `avoid`: the tuple comparison with the truncated labels

From the tuple bound (`tuple_bound`) and the label truncation (`label_truncation`) we obtain the
truncated label densities `hs`, the errors `errT` and the tuple comparisons of the masses `π`,
in the form required by `propagate_with_errors`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

set_option linter.unusedFintypeInType false in
theorem tuple_part (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0)
    (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (M₀ M₁ : ℕ) (Lsel : Fin X.L.length → ℕ) (A₀ A₁ A₂ Jstar c₁ c₂ : ℝ) (hA₀ : 1 ≤ A₀)
    (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hJ0 : 0 ≤ Jstar) (hc₁ : 1 ≤ c₁) (hc₁c₂ : c₁ * m ≤ c₂)
    (hc₁c₂' : c₁ ≤ c₂) (blk : ℕ → ℕ) (L0 : ℕ) (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L)
    (hf : ∀ a n τ, pSame X V i M₀ M₁ A₀ blk B a n τ → blk (Nat.log 2 X.L[a].len) < L0 + 1)
    (hgood1 : ∀ j : Fin m, A₁ ^ (4 * m) ≥ (B.card : ℝ)⁻¹ *
      ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), (∑ u, X.S.h j u y) ^ (4 * m))
    (n₀ : ℕ) [NeZero n₀] (hn₀p : n₀.Prime)
    (hn₀1 : (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card < n₀)
    (err2 : LabelTuple X.S.Ω → ℝ) (herr2_0 : ∀ τ, 0 ≤ err2 τ)
    (herr2_sum : ∑ τ, err2 τ ≤ c₁ * (1 + Jstar) * Real.exp q * (B.card : ℝ)⁻¹ *
      ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y)
    (htbτ : ∀ τ : LabelTuple X.S.Ω, (∀ j, (τ j).isSome ↔ j ∈ V) →
        (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a _ τ' =>
            subdivisionHost X.A X.L M₀ X.L[a] = B ∧ τ' = τ ∧
            ¬ X.Marked M₀ a (τ.restrict (V.erase i))) ≤
          c₁ * (1 + Jstar) * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
            ∏ j, (τ j).elim 1 (fun u =>
              cycleCopy (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) n₀ (X.S.h j u)
                (x + (b j : ZMod n₀) * n))) + err2 τ) :
    ∃ hs : (j : Fin m) → X.S.Ω j → ZMod n₀ → ℝ, (∀ j u y, 0 ≤ hs j u y) ∧
      (∀ j y, ∑ u, hs j u y ≤ 1) ∧ ∃ errT : LabelTuple X.S.Ω → ℝ, (∀ τ, 0 ≤ errT τ) ∧
      (∀ τ, ∑ j ∈ Finset.range (L0 + 1), (A₀ ^ m)⁻¹ * piRec X V i M₀ M₁ Lsel A₀ blk B τ j ≤
        (c₂ * (1 + Jstar) * A₂ ^ m) * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
          ∏ j, (τ j).elim 1 (fun u => hs j u (x + (b j : ZMod n₀) * n))) + errT τ) ∧
      ∑ τ, errT τ ≤ c₂ * (1 + Jstar) * A₂⁻¹ * (1 + A₁) ^ (m + 1) +
        c₂ * (1 + Jstar) * (Real.exp q * (B.card : ℝ)⁻¹ *
          ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y) := by
  classical
  have hA0m : 1 ≤ A₀ ^ m := one_le_pow₀ hA₀
  have hJ1 : 0 ≤ 1 + Jstar := by linarith
  have hBpos : 0 < B.card := X.card_host_pos B hB
  obtain ⟨hBsCard, hBsInj⟩ := enlarge_geom X B hB
  have hVm : V.card ≤ m := by simpa using Finset.card_le_univ V
  have hc₁0 : 0 ≤ c₁ := by linarith
  have hc₂0 : 0 ≤ c₂ := by linarith
  have hA₂0 : 0 < A₂ := by linarith
  have hA₁0 : 0 < A₁ := by linarith
  obtain ⟨F, hFdef⟩ : ∃ F : (j : Fin m) → X.S.Ω j → ZMod n₀ → ℝ,
      ∀ j u, F j u = cycleCopy (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) n₀ (X.S.h j u) :=
    ⟨fun j u => cycleCopy _ n₀ (X.S.h j u), fun j u => rfl⟩
  have hF0 : ∀ j u y, 0 ≤ F j u y := fun j u y => by
    rw [hFdef]; exact cycleCopy_nonneg _ n₀ _ (fun z => X.h_nonneg j u z) y
  obtain ⟨hs, hsdef⟩ : ∃ hs : (j : Fin m) → X.S.Ω j → ZMod n₀ → ℝ, ∀ j u y,
      hs j u y = F j u y * (if ∑ v, F j v y ≤ A₂ then 1 else 0) / A₂ :=
    ⟨fun j u y => F j u y * (if ∑ v, F j v y ≤ A₂ then 1 else 0) / A₂, fun j u y => rfl⟩
  have hs0 : ∀ j u y, 0 ≤ hs j u y := fun j u y => by
    rw [hsdef]
    exact div_nonneg (mul_nonneg (hF0 j u y) (by split_ifs <;> norm_num)) hA₂0.le
  have hs1 : ∀ j y, ∑ u, hs j u y ≤ 1 := fun j y => by
    simp only [hsdef]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    by_cases hc : ∑ v, F j v y ≤ A₂
    · simp only [hc, ite_true, mul_one]
      rw [div_le_one hA₂0]; exact hc
    · simp only [hc, ite_false, mul_zero, zero_div]; exact zero_le_one
  have hbsle : Paper.bStar b ≤ (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card := by
    rw [hBsCard]
    exact le_trans (by omega) (Nat.mul_le_mul_left (9 + 8 * Paper.bStar b) hBpos)
  have hbn : ∀ j, ((b j : ℤ) : ZMod n₀) ≠ 0 :=
    slot_ne_zero_mod b hb0 n₀ (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card hbsle hn₀1
  have hmomF : ∀ j, (n₀ : ℝ)⁻¹ * ∑ y : ZMod n₀, (∑ u, F j u y) ^ (4 * m) ≤ A₁ ^ (4 * m) := by
    intro j
    simp only [hFdef]
    exact cycle_moment X B hB A₁ (4 * m) (by omega) hgood1 n₀ hn₀1 j
  have hltr := label_truncation n₀ hn₀p b hbn V F hF0 A₁ A₂ hA₁ hA₂0 hmomF
  obtain ⟨cycF, hcycF⟩ : ∃ cycF : LabelTuple X.S.Ω → ℝ, ∀ τ, cycF τ =
      (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
        ∏ j, (τ j).elim 1 (fun u => F j u (x + (b j : ZMod n₀) * n)) := ⟨_, fun _ => rfl⟩
  obtain ⟨cycHs, hcycHs⟩ : ∃ cycHs : LabelTuple X.S.Ω → ℝ, ∀ τ, cycHs τ =
      (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
        ∏ j, (τ j).elim 1 (fun u => hs j u (x + (b j : ZMod n₀) * n)) := ⟨_, fun _ => rfl⟩
  have hcycHs0 : ∀ τ, 0 ≤ cycHs τ := fun τ => by
    rw [hcycHs]; exact cycHs_nonneg n₀ b hs hs0 τ
  have htrunc : ∀ τ : LabelTuple X.S.Ω, (∀ j, (τ j).isSome ↔ j ∈ V) →
      A₂ ^ V.card * cycHs τ ≤ cycF τ := fun τ hτ => by
    rw [hcycF, hcycHs]
    simp only [hsdef]
    exact trunc_pointwise n₀ b V F hF0 A₂ hA₂0 τ hτ
  obtain ⟨errT, herrTdef⟩ : ∃ errT : LabelTuple X.S.Ω → ℝ, ∀ τ, errT τ =
      if (∀ j, (τ j).isSome ↔ j ∈ V) then
        (A₀ ^ m)⁻¹ * (c₁ * (1 + Jstar) * (cycF τ - A₂ ^ V.card * cycHs τ) + err2 τ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hE_pos : ∀ τ : LabelTuple X.S.Ω, (∀ j, (τ j).isSome ↔ j ∈ V) → errT τ =
      (A₀ ^ m)⁻¹ * (c₁ * (1 + Jstar) * (cycF τ - A₂ ^ V.card * cycHs τ) + err2 τ) :=
    fun τ hτ => by rw [herrTdef]; exact ite_eq_left_of_eq_true _ _ (eq_true hτ)
  have hE_neg : ∀ τ : LabelTuple X.S.Ω, ¬ (∀ j, (τ j).isSome ↔ j ∈ V) → errT τ = 0 :=
    fun τ hτ => by rw [herrTdef]; exact ite_eq_right_of_eq_false _ _ (eq_false hτ)
  have herrT : ∀ τ, 0 ≤ errT τ := fun τ => by
    by_cases hτ : ∀ j, (τ j).isSome ↔ j ∈ V
    · rw [hE_pos τ hτ]
      have h1 : 0 ≤ cycF τ - A₂ ^ V.card * cycHs τ := sub_nonneg.2 (htrunc τ hτ)
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (mul_nonneg hc₁0 hJ1) h1)
        (herr2_0 τ))
    · rw [hE_neg τ hτ]
  have htup : ∀ τ, ∑ j ∈ Finset.range (L0 + 1), (A₀ ^ m)⁻¹ * piRec X V i M₀ M₁ Lsel A₀ blk B τ j ≤
      (c₂ * (1 + Jstar) * A₂ ^ m) * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
        ∏ j, (τ j).elim 1 (fun u => hs j u (x + (b j : ZMod n₀) * n))) + errT τ := by
    intro τ
    rw [← Finset.mul_sum, ← hcycHs τ]
    by_cases hτ : ∀ j, (τ j).isSome ↔ j ∈ V
    · have hP := piRec_tuple_le X V i M₀ M₁ Lsel A₀ blk B L0 τ
        (c₁ * (1 + Jstar) * cycF τ + err2 τ) hf hτ (by
          have := htbτ τ hτ
          rw [hcycF]; simpa only [hFdef] using this)
      rw [hE_pos τ hτ]
      exact tuple_arith (A₀ ^ m) A₂ c₁ c₂ (1 + Jstar) _ (cycF τ) (cycHs τ) (err2 τ) V.card m
        hA0m hA₂ hVm hc₁0 hc₁c₂' hJ1 (hcycHs0 τ) hP
    · rw [piRec_tuple_zero X V i M₀ M₁ Lsel A₀ blk B L0 τ hf hτ, mul_zero, hE_neg τ hτ, add_zero]
      exact mul_nonneg (by positivity) (hcycHs0 τ)
  have hsumT : ∑ τ, errT τ ≤ c₂ * (1 + Jstar) * A₂⁻¹ * (1 + A₁) ^ (m + 1) +
      c₂ * (1 + Jstar) * (Real.exp q * (B.card : ℝ)⁻¹ *
        ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y) := by
    have hE0 : 0 ≤ ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y :=
      Finset.sum_nonneg fun y _ => X.Estar_nonneg y
    refine errT_total_le (fun τ : LabelTuple X.S.Ω => ∀ j, (τ j).isSome ↔ j ∈ V) (A₀ ^ m) c₁ c₂
      (1 + Jstar) A₂ ((1 + A₁) ^ (m + 1)) (Real.exp q * (B.card : ℝ)⁻¹ *
        ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y) V.card hA0m hc₁0
      (by
        have : (V.card : ℝ) ≤ m := by exact_mod_cast hVm
        nlinarith) hc₁c₂' hJ1 hA₂0 (by positivity) (mul_nonneg (by positivity) hE0)
      (fun τ => cycF τ - A₂ ^ V.card * cycHs τ) err2 errT hE_pos hE_neg
      (fun τ hτ => sub_nonneg.2 (htrunc τ hτ)) herr2_0 ?_ ?_
    · refine le_trans (le_of_eq ?_) hltr
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hcycF, hcycHs]; simp only [hsdef]
    · refine herr2_sum.trans (le_of_eq ?_)
      ring
  exact ⟨hs, hs0, hs1, errT, herrT, htup, hsumT⟩

end AvoidTuple

end MultilinearJumps

end
