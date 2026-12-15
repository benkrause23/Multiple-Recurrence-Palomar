module

public import MultipleRecurrence.Paper.AvoidTupleRep

/-! # Lemma `avoid`: the tuple bound `tuple_bound` (A7f)

Representative lengths (`scale_reps`), slot removal and the complementary deletion
(`AvoidTuple.rep_bound`), the embedding in a prime cycle (`cycle_embed`). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

theorem restrict_erase_eq {Ω : Fin m → Type} (V : Finset (Fin m)) (τ : LabelTuple Ω)
    (hτ : ∀ j, (τ j).isSome ↔ j ∈ V) (i : Fin m) :
    τ.restrict (V.erase i) = Function.update τ i none := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [LabelTuple.restrict]
  · rw [Function.update_of_ne hj]
    by_cases hjV : j ∈ V
    · simp [LabelTuple.restrict, hj, hjV]
    · have : τ j = none := by
        by_contra hne
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hne
        exact hjV ((hτ j).1 (by simp [hu]))
      simp [LabelTuple.restrict, this]

theorem sum_over_slot {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] (V : Finset (Fin m)) (i : Fin m)
    (hi : i ∈ V) (G : Ω i → ℝ) (f : LabelTuple Ω → ℝ) :
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple Ω => ∀ j, (τ j).isSome ↔ j ∈ V),
        (τ i).elim 1 G * f (Function.update τ i none) =
      (∑ u, G u) * ∑ τ ∈ Finset.univ.filter
        (fun τ : LabelTuple Ω => ∀ j, (τ j).isSome ↔ j ∈ V.erase i), f τ := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Function.update p.2 i (some p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · rw [Function.update_of_ne hj, hp j]
      simp [Finset.mem_erase, hj]
  · intro p hp p' hp' hpp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    have h1 := congrFun hpp i
    simp only [Function.update_self, Option.some.injEq] at h1
    have hn : ∀ r : LabelTuple Ω, (∀ j, (r j).isSome ↔ j ∈ V.erase i) → r i = none := by
      intro r hr
      have := hr i
      simpa using this
    refine Prod.ext h1 ?_
    have hup : ∀ r : LabelTuple Ω, (∀ j, (r j).isSome ↔ j ∈ V.erase i) →
        Function.update r i none = r := fun r hr => by
      rw [Function.update_eq_self_iff]; exact (hn r hr).symm
    have h2 := congrArg (fun τ => Function.update τ i none) hpp
    simp only [Function.update_idem] at h2
    rwa [hup _ hp, hup _ hp'] at h2
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have hsome : (τ i).isSome = true := (hτ i).2 hi
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
    refine ⟨(u, Function.update τ i none), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, hτ j]; simp [Finset.mem_erase, hj]
    · simp only [← hu]
      simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hn : p.2 i = none := by
      have := hp i
      simpa using this
    have hup : Function.update p.2 i none = p.2 := by
      rw [Function.update_eq_self_iff]; exact hn.symm
    simp [hup]

theorem cyc_reindex (n₀ : ℕ) [NeZero n₀] (β : ZMod n₀) (G : ZMod n₀ → ZMod n₀ → ℝ) :
    ∑ y : ZMod n₀, ∑ n : ZMod n₀, G y n = ∑ x : ZMod n₀, ∑ n : ZMod n₀, G (x + β * n) n := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x n => G (x + β * n) n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact (Fintype.sum_equiv (Equiv.addRight (β * n)) _ _ fun x => rfl).symm

theorem cyc_nonneg {Ω : Fin m → Type} (h : (i : Fin m) → Ω i → ℤ → ℝ)
    (hh : ∀ i u y, 0 ≤ h i u y) (B' : Finset ℤ) (n₀ : ℕ) [NeZero n₀] (c : Fin m → ℤ)
    (τ : LabelTuple Ω) :
    0 ≤ (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
      ∏ j, (τ j).elim 1 (fun u => cycleCopy B' n₀ (h j u) (x + (c j : ZMod n₀) * n)) := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun n _ => ?_)
  refine Finset.prod_nonneg fun j _ => ?_
  cases hj : τ j with
  | none => simp
  | some u =>
    simp only [Option.elim_some]
    unfold cycleCopy
    exact Finset.sum_nonneg fun z _ => by split_ifs <;> simp [hh j u z]

set_option linter.unusedFintypeInType false in
/-- the core of the pointwise tuple bound, for any set `E` of unmarked entries of the block. -/
theorem tuple_core (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (hi : i ∈ V) (M₀ : ℕ) (Lsel : Fin X.L.length → ℕ)
    (hLsel : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card)
    (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L) (n₀ : ℕ) [NeZero n₀]
    (hn₀1 : (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card < n₀)
    (hn₀2 : n₀ ≤ 2 * (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card)
    (Jstar : ℝ) (hJ0 : 0 ≤ Jstar)
    (hJ : ∀ τ : LabelTuple X.S.Ω, (∃ i, (τ i).isSome) → (X.J τ).card ≤ Jstar)
    (τ : LabelTuple X.S.Ω) (hτ : ∀ j, (τ j).isSome ↔ j ∈ V) (E : Finset (Fin X.L.length))
    (hE : ∀ a ∈ E, subdivisionHost X.A X.L M₀ X.L[a] = B ∧
      ¬ X.Marked M₀ a (τ.restrict (V.erase i))) :
    (B.card : ℝ)⁻¹ * ∑ a ∈ E, X.L[a].weight * labelProduct X.S.h b τ (Lsel a) X.L[a].center ≤
      16 * (9 + 8 * (Paper.bStar b : ℝ)) ^ 2 * (1 + Jstar) *
        ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
          ∏ j, (τ j).elim 1 (fun u =>
            cycleCopy (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) n₀ (X.S.h j u)
              (x + (b j : ZMod n₀) * n))) +
        4 * (1 + Jstar) * (B.card : ℝ)⁻¹ *
          (∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card),
              (τ i).elim 1 (fun u => X.S.h i u y) * X.errTuple (Function.update τ i none) y +
            ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.errTuple τ y) := by
  classical
  have hh : ∀ i u y, 0 ≤ X.S.h i u y := fun i u y => X.h_nonneg i u y
  have hSpos : 0 < B.card := X.card_host_pos B hB
  -- the geometry of the blocks
  obtain ⟨lo, hi', hlohi, hBeq⟩ := host_interval X B hB
  have hSint : ((B.card : ℕ) : ℤ) = hi' + 1 - lo := by
    rw [hBeq]; exact card_Icc_nat lo hi' hlohi
  have hBsIcc := enlarge_Icc lo hi' ((4 + 4 * Paper.bStar b) * B.card) hlohi
  rw [← hBeq] at hBsIcc
  have hBsCard : (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card =
      (9 + 8 * Paper.bStar b) * B.card := by
    have h1 := card_Icc_nat (lo - (((4 + 4 * Paper.bStar b) * B.card : ℕ) : ℤ))
      (hi' + (((4 + 4 * Paper.bStar b) * B.card : ℕ) : ℤ)) (by omega)
    rw [← hBsIcc] at h1
    have h2 : ((enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card : ℤ) =
        (((9 + 8 * Paper.bStar b) * B.card : ℕ) : ℤ) := by
      rw [h1]; push_cast; nlinarith
    exact_mod_cast h2
  have hinj : Set.InjOn (fun z : ℤ => (z : ZMod n₀))
      (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) := by
    rw [hBsIcc]
    exact injOn_zmod _ _ n₀ (by rw [← hBsIcc]; exact hn₀1.le)
  set S := B.card with hSdef
  set Bs := enlarge B ((4 + 4 * Paper.bStar b) * S) with hBs
  set B0 := enlarge B (Paper.bStar b * S) with hB0
  set cb : ℝ := 9 + 8 * (Paper.bStar b : ℝ) with hcb
  have hcb1 : 1 ≤ cb := by
    have : (0 : ℝ) ≤ Paper.bStar b := Nat.cast_nonneg _
    rw [hcb]; linarith
  have hSn : S ≤ n₀ := by
    have : S ≤ (9 + 8 * Paper.bStar b) * S := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hSR : (0 : ℝ) < S := by exact_mod_cast hSpos
  have hn₀R : (n₀ : ℝ) ≤ 2 * cb * S := by
    have : (n₀ : ℝ) ≤ 2 * (((9 + 8 * Paper.bStar b) * S : ℕ) : ℝ) := by
      have := hn₀2; rw [hBsCard] at this; exact_mod_cast this
    rw [hcb]; push_cast at this; linarith
  have hn₀sq : (n₀ : ℝ) ^ 2 ≤ 4 * cb ^ 2 * S ^ 2 := by
    have h0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    nlinarith
  -- the tuple with slot `i` removed
  have hτ' := restrict_erase_eq V τ hτ i
  have hτne : ∃ j, (τ j).isSome := ⟨i, (hτ i).2 hi⟩
  have hJτ : ((X.J τ).card : ℝ) ≤ Jstar := hJ τ hτne
  obtain ⟨reps, hcard, hwit, hsum⟩ := entries_to_points X M₀ B hB Lsel hLsel τ E
    (fun a ha => (hE a ha).1)
  set cyc : ℝ := (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
    ∏ j, (τ j).elim 1 (fun u => cycleCopy Bs n₀ (X.S.h j u) (x + (b j : ZMod n₀) * n)) with hcyc
  have hcyc0 : 0 ≤ cyc := cyc_nonneg X.S.h hh Bs n₀ b τ
  set Et' : ℝ := ∑ y ∈ Bs, (τ i).elim 1 (fun u => X.S.h i u y) *
    X.errTuple (Function.update τ i none) y with hEt'
  set Et : ℝ := ∑ y ∈ Bs, X.errTuple τ y with hEt
  have hnn1 : ∀ y, 0 ≤ (τ i).elim 1 (fun u => X.S.h i u y) := fun y => elim_nonneg X.S.h hh τ i y
  have herr : ∀ τ'' y, 0 ≤ X.errTuple τ'' y := fun τ'' y =>
    Finset.sum_nonneg fun k _ => AvoidLoss.scaleOsc_nonneg X.S.h _ _ τ'' k y
  have hEt'0 : 0 ≤ Et' := Finset.sum_nonneg fun y _ => mul_nonneg (hnn1 y) (herr _ y)
  have hEt0 : 0 ≤ Et := Finset.sum_nonneg fun y _ => herr _ y
  -- the bound for each representative length
  have hrep : ∀ U ∈ reps, ∑ y ∈ B, labelProduct X.S.h b τ U y ≤
      (n₀ : ℝ) ^ 2 / S * cyc + Et' := by
    intro U hU
    obtain ⟨hU1, hUS, a₀, ha₀, hLU⟩ := hwit U hU
    have hhost := (hE a₀ ha₀).1
    have hnm := (hE a₀ ha₀).2
    rw [hτ'] at hnm
    have hb1 := rep_bound X M₀ B hB τ i U hU1 hUS a₀ hhost
      ((hLsel a₀).2.1.trans hLU) hnm
    refine hb1.trans (add_le_add ?_ (Finset.sum_le_sum fun y _ => le_rfl))
    have hce := cycle_embed X.S.h hh (fun j => b j - b i) τ B0 Bs S n₀ hSpos hSn
      (fun y hy n hn j => window_mem b B i j y n hy (Finset.mem_Icc.1 hn).2)
      (enlarge_mono B (Nat.mul_le_mul (by omega) le_rfl)) hinj
    refine hce.trans (le_of_eq ?_)
    congr 1
    rw [hcyc]
    congr 1
    rw [cyc_reindex n₀ (b i : ZMod n₀) _]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 3
    push_cast
    ring_nf
  have hRJ : (reps.card : ℝ) ≤ 2 * Jstar + 1 := by
    have : (reps.card : ℝ) ≤ 2 * ((X.J τ).card : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  have hsumU : ∑ U ∈ reps, ∑ y ∈ B, labelProduct X.S.h b τ U y ≤
      reps.card * ((n₀ : ℝ) ^ 2 / S * cyc + Et') := by
    refine (Finset.sum_le_sum hrep).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hBsub : B ⊆ Bs := subset_enlarge B _
  have hEtB : ∑ y ∈ B, X.errTuple τ y ≤ Et :=
    Finset.sum_le_sum_of_subset_of_nonneg hBsub fun y _ _ => herr _ y
  have hMf : (n₀ : ℝ) ^ 2 / S * cyc ≤ 4 * cb ^ 2 * S * cyc := by
    refine mul_le_mul_of_nonneg_right ?_ hcyc0
    rw [div_le_iff₀ hSR]
    nlinarith
  have hP0 : 0 ≤ (n₀ : ℝ) ^ 2 / S * cyc + Et' := by positivity
  have htot : ∑ a ∈ E, X.L[a].weight * labelProduct X.S.h b τ (Lsel a) X.L[a].center ≤
      16 * cb ^ 2 * (1 + Jstar) * cyc * S + 4 * (1 + Jstar) * (Et' + Et) := by
    have h1 : ∑ a ∈ E, X.L[a].weight * labelProduct X.S.h b τ (Lsel a) X.L[a].center ≤
        2 * (reps.card * ((n₀ : ℝ) ^ 2 / S * cyc + Et')) + Et :=
      hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hsumU (by norm_num)) hEtB)
    have h2 : (reps.card : ℝ) * ((n₀ : ℝ) ^ 2 / S * cyc + Et') ≤
        (2 * Jstar + 1) * (4 * cb ^ 2 * S * cyc + Et') :=
      mul_le_mul hRJ (add_le_add hMf le_rfl) hP0 (by linarith)
    have h3 : 0 ≤ 4 * cb ^ 2 * S * cyc := by positivity
    have h4 : (2 * Jstar + 1) * (4 * cb ^ 2 * S * cyc + Et') ≤
        (2 * (1 + Jstar)) * (4 * cb ^ 2 * S * cyc + Et') :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h5 : Et ≤ 4 * (1 + Jstar) * Et := le_mul_of_one_le_left hEt0 (by linarith)
    have h6 : 2 * (reps.card * ((n₀ : ℝ) ^ 2 / S * cyc + Et')) ≤
        2 * ((2 * (1 + Jstar)) * (4 * cb ^ 2 * S * cyc + Et')) :=
      mul_le_mul_of_nonneg_left (h2.trans h4) (by norm_num)
    have h7 : 2 * ((2 * (1 + Jstar)) * (4 * cb ^ 2 * S * cyc + Et')) =
        16 * cb ^ 2 * (1 + Jstar) * cyc * S + 4 * (1 + Jstar) * Et' := by ring
    linarith
  calc (S : ℝ)⁻¹ * ∑ a ∈ E, X.L[a].weight * labelProduct X.S.h b τ (Lsel a) X.L[a].center
      ≤ (S : ℝ)⁻¹ * (16 * cb ^ 2 * (1 + Jstar) * cyc * S + 4 * (1 + Jstar) * (Et' + Et)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hSR.le)
    _ = _ := by
        field_simp

set_option linter.unusedFintypeInType false in
/-- the pointwise tuple bound for a tuple on `V`. -/
theorem tuple_pointwise (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (hi : i ∈ V) (M₀ : ℕ) (Lsel : Fin X.L.length → ℕ)
    (hLsel : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card)
    (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L) (n₀ : ℕ) [NeZero n₀]
    (hn₀1 : (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card < n₀)
    (hn₀2 : n₀ ≤ 2 * (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card)
    (Jstar : ℝ) (hJ0 : 0 ≤ Jstar)
    (hJ : ∀ τ : LabelTuple X.S.Ω, (∃ i, (τ i).isSome) → (X.J τ).card ≤ Jstar)
    (τ : LabelTuple X.S.Ω) (hτ : ∀ j, (τ j).isSome ↔ j ∈ V) :
    (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a _ τ' =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧ τ' = τ ∧
        ¬ X.Marked M₀ a (τ.restrict (V.erase i))) ≤
      16 * (9 + 8 * (Paper.bStar b : ℝ)) ^ 2 * (1 + Jstar) *
        ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
          ∏ j, (τ j).elim 1 (fun u =>
            cycleCopy (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) n₀ (X.S.h j u)
              (x + (b j : ZMod n₀) * n))) +
        4 * (1 + Jstar) * (B.card : ℝ)⁻¹ *
          (∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card),
              (τ i).elim 1 (fun u => X.S.h i u y) * X.errTuple (Function.update τ i none) y +
            ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.errTuple τ y) := by
  classical
  have hSpos : 0 < B.card := X.card_host_pos B hB
  rw [recMass_filter X V Lsel τ hτ (fun a => subdivisionHost X.A X.L M₀ X.L[a] = B)
    (fun a => ¬ X.Marked M₀ a (τ.restrict (V.erase i))) B hSpos]
  exact tuple_core X V i hi M₀ Lsel hLsel B hB n₀ hn₀1 hn₀2 Jstar hJ0 hJ τ hτ _
    (fun a ha => (Finset.mem_filter.1 ha).2)

end AvoidTuple

open AvoidTuple in
set_option linter.unusedFintypeInType false in
/-- (A7f) the tuple bound for a block, summed over scales, with an explicit error. -/
theorem tuple_bound (b : Fin m → ℤ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}
      (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (hV : 2 ≤ V.card)
      (i : Fin m) (hi : i ∈ V) (M₀ : ℕ) (Lsel : Fin X.L.length → ℕ)
      (hLsel : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
        Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card)
      (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L) (n₀ : ℕ) [NeZero n₀] (hn₀ : n₀.Prime)
      (hn₀1 : (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card < n₀)
      (hn₀2 : n₀ ≤ 2 * (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card)
      (Jstar : ℝ) (hJ0 : 0 ≤ Jstar)
      (hJ : ∀ τ : LabelTuple X.S.Ω, (∃ i, (τ i).isSome) → (X.J τ).card ≤ Jstar),
    ∃ err2 : LabelTuple X.S.Ω → ℝ, (∀ τ, 0 ≤ err2 τ) ∧
      ∑ τ, err2 τ ≤ c₁ * (1 + Jstar) * Real.exp q * (B.card : ℝ)⁻¹ *
        ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y ∧
      ∀ τ : LabelTuple X.S.Ω, (∀ j, (τ j).isSome ↔ j ∈ V) →
        (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a _ τ' =>
            subdivisionHost X.A X.L M₀ X.L[a] = B ∧ τ' = τ ∧
            ¬ X.Marked M₀ a (τ.restrict (V.erase i))) ≤
          c₁ * (1 + Jstar) * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
            ∏ j, (τ j).elim 1 (fun u =>
              cycleCopy (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) n₀ (X.S.h j u)
                (x + (b j : ZMod n₀) * n))) + err2 τ := by
  have _ := hC₀
  have hbs0 : (0 : ℝ) ≤ Paper.bStar b := Nat.cast_nonneg _
  have hc1 : (1 : ℝ) ≤ 16 * (9 + 8 * (Paper.bStar b : ℝ)) ^ 2 := by nlinarith
  refine ⟨16 * (9 + 8 * (Paper.bStar b : ℝ)) ^ 2, hc1, ?_⟩
  intro κ C C₁ Cstar q K ξ X V hV i hi M₀ Lsel hLsel B hB n₀ _ hn₀ hn₀1 hn₀2 Jstar hJ0 hJ
  have _ := hn₀
  have hJ1 : 0 ≤ 1 + Jstar := by linarith
  have hSpos : 0 < B.card := X.card_host_pos B hB
  have hSR : (0 : ℝ) < B.card := by exact_mod_cast hSpos
  have hEs0 : 0 ≤ ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y :=
    Finset.sum_nonneg fun y _ => X.Estar_nonneg y
  by_cases hex : ∃ τ : LabelTuple X.S.Ω, ∀ j, (τ j).isSome ↔ j ∈ V
  swap
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, fun τ hτ => absurd ⟨τ, hτ⟩ hex⟩
    simp only [Finset.sum_const_zero]
    have : 0 ≤ 16 * (9 + 8 * (Paper.bStar b : ℝ)) ^ 2 * (1 + Jstar) * Real.exp q *
        (B.card : ℝ)⁻¹ := by positivity
    exact mul_nonneg this hEs0
  obtain ⟨τ0, hτ0⟩ := hex
  have hexp : 1 ≤ Real.exp q := by
    have hsome : (τ0 i).isSome = true := (hτ0 i).2 hi
    obtain ⟨u, -⟩ := Option.isSome_iff_exists.1 hsome
    have hcard : 1 ≤ Fintype.card (X.S.Ω i) := Fintype.card_pos_iff.2 ⟨u⟩
    exact le_trans (by exact_mod_cast hcard) (X.S.card_le i)
  have hVe : (V.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  set Bs := enlarge B ((4 + 4 * Paper.bStar b) * B.card) with hBs
  have hnn1 : ∀ τ : LabelTuple X.S.Ω, ∀ y, 0 ≤ (τ i).elim 1 (fun u => X.S.h i u y) := fun τ y =>
    AvoidTuple.elim_nonneg X.S.h (fun i u y => X.h_nonneg i u y) τ i y
  have herr : ∀ τ'' y, 0 ≤ X.errTuple τ'' y := fun τ'' y =>
    Finset.sum_nonneg fun k _ => AvoidLoss.scaleOsc_nonneg X.S.h _ _ τ'' k y
  let Aτ : LabelTuple X.S.Ω → ℝ := fun τ => ∑ y ∈ Bs, (τ i).elim 1 (fun u => X.S.h i u y) *
    X.errTuple (Function.update τ i none) y
  let Bτ : LabelTuple X.S.Ω → ℝ := fun τ => ∑ y ∈ Bs, X.errTuple τ y
  have hA0 : ∀ τ, 0 ≤ Aτ τ := fun τ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hnn1 τ y) (herr _ y)
  have hB0 : ∀ τ, 0 ≤ Bτ τ := fun τ => Finset.sum_nonneg fun y _ => herr _ y
  refine ⟨fun τ => if (∀ j, (τ j).isSome ↔ j ∈ V) then
    4 * (1 + Jstar) * (B.card : ℝ)⁻¹ * (Aτ τ + Bτ τ) else 0, ?_, ?_, ?_⟩
  · intro τ
    dsimp only
    split_ifs
    · exact mul_nonneg (by positivity) (add_nonneg (hA0 τ) (hB0 τ))
    · exact le_rfl
  · -- the sum of the errors
    rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib]
    set TV := Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ j, (τ j).isSome ↔ j ∈ V) with hTV
    have hsA : ∑ τ ∈ TV, Aτ τ ≤ Real.exp q * ∑ y ∈ Bs, X.Estar y := by
      have e1 : ∑ τ ∈ TV, Aτ τ = ∑ y ∈ Bs, ∑ τ ∈ TV, (τ i).elim 1 (fun u => X.S.h i u y) *
          X.errTuple (Function.update τ i none) y := by
        simp only [Aτ]; rw [Finset.sum_comm]
      rw [e1, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [AvoidTuple.sum_over_slot V i hi (fun u => X.S.h i u y) (fun τ'' => X.errTuple τ'' y)]
      refine mul_le_mul (AvoidSlot.sum_h_le_exp X i y) ?_
        (Finset.sum_nonneg fun τ _ => herr _ y) (Real.exp_pos q).le
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun τ _ _ => herr _ y
      intro τ'' hτ''
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'' ⊢
      obtain ⟨j, hj⟩ := hVe
      exact ⟨j, (hτ'' j).2 hj⟩
    have hsB : ∑ τ ∈ TV, Bτ τ ≤ ∑ y ∈ Bs, X.Estar y := by
      have e1 : ∑ τ ∈ TV, Bτ τ = ∑ y ∈ Bs, ∑ τ ∈ TV, X.errTuple τ y := by
        simp only [Bτ]; rw [Finset.sum_comm]
      rw [e1]
      refine Finset.sum_le_sum fun y _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun τ _ _ => herr _ y
      intro τ hτ
      simp only [hTV, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact ⟨i, (hτ i).2 hi⟩
    have hfac : 0 ≤ 4 * (1 + Jstar) * (B.card : ℝ)⁻¹ := by positivity
    calc 4 * (1 + Jstar) * (B.card : ℝ)⁻¹ * (∑ τ ∈ TV, Aτ τ + ∑ τ ∈ TV, Bτ τ)
        ≤ 4 * (1 + Jstar) * (B.card : ℝ)⁻¹ *
            (Real.exp q * ∑ y ∈ Bs, X.Estar y + Real.exp q * ∑ y ∈ Bs, X.Estar y) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hsA ?_) hfac
          exact hsB.trans (le_mul_of_one_le_left hEs0 hexp)
      _ ≤ _ := by
          have h1 : 0 ≤ (1 + Jstar) * Real.exp q * (B.card : ℝ)⁻¹ *
              ∑ y ∈ Bs, X.Estar y := mul_nonneg (by positivity) hEs0
          have h2 : (8 : ℝ) ≤ 16 * (9 + 8 * (Paper.bStar b : ℝ)) ^ 2 := by nlinarith
          calc 4 * (1 + Jstar) * (B.card : ℝ)⁻¹ *
                (Real.exp q * ∑ y ∈ Bs, X.Estar y + Real.exp q * ∑ y ∈ Bs, X.Estar y)
              = 8 * ((1 + Jstar) * Real.exp q * (B.card : ℝ)⁻¹ * ∑ y ∈ Bs, X.Estar y) := by ring
            _ ≤ 16 * (9 + 8 * (Paper.bStar b : ℝ)) ^ 2 *
                ((1 + Jstar) * Real.exp q * (B.card : ℝ)⁻¹ * ∑ y ∈ Bs, X.Estar y) :=
                mul_le_mul_of_nonneg_right h2 h1
            _ = _ := by ring
  · intro τ hτ
    have := tuple_pointwise X V i hi M₀ Lsel hLsel B hB n₀ hn₀1 hn₀2 Jstar hJ0 hJ τ hτ
    simp only [hτ, implies_true, ite_true]
    exact this

end MultilinearJumps

end
