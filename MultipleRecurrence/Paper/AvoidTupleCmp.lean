module

public import MultipleRecurrence.Paper.AvoidTupleMain

/-! # Lemma `avoid`: the comparisons fed to `propagate_with_errors`

The label probabilities `μ_j`, the moment hypothesis of `label_truncation`, the total mass, the
tuple comparison and the one-label comparison of the masses `π`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

/-- the label probabilities `μ_j`, dominating `muB / (cb A₁)`. -/
theorem exists_mu (hm : 1 ≤ m) (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ)
    (V : Finset (Fin m)) (hne : ∀ j ∈ V, Nonempty (X.S.Ω j)) (A₁ : ℝ) (hA₁ : 1 ≤ A₁) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L)
    (hmom : ∀ j, A₁ ^ (4 * m) ≥ (B.card : ℝ)⁻¹ *
      ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), (∑ u, X.S.h j u y) ^ (4 * m)) :
    ∃ μ : (j : Fin m) → X.S.Ω j → ℝ, (∀ j u, 0 ≤ μ j u) ∧ (∀ j ∈ V, ∑ u, μ j u = 1) ∧
      ∀ j u, X.muB B j u / ((9 + 8 * (Paper.bStar b : ℝ)) * A₁) ≤ μ j u := by
  have hBpos : 0 < B.card := X.card_host_pos B hB
  have hbs0 : (0 : ℝ) ≤ Paper.bStar b := Nat.cast_nonneg _
  have hcb1 : (1 : ℝ) ≤ 9 + 8 * (Paper.bStar b : ℝ) := by linarith
  have hmuB0 : ∀ j u, 0 ≤ X.muB B j u := fun j u =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun y _ => X.h_nonneg j u y)
  have hmuB : ∀ j, ∑ u, X.muB B j u ≤ (9 + 8 * (Paper.bStar b : ℝ)) * A₁ := by
    intro j
    have h1 : ∑ u, X.muB B j u = (B.card : ℝ)⁻¹ *
        ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), ∑ u, X.S.h j u y := by
      unfold AvoidCtx.muB
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [h1]
    have hBsCard := (enlarge_geom X B hB).1
    exact mean_le_of_moment B.card _ hBpos (9 + 8 * (Paper.bStar b : ℝ)) (by
      rw [hBsCard]; push_cast; ring) hcb1 _ rfl (fun y => ∑ u, X.S.h j u y)
      (fun y => Finset.sum_nonneg fun u _ => X.h_nonneg j u y) (4 * m) (by omega) A₁
      (by linarith) (hmom j)
  have hcbA : 0 < (9 + 8 * (Paper.bStar b : ℝ)) * A₁ := by positivity
  have key : ∀ j, ∃ μ : X.S.Ω j → ℝ, (∀ u, 0 ≤ μ u) ∧ (j ∈ V → ∑ u, μ u = 1) ∧
      ∀ u, X.muB B j u / ((9 + 8 * (Paper.bStar b : ℝ)) * A₁) ≤ μ u := by
    intro j
    by_cases hj : j ∈ V
    · obtain ⟨μ, h0, h1, h2⟩ := (haveI := hne j hj; exists_prob (fun u => X.muB B j u)
        (hmuB0 j) ((9 + 8 * (Paper.bStar b : ℝ)) * A₁) hcbA (hmuB j))
      exact ⟨μ, h0, fun _ => h1, h2⟩
    · exact ⟨fun u => X.muB B j u / ((9 + 8 * (Paper.bStar b : ℝ)) * A₁),
        fun u => div_nonneg (hmuB0 j u) hcbA.le, fun h => absurd h hj, fun u => le_rfl⟩
  choose μ hμ0 hμ1 hμ2 using key
  exact ⟨μ, hμ0, hμ1, hμ2⟩

/-- the moment hypothesis of `label_truncation` for the cycle copies. -/
theorem cycle_moment (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L) (A₁ : ℝ) (m' : ℕ) (hm' : 1 ≤ m')
    (hmom : ∀ j : Fin m, A₁ ^ m' ≥ (B.card : ℝ)⁻¹ *
      ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), (∑ u, X.S.h j u y) ^ m')
    (n₀ : ℕ) [NeZero n₀] (hn₀1 : (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card < n₀)
    (j : Fin m) :
    (n₀ : ℝ)⁻¹ * ∑ y : ZMod n₀, (∑ u, cycleCopy (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) n₀
        (X.S.h j u) y) ^ m' ≤ A₁ ^ m' := by
  have hBpos : 0 < B.card := X.card_host_pos B hB
  have hinj := (enlarge_geom X B hB).2 n₀ hn₀1.le
  have hBsB : B.card ≤ (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card :=
    Finset.card_le_card (subset_enlarge B _)
  have hSnR : (B.card : ℝ) ≤ n₀ := by exact_mod_cast hBsB.trans hn₀1.le
  have h1 : ∀ y : ZMod n₀, ∑ u, cycleCopy (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) n₀
      (X.S.h j u) y = cycleCopy (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) n₀
        (fun z => ∑ u, X.S.h j u z) y := fun y =>
    cycleCopy_sum _ n₀ (fun u => X.S.h j u) y
  simp only [h1]
  rw [cycleCopy_pow_sum _ n₀ hinj _ m' hm']
  exact le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by exact_mod_cast hBpos) hSnR)
    (Finset.sum_nonneg fun z _ => pow_nonneg (Finset.sum_nonneg fun u _ => X.h_nonneg j u z) _))
    (hmom j)

theorem slot_ne_zero_mod (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) (n₀ : ℕ) (N : ℕ)
    (hN : Paper.bStar b ≤ N) (hn : N < n₀) (j : Fin m) : ((b j : ℤ) : ZMod n₀) ≠ 0 := by
  intro hj
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
  have h1 : n₀ ∣ (b j).natAbs := by
    have := Int.natAbs_dvd_natAbs.2 hj
    simpa using this
  have h2 : 0 < (b j).natAbs := Int.natAbs_pos.2 (hb0 j)
  have h3 := Nat.le_of_dvd h2 h1
  have h4 : (b j).natAbs ≤ Paper.bStar b :=
    Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ j)
  omega

/-- total mass of the masses `π`. -/
theorem pi_total_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (M₀ M₁ : ℕ) (Lsel : Fin X.L.length → ℕ) (hLs1 : ∀ a, 1 ≤ Lsel a) (A₀ : ℝ) (hA₀ : 1 ≤ A₀)
    (blk : ℕ → ℕ) (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L) (L0 : ℕ)
    (hlen : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B → X.L[a].len ≤ B.card)
    (hlog : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B →
      Nat.log 2 X.L[a].len ≤ L0) (hblkL : ∀ k ≤ L0, blk k ≤ k) :
    (A₀ ^ m)⁻¹ * ∑ τ, ∑ j ∈ Finset.range (L0 + 1), piRec X V i M₀ M₁ Lsel A₀ blk B τ j ≤ 1 := by
  have hVm : V.card ≤ m := by simpa using Finset.card_le_univ V
  have hf : ∀ a n τ, pSame X V i M₀ M₁ A₀ blk B a n τ → blk (Nat.log 2 X.L[a].len) < L0 + 1 :=
    fun a n τ hP => Nat.lt_succ_of_le ((hblkL _ (hlog a hP.1)).trans (hlog a hP.1))
  rw [sum_piRec X V i M₀ M₁ Lsel A₀ blk B L0 hf]
  have h1 := recMass_block_le X V Lsel hLs1 A₀ hA₀ M₀ B (fun _ _ _ => True)
  have h2 := block_weight_le X M₀ B hB hlen
  have hmono : (X.A.card / B.card : ℝ) * X.recMass V Lsel (pSame X V i M₀ M₁ A₀ blk B) ≤
      (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ k ∈ V, ∑ v, X.S.h k v (X.L[a].center + b k * n) ≤ A₀) ∧ True) := by
    refine mul_le_mul_of_nonneg_left (recMass_mono X V Lsel _ _ ?_) (by positivity)
    rintro a n τ ⟨hhost, hsurv, -⟩
    exact ⟨hhost, hsurv.1, trivial⟩
  have hApow : A₀ ^ V.card ≤ A₀ ^ m := pow_le_pow_right₀ hA₀ hVm
  have hpos : 0 < A₀ ^ m := by positivity
  rw [inv_mul_le_iff₀ hpos]
  calc (X.A.card / B.card : ℝ) * X.recMass V Lsel (pSame X V i M₀ M₁ A₀ blk B)
      ≤ A₀ ^ V.card * ((B.card : ℝ)⁻¹ * ∑ a : Fin X.L.length,
        if subdivisionHost X.A X.L M₀ X.L[a] = B then X.L[a].weight else 0) := hmono.trans h1
    _ ≤ A₀ ^ V.card * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ A₀ ^ m * 1 := by rw [mul_one, mul_one]; exact hApow

open Classical in
/-- the one-label comparison of the masses `π` (A6.2 for the block structure). -/
theorem single_cmp (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0) (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ)
    (V : Finset (Fin m)) (i : Fin m) (M₀ M₁ : ℕ) (Lsel : Fin X.L.length → ℕ)
    (hLsel0 : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card)
    (A₀ : ℝ) (hA₀ : 1 ≤ A₀) (blk : ℕ → ℕ) (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L)
    (L0 : ℕ)
    (hlog : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B →
      Nat.log 2 X.L[a].len ≤ L0)
    (ι : Fin m) (hι : ι ∈ V) (u : X.S.Ω ι) (j : ℕ) (μ cbA Bc ηb : ℝ) (hμ0 : 0 ≤ μ)
    (hmu : X.muB B ι u ≤ cbA * μ) (hBc : cbA ≤ Bc)
    (hηb : ηb = ∑ k ∈ (Finset.range (L0 + 1)).filter (fun k => blk k = j), X.etaB M₀ B k) :
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => τ ι = some u),
        (A₀ ^ m)⁻¹ * piRec X V i M₀ M₁ Lsel A₀ blk B τ j ≤
      Bc * ηb * μ + errLdef X V M₀ B A₀ blk L0 j ι u := by
  have hVm : V.card ≤ m := by simpa using Finset.card_le_univ V
  have hpos : 0 < A₀ ^ m := by positivity
  have hmu0 : 0 ≤ X.muB B ι u :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun y _ => X.h_nonneg ι u y)
  have hη0 : 0 ≤ ηb := hηb ▸ Finset.sum_nonneg fun k _ => etaB_nonneg X M₀ B k
  rw [← Finset.mul_sum]
  have h1 := piRec_single X V i M₀ M₁ Lsel A₀ blk B L0 hlog ι hι u j
  have h2 : ∀ k ∈ (Finset.range (L0 + 1)).filter (fun k => blk k = j),
      (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ' =>
          subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k ∧ τ' ι = some u ∧
          (∀ l ∈ V, ∑ v, X.S.h l v (X.L[a].center + b l * n) ≤ A₀) ∧
          ¬ X.Marked M₀ a (Function.update (fun _ => none) ι (some u))) ≤
        A₀ ^ (V.card - 1) * X.etaB M₀ B k * X.muB B ι u +
          (A₀ ^ (V.card - 1) / B.card) * ∑ a : Fin X.L.length,
            (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then
              X.L[a].weight else 0) *
              X.errTuple (Function.update (fun _ => none) ι (some u)) X.L[a].center :=
    fun k _ => one_label_bound X hm hb0 V ι hι M₀ Lsel hLsel0 A₀ hA₀ B hB k u
  have h3 := h1.trans (Finset.sum_le_sum h2)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hηb] at h3
  have h4 : (A₀ ^ m)⁻¹ * A₀ ^ (V.card - 1) ≤ 1 := by
    rw [inv_mul_le_iff₀ hpos]
    have : A₀ ^ (V.card - 1) ≤ A₀ ^ m := pow_le_pow_right₀ hA₀ (by omega)
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hpos.le)) ?_
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq (by unfold errLdef; rfl))
  calc (A₀ ^ m)⁻¹ * (A₀ ^ (V.card - 1) * ηb * X.muB B ι u)
      = ((A₀ ^ m)⁻¹ * A₀ ^ (V.card - 1)) * (ηb * X.muB B ι u) := by ring
    _ ≤ 1 * (ηb * X.muB B ι u) :=
        mul_le_mul_of_nonneg_right h4 (mul_nonneg hη0 hmu0)
    _ ≤ ηb * (Bc * μ) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (hmu.trans (mul_le_mul_of_nonneg_right hBc hμ0)) hη0
    _ = Bc * ηb * μ := by ring

theorem tuple_arith (a A₂ c₁ c₂ J1 P cycF cycHs err2 : ℝ) (r m : ℕ) (ha : 1 ≤ a) (hA₂ : 1 ≤ A₂)
    (hrm : r ≤ m) (hc₁ : 0 ≤ c₁) (hcc : c₁ ≤ c₂) (hJ1 : 0 ≤ J1) (hcyc : 0 ≤ cycHs)
    (hP : P ≤ c₁ * J1 * cycF + err2) :
    a⁻¹ * P ≤ c₂ * J1 * A₂ ^ m * cycHs +
      a⁻¹ * (c₁ * J1 * (cycF - A₂ ^ r * cycHs) + err2) := by
  have hapos : 0 < a := by linarith
  have hainv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hP' : P ≤ c₁ * J1 * (A₂ ^ r * cycHs) + (c₁ * J1 * (cycF - A₂ ^ r * cycHs) + err2) := by
    linarith
  have h1 : a⁻¹ * P ≤ a⁻¹ * (c₁ * J1 * (A₂ ^ r * cycHs)) +
      a⁻¹ * (c₁ * J1 * (cycF - A₂ ^ r * cycHs) + err2) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hP' (inv_nonneg.2 hapos.le)
  refine h1.trans (add_le_add ?_ le_rfl)
  have hAr : A₂ ^ r ≤ A₂ ^ m := pow_le_pow_right₀ hA₂ hrm
  have hAr0 : 0 ≤ A₂ ^ r := by positivity
  calc a⁻¹ * (c₁ * J1 * (A₂ ^ r * cycHs)) ≤ 1 * (c₁ * J1 * (A₂ ^ r * cycHs)) :=
        mul_le_mul_of_nonneg_right hainv (by positivity)
    _ = c₁ * J1 * (A₂ ^ r * cycHs) := one_mul _
    _ ≤ c₂ * J1 * (A₂ ^ m * cycHs) := by
        have : c₁ * J1 ≤ c₂ * J1 := mul_le_mul_of_nonneg_right hcc hJ1
        exact mul_le_mul this (mul_le_mul_of_nonneg_right hAr hcyc) (by positivity)
          (by nlinarith)
    _ = c₂ * J1 * A₂ ^ m * cycHs := by ring

/-- the blocks of `η_B` and their masses. -/
theorem block_data (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0) (hC₀ : 1 ≤ C₀)
    (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L) (L0 D₁ : ℕ) (hD₁2 : 2 ≤ D₁) (h : ℝ) (hh0 : 0 ≤ h)
    (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ h)
    (hD₁ : (2 + Real.logb 2 C₀) * h ≤ 1 / D₁) (Rs : ℝ) (hRspos : 0 < Rs)
    (h2Rs : 2 * Rs ≤ D₁) :
    ∃ blk : ℕ → ℕ, blk 0 = 0 ∧ (∀ k < L0, blk k ≤ blk (k + 1) ∧ blk (k + 1) ≤ blk k + 1) ∧
      blk L0 ≤ D₁ ∧ ∃ ηb : ℕ → ℝ, (∀ j, ηb j =
        ∑ k ∈ (Finset.range (L0 + 1)).filter (fun k => blk k = j), X.etaB M₀ B k) ∧
      (∀ j, 0 ≤ ηb j) ∧ (∀ t : Finset ℕ, ∑ j ∈ t, ηb j ≤ 1) ∧ (∀ j, ηb j ≤ 1 / Rs) := by
  have hBg := AvoidBlock.occ_mem_grid X hB
  have hηsum : ∀ t : Finset ℕ, ∑ k ∈ t, X.etaB M₀ B k ≤ 1 := fun t => etaB_sum_le X M₀ B hBg t
  have hatom : ∀ k, X.etaB M₀ B k ≤ 1 / (D₁ : ℝ) := fun k =>
    (etaB_atom_le X hm hb0 hC₀ M₀ h hh0 hh B k).trans hD₁
  obtain ⟨blk, hb0', hbstep, hbL, hbmass⟩ := exists_blocks L0 (fun k => X.etaB M₀ B k)
    (fun k => etaB_nonneg X M₀ B k) hηsum D₁ (by omega) hatom
  refine ⟨blk, hb0', hbstep, hbL, fun j => ∑ k ∈ (Finset.range (L0 + 1)).filter
    (fun k => blk k = j), X.etaB M₀ B k, fun j => rfl, fun j =>
    Finset.sum_nonneg fun k _ => etaB_nonneg X M₀ B k, ?_, ?_⟩
  · intro t
    have hdisj : (↑t : Set ℕ).PairwiseDisjoint
        (fun j => (Finset.range (L0 + 1)).filter (fun k => blk k = j)) := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.2 fun k hk1 hk2 => hne ?_
      rw [← (Finset.mem_filter.1 hk1).2, ← (Finset.mem_filter.1 hk2).2]
    rw [← Finset.sum_biUnion hdisj]
    exact hηsum _
  · intro j
    have hD₁R : (0 : ℝ) < D₁ := by exact_mod_cast (by omega : 0 < D₁)
    refine (hbmass j).trans ?_
    rw [div_le_div_iff₀ hD₁R hRspos]
    linarith

open Classical in
/-- the one-label comparisons of the masses `π`, with the normalisation `(A₀^m)⁻¹`. -/
theorem single_cmp' (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0) (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ)
    (V : Finset (Fin m)) (i : Fin m) (M₀ M₁ : ℕ) (Lsel : Fin X.L.length → ℕ)
    (hLsel0 : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card)
    (A₀ A₁ c₂ : ℝ) (hA₀ : 1 ≤ A₀) (hA₁ : 1 ≤ A₁) (hcbc₂ : 9 + 8 * (Paper.bStar b : ℝ) ≤ c₂)
    (blk : ℕ → ℕ) (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L) (L0 : ℕ)
    (hlog : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B →
      Nat.log 2 X.L[a].len ≤ L0)
    (μ : (j : Fin m) → X.S.Ω j → ℝ) (hμ0 : ∀ j u, 0 ≤ μ j u)
    (hμ2 : ∀ j u, X.muB B j u / ((9 + 8 * (Paper.bStar b : ℝ)) * A₁) ≤ μ j u)
    (ηb : ℕ → ℝ) (hηb : ∀ j, ηb j =
      ∑ k ∈ (Finset.range (L0 + 1)).filter (fun k => blk k = j), X.etaB M₀ B k)
    (j : ℕ) (ι : Fin m) (hι : ι ∈ V) (u : X.S.Ω ι) :
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => τ ι = some u),
        (A₀ ^ m)⁻¹ * piRec X V i M₀ M₁ Lsel A₀ blk B τ j ≤
      c₂ * A₁ * A₀ ^ m * ηb j * μ ι u + errLdef X V M₀ B A₀ blk L0 j ι u := by
  have hA0m : 1 ≤ A₀ ^ m := one_le_pow₀ hA₀
  have hcbA : 0 < (9 + 8 * (Paper.bStar b : ℝ)) * A₁ := by
    have : (0 : ℝ) ≤ Paper.bStar b := Nat.cast_nonneg _
    positivity
  have hmu : X.muB B ι u ≤ (9 + 8 * (Paper.bStar b : ℝ)) * A₁ * μ ι u := by
    have := hμ2 ι u
    rwa [div_le_iff₀ hcbA, mul_comm] at this
  have hBc' : (9 + 8 * (Paper.bStar b : ℝ)) * A₁ ≤ c₂ * A₁ * A₀ ^ m := by
    calc (9 + 8 * (Paper.bStar b : ℝ)) * A₁ ≤ c₂ * A₁ :=
          mul_le_mul_of_nonneg_right hcbc₂ (by linarith)
      _ ≤ c₂ * A₁ * A₀ ^ m := le_mul_of_one_le_right (by
          have : (0 : ℝ) ≤ Paper.bStar b := Nat.cast_nonneg _
          have : 0 ≤ c₂ := by linarith
          positivity) hA0m
  exact single_cmp hm hb0 X V i M₀ M₁ Lsel hLsel0 A₀ hA₀ blk B hB L0 hlog ι hι u j (μ ι u)
    ((9 + 8 * (Paper.bStar b : ℝ)) * A₁) (c₂ * A₁ * A₀ ^ m) (ηb j) (hμ0 ι u) hmu hBc' (hηb j)

theorem errT_sum_arith {τT : Type} (T : Finset τT) (a c J1 Tt E : ℝ) (ha : 1 ≤ a) (hc : 0 ≤ c)
    (hJ : 0 ≤ J1) (trunc err2 : τT → ℝ) (hT0 : ∀ τ ∈ T, 0 ≤ trunc τ) (hE0 : ∀ τ ∈ T, 0 ≤ err2 τ)
    (htr : ∑ τ ∈ T, trunc τ ≤ Tt) (her : ∑ τ ∈ T, err2 τ ≤ E) :
    ∑ τ ∈ T, a⁻¹ * (c * J1 * trunc τ + err2 τ) ≤ c * J1 * Tt + E := by
  have hinv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  calc ∑ τ ∈ T, a⁻¹ * (c * J1 * trunc τ + err2 τ)
      ≤ ∑ τ ∈ T, (c * J1 * trunc τ + err2 τ) :=
        Finset.sum_le_sum fun τ hτ => mul_le_of_le_one_left
          (add_nonneg (mul_nonneg (mul_nonneg hc hJ) (hT0 τ hτ)) (hE0 τ hτ)) hinv
    _ = c * J1 * ∑ τ ∈ T, trunc τ + ∑ τ ∈ T, err2 τ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ c * J1 * Tt + E := add_le_add (mul_le_mul_of_nonneg_left htr (mul_nonneg hc hJ)) her

theorem errT_total_le {τT : Type} [Fintype τT] (P : τT → Prop) [DecidablePred P]
    (a c₁ c₂ J1 A₂ W Ee : ℝ) (r : ℕ) (ha : 1 ≤ a) (hc₁ : 0 ≤ c₁) (hcr : c₁ * r ≤ c₂)
    (hcc : c₁ ≤ c₂) (hJ : 0 ≤ J1) (hA₂ : 0 < A₂) (hW : 0 ≤ W) (hEe : 0 ≤ Ee)
    (trunc err2 errT : τT → ℝ) (hE_pos : ∀ τ, P τ → errT τ = a⁻¹ * (c₁ * J1 * trunc τ + err2 τ))
    (hE_neg : ∀ τ, ¬ P τ → errT τ = 0) (hT0 : ∀ τ, P τ → 0 ≤ trunc τ)
    (herr0 : ∀ τ, 0 ≤ err2 τ)
    (htr : ∑ τ ∈ Finset.univ.filter P, trunc τ ≤ r * W / A₂)
    (her : ∑ τ, err2 τ ≤ c₁ * J1 * Ee) :
    ∑ τ, errT τ ≤ c₂ * J1 * A₂⁻¹ * W + c₂ * J1 * Ee := by
  have e1 : ∑ τ, errT τ = ∑ τ ∈ Finset.univ.filter P,
      a⁻¹ * (c₁ * J1 * trunc τ + err2 τ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : P τ
    · rw [hE_pos τ hτ]; exact (ite_eq_left_of_eq_true _ _ (eq_true hτ)).symm
    · rw [hE_neg τ hτ]; exact (ite_eq_right_of_eq_false _ _ (eq_false hτ)).symm
  rw [e1]
  refine (errT_sum_arith _ a c₁ J1 (r * W / A₂) (c₁ * J1 * Ee) ha hc₁ hJ trunc err2
    (fun τ hτ => hT0 τ (Finset.mem_filter.1 hτ).2) (fun τ _ => herr0 τ) htr
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun τ _ _ => herr0 τ)).trans her)).trans ?_
  have hpos : 0 ≤ W / A₂ := div_nonneg hW hA₂.le
  have h1 : c₁ * J1 * (r * W / A₂) ≤ c₂ * J1 * A₂⁻¹ * W := by
    calc c₁ * J1 * (r * W / A₂) = (c₁ * r) * (J1 * (W / A₂)) := by ring
      _ ≤ c₂ * (J1 * (W / A₂)) := mul_le_mul_of_nonneg_right hcr (mul_nonneg hJ hpos)
      _ = c₂ * J1 * A₂⁻¹ * W := by ring
  have h3 : c₁ * J1 * Ee ≤ c₂ * J1 * Ee :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hJ) hEe
  exact add_le_add h1 h3

end AvoidTuple

end MultilinearJumps

end
