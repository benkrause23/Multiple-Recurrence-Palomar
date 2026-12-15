module

public import MultipleRecurrence.Paper.AvoidTuplePart

/-! # Lemma `avoid`: the same-block mass (D8-A9a')

`same_block_mass'`, the same-block mass with the exact reviewed statement. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

open MultilinearJumps.AvoidTuple

set_option linter.unusedVariables false in
theorem same_block_mass' (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) (C₀ : ℝ)
    (hC₀ : 1 ≤ C₀) :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧ ∀ {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}
      (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (hV : 2 ≤ V.card)
      (i : Fin m) (hi : i ∈ V) (M₀ M₁ : ℕ) (hdvd : M₀ ∣ M₁) (hM₁ : 0 < M₁)
      (Lsel : Fin X.L.length → ℕ)
      (hLsel : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
        Lsel a ≤ (subdivisionHost X.A X.L M₁ X.L[a]).card)
      (A₀ A₁ A₂ γ Jstar : ℝ) (hA₀ : 1 ≤ A₀) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hγ0 : 0 < γ)
      (hγ1 : γ < 1) (hJ0 : 0 ≤ Jstar)
      (hJ : ∀ τ : LabelTuple X.S.Ω, (∃ i, (τ i).isSome) → (X.J τ).card ≤ Jstar)
      (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L)
      (hgood : ¬ X.BadBlock A₁ (Cstar * (2 + q + K + ξ⁻¹) ^ 2) B)
      (D₁ : ℕ) (h : ℝ) (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ h)
      (hD₁ : (2 + Real.logb 2 C₀) * h ≤ 1 / D₁),
    ∃ Rs : ℝ, 1 ≤ Rs ∧ Rs ≤ (2 + (Cstar * (2 + q + K + ξ⁻¹)) + c₂ * A₁ * A₀ ^ m +
        c₂ * (1 + Jstar) * A₂ ^ m + γ⁻¹) ^ C ∧
      ((Rs ≤ B.card) → (2 * Rs ≤ D₁) →
      ∃ blk : ℕ → ℕ, ∃ L0 : ℕ, L0 = Nat.log 2 B.card ∧
      blk 0 = 0 ∧ (∀ k < L0, blk k ≤ blk (k + 1) ∧ blk (k + 1) ≤ blk k + 1) ∧ blk L0 ≤ D₁ ∧
      (A₀ ^ m)⁻¹ * ((X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧ X.Surv V i M₀ A₀ a n τ ∧
        ∃ l ∈ X.J τ, Nat.log 2 X.L[a].len ≤ l ∧
          l ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card ∧
          blk l = blk (Nat.log 2 X.L[a].len))) <
        γ + c₂ * (1 + Jstar) * Real.exp q * (B.card : ℝ)⁻¹ *
              ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y +
          (B.card : ℝ)⁻¹ * ∑ y ∈ B, X.Estar y +
          c₂ * (1 + Jstar) * A₂⁻¹ * (1 + A₁) ^ (m + 1)) := by
  classical
  obtain ⟨c₁, hc₁, htb⟩ := tuple_bound b C₀ hC₀
  have hbs0 : (0 : ℝ) ≤ Paper.bStar b := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = c₁ * ((m : ℝ) + 1) * (9 + 8 * (Paper.bStar b : ℝ)) :=
    ⟨_, rfl⟩
  have hcb1 : (1 : ℝ) ≤ 9 + 8 * (Paper.bStar b : ℝ) := by linarith
  have hP : 1 ≤ c₁ * ((m : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hc₁ (by linarith)
  have hPc : c₁ * ((m : ℝ) + 1) ≤ c₂ := by
    rw [hc₂]; exact le_mul_of_one_le_right (by linarith) hcb1
  have hc₂1 : 1 ≤ c₂ := hP.trans hPc
  have hc₁c₂ : c₁ * m ≤ c₂ := by nlinarith
  have hc₁c₂' : c₁ ≤ c₂ := by nlinarith
  have hcbc₂ : 9 + 8 * (Paper.bStar b : ℝ) ≤ c₂ := by
    rw [hc₂]; exact le_mul_of_one_le_left (by linarith) hP
  refine ⟨c₂, hc₂1, ?_⟩
  intro κ C C₁ Cstar q K ξ X V hV i hi M₀ M₁ hdvd hM₁ Lsel hLsel A₀ A₁ A₂ γ Jstar hA₀ hA₁ hA₂ hγ0
    hγ1 hJ0 hJ B hB hgood D₁ h hh hD₁
  have hA0m : 1 ≤ A₀ ^ m := one_le_pow₀ hA₀
  have hA0pos : 0 < A₀ := by linarith
  have hA0mpos : 0 < A₀ ^ m := by positivity
  have hJ1 : 0 ≤ 1 + Jstar := by linarith
  have hBc : 1 ≤ c₂ * A₁ * A₀ ^ m :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc₂1 hA₁) hA0m
  have hDge : 1 ≤ c₂ * (1 + Jstar) * A₂ ^ m :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc₂1 (by linarith))
      (one_le_pow₀ hA₂)
  obtain ⟨Rs, hRs1, hRs2, hmain⟩ := propagate_with_errors b X.J C (Cstar * (2 + q + K + ξ⁻¹))
    X.marks.2 V hV (c₂ * A₁ * A₀ ^ m) (c₂ * (1 + Jstar) * A₂ ^ m) γ hBc hDge hγ0 hγ1
  refine ⟨Rs, hRs1, hRs2, fun hRsB h2Rs => ?_⟩
  have hBpos : 0 < B.card := X.card_host_pos B hB
  have hSR : (0 : ℝ) < B.card := by exact_mod_cast hBpos
  have hBg := AvoidBlock.occ_mem_grid X hB
  have hE0 : ∀ T : Finset ℤ, 0 ≤ ∑ y ∈ T, X.Estar y :=
    fun T => Finset.sum_nonneg fun y _ => X.Estar_nonneg y
  have hc₂0 : 0 ≤ c₂ := by linarith
  have hRHS0 : 0 ≤ c₂ * (1 + Jstar) * Real.exp q * (B.card : ℝ)⁻¹ *
        ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y +
      (B.card : ℝ)⁻¹ * ∑ y ∈ B, X.Estar y + c₂ * (1 + Jstar) * A₂⁻¹ * (1 + A₁) ^ (m + 1) := by
    have hA₂0 : 0 < A₂ := by linarith
    have hA₁0 : 0 < A₁ := by linarith
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity) (hE0 _))
      (mul_nonneg (by positivity) (hE0 _))) (by positivity)
  by_cases hemp : ∃ j ∈ V, IsEmpty (X.S.Ω j)
  · obtain ⟨j, hj, hE⟩ := hemp
    refine ⟨fun _ => 0, Nat.log 2 B.card, rfl, rfl, fun k _ => ⟨le_rfl, Nat.zero_le _⟩,
      Nat.zero_le _, ?_⟩
    have hz : ∀ P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop, X.recMass V Lsel P = 0 :=
      fun P => recMass_eq_zero X V Lsel (fun a n τ hτ _ => by
        have := (hτ j).2 hj
        cases hτj : τ j with
        | none => simp [hτj] at this
        | some u => exact hE.false u)
    rw [hz, mul_zero, mul_zero]
    linarith
  push Not at hemp
  have hne : ∀ j ∈ V, Nonempty (X.S.Ω j) := fun j hj => hemp j hj
  have hh0 : 0 ≤ h :=
    le_trans (Subdivision.density_nonneg X.L (fun a ha => (X.hL a ha).2.2.2)) (hh B hB)
  have hD₁2 : 2 ≤ D₁ := by
    have : (2 : ℝ) ≤ (D₁ : ℝ) := by linarith
    exact_mod_cast this
  have hLsel0 : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card := fun a =>
    ⟨(hLsel a).1, (hLsel a).2.1, (hLsel a).2.2.trans (host_card_mono X M₀ M₁ hM₁ hdvd a)⟩
  have hLs1 : ∀ a, 1 ≤ Lsel a := fun a => (hLsel a).1.trans (hLsel a).2.1
  have hlen : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B →
      X.L[a].len ≤ B.card := fun a ha =>
    (hLsel0 a).2.1.trans ((hLsel0 a).2.2.trans (le_of_eq (congrArg Finset.card ha)))
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = Nat.log 2 B.card := ⟨_, rfl⟩
  have hlog : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B →
      Nat.log 2 X.L[a].len ≤ L0 := fun a ha => by
    rw [hL0]; exact Nat.log_mono_right (hlen a ha)
  have hlog1 : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B →
      Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card ≤ L0 := fun a ha => by
    rw [hL0]
    exact Nat.log_mono_right ((host_card_mono X M₀ M₁ hM₁ hdvd a).trans
      (le_of_eq (congrArg Finset.card ha)))
  have hL0e : L0 ≤ X.e := by
    have h1 : Nat.log 2 B.card ≤ Nat.log 2 (2 ^ X.e) := Nat.log_mono_right (card_host_le X B hB)
    rw [Nat.log_pow (by norm_num)] at h1
    omega
  have hRspos : 0 < Rs := by linarith
  obtain ⟨blk, hb0', hbstep, hbL, ηb, hηb, hηb0, hηbsum, hηbR⟩ := block_data hm hb0 hC₀ X M₀ B hB
    L0 D₁ hD₁2 h hh0 hh hD₁ Rs hRspos h2Rs
  have hblkL : ∀ k ≤ L0, blk k ≤ k := blk_le blk L0 hb0' hbstep
  refine ⟨blk, L0, hL0, hb0', hbstep, hbL, ?_⟩
  -- the label probabilities
  have hgood' := hgood
  unfold AvoidCtx.BadBlock at hgood'
  push Not at hgood'
  obtain ⟨hgood1, hgood2⟩ := hgood'
  obtain ⟨μ, hμ0, hμ1, hμ2⟩ := exists_mu hm X V hne A₁ hA₁ B hB hgood1
  obtain ⟨hBsCard, hBsInj⟩ := enlarge_geom X B hB
  have hBsB : B.card ≤ (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card :=
    Finset.card_le_card (subset_enlarge B _)
  -- the prime
  obtain ⟨n₀, hn₀p, hn₀1, hn₀2⟩ := Nat.exists_prime_lt_and_le_two_mul
    (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card
    (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le hBpos hBsB))
  have : NeZero n₀ := ⟨hn₀p.ne_zero⟩
  have hRsn : Rs ≤ n₀ := by
    have h1 : (B.card : ℝ) ≤ (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card := by
      exact_mod_cast hBsB
    have h2 : ((enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card : ℝ) < n₀ := by
      exact_mod_cast hn₀1
    linarith
  obtain ⟨err2, herr2_0, herr2_sum, htbτ⟩ := htb X V hV i hi M₀ Lsel hLsel0 B hB n₀ hn₀p hn₀1
    hn₀2 Jstar hJ0 hJ
  have hVm : V.card ≤ m := by simpa using Finset.card_le_univ V
  have hf : ∀ a n τ, pSame X V i M₀ M₁ A₀ blk B a n τ → blk (Nat.log 2 X.L[a].len) < L0 + 1 :=
    fun a n τ hP => Nat.lt_succ_of_le ((hblkL _ (hlog a hP.1)).trans (hlog a hP.1))
  obtain ⟨hs, hs0, hs1, errT, herrT, htup, hsumT⟩ := tuple_part hm hb0 X V i M₀ M₁ Lsel A₀ A₁ A₂
    Jstar c₁ c₂ hA₀ hA₁ hA₂ hJ0 hc₁ hc₁c₂ hc₁c₂' blk L0 B hB hf hgood1 n₀ hn₀p hn₀1 err2 herr2_0
    herr2_sum htbτ
  obtain ⟨π, hπdef⟩ : ∃ π : LabelTuple X.S.Ω → ℕ → ℝ, ∀ τ j,
      π τ j = (A₀ ^ m)⁻¹ * piRec X V i M₀ M₁ Lsel A₀ blk B τ j := ⟨_, fun _ _ => rfl⟩
  have hπ0 : ∀ τ j, 0 ≤ π τ j := fun τ j => by
    rw [hπdef]; exact mul_nonneg (by positivity) (piRec_nonneg X V i M₀ M₁ Lsel A₀ blk B τ j)
  have hπsupp : ∀ τ j, π τ j ≠ 0 → (∀ l, (τ l).isSome ↔ l ∈ V) ∧ j ≤ L0 ∧
      ∃ k ∈ X.J τ, k ≤ L0 ∧ blk k = j := fun τ j hne =>
    piRec_ne_zero X V i M₀ M₁ Lsel A₀ blk B L0 hlog hlog1 hblkL τ j
      (fun h0 => hne (by rw [hπdef, h0, mul_zero]))
  have hπ1 : ∑ τ, ∑ j ∈ Finset.range (L0 + 1), π τ j ≤ 1 := by
    simp only [hπdef, ← Finset.mul_sum]
    exact pi_total_le X V i M₀ M₁ Lsel hLs1 A₀ hA₀ blk B hB L0 hlen hlog hblkL
  have herrL : ∀ j ι u, 0 ≤ errLdef X V M₀ B A₀ blk L0 j ι u := fun j ι u =>
    errLdef_nonneg X V M₀ B A₀ hA₀ blk L0 j ι u
  have hsing : ∀ j ι, ι ∈ V → ∀ u : X.S.Ω ι,
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => τ ι = some u), π τ j ≤
        c₂ * A₁ * A₀ ^ m * ηb j * μ ι u + errLdef X V M₀ B A₀ blk L0 j ι u := by
    intro j ι hι u
    simp only [hπdef]
    exact single_cmp' hm hb0 X V i M₀ M₁ Lsel hLsel0 A₀ A₁ c₂ hA₀ hA₁ hcbc₂ blk B hB L0 hlog μ hμ0
      hμ2 ηb hηb j ι hι u
  have hlt := hmain L0 blk hb0' hbstep n₀ hn₀p hRsn hs hs0 hs1 ηb μ hηb0 hηbsum hηbR hμ0
    hμ1 π hπ0
    hπsupp hπ1 errT (fun j ι u => errLdef X V M₀ B A₀ blk L0 j ι u) herrT herrL
    (fun τ => by simpa only [hπdef] using htup τ) hsing
  have hsumL := errLdef_sum_le hm X V M₀ B hBg A₀ hA₀ blk L0 hL0e hblkL
  have hlhs : ∑ τ, ∑ j ∈ Finset.range (L0 + 1), π τ j =
      (A₀ ^ m)⁻¹ * ((X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧ X.Surv V i M₀ A₀ a n τ ∧
        ∃ l ∈ X.J τ, Nat.log 2 X.L[a].len ≤ l ∧
          l ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card ∧
          blk l = blk (Nat.log 2 X.L[a].len))) := by
    simp only [hπdef, ← Finset.mul_sum]
    rw [sum_piRec X V i M₀ M₁ Lsel A₀ blk B L0 hf]
    rfl
  rw [← hlhs]
  have e1 : c₂ * (1 + Jstar) * (Real.exp q * (B.card : ℝ)⁻¹ *
        ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y) =
      c₂ * (1 + Jstar) * Real.exp q * (B.card : ℝ)⁻¹ *
        ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y := by ring
  linarith

end MultilinearJumps

end
