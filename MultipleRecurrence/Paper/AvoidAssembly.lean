module

public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidGlue
public import MultipleRecurrence.Paper.AvoidTol
public import MultipleRecurrence.Paper.AvoidSlotMain
public import MultipleRecurrence.Paper.AvoidSlotSum
public import MultipleRecurrence.Paper.AvoidLossRec
public import MultipleRecurrence.Paper.AvoidLossBad
public import MultipleRecurrence.Paper.AvoidLossBasic
public import MultipleRecurrence.Paper.AvoidBlockCost
public import MultipleRecurrence.Paper.AvoidBlockLabel
public import MultipleRecurrence.Paper.AvoidBlockEta
public import MultipleRecurrence.Paper.AvoidBlockBasic
public import MultipleRecurrence.Paper.AvoidTupleFinal
public import MultipleRecurrence.Paper.AvoidTupleProp

/-! # Lemma `avoid`: the assembly

The proof combines `avoidCoreU_one`, `avoidCoreU_step`, and
`avoid_of_oneSlot_and_stepU : AvoidStatement b C₀ κ C C₁`. -/

@[expose] public section

set_option linter.unusedVariables false

open scoped BigOperators

namespace MultilinearJumps


variable {m : ℕ}

variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

/-- a pointwise finite union costs at most the sum. -/
theorem recMass_biUnion (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (Lsel : Fin X.L.length → ℕ) {ι : Type} (S : Finset ι)
    (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (Q : ι → Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (hP : ∀ a n τ, P a n τ → ∃ j ∈ S, Q j a n τ) :
    X.recMass V Lsel P ≤ ∑ j ∈ S, X.recMass V Lsel (Q j) := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have h1 : X.recMass V Lsel P ≤ X.recMass V Lsel (fun _ _ _ => False) :=
      recMass_mono X V Lsel P _ fun a n τ h => by simpa using hP a n τ h
    rw [recMass_false] at h1
    simpa using h1
  | insert j S hj ih =>
    have h1 := recMass_union X V Lsel P (Q j) (fun a n τ => ∃ j' ∈ S, Q j' a n τ) (by
      intro a n τ h
      obtain ⟨j', hj', hq⟩ := hP a n τ h
      rcases Finset.mem_insert.1 hj' with rfl | hj'
      · exact Or.inl hq
      · exact Or.inr ⟨j', hj', hq⟩)
    rw [Finset.sum_insert hj]
    have h2 := ih (fun a n τ => ∃ j' ∈ S, Q j' a n τ) (fun a n τ h => h)
    linarith

open Classical in
/-- (D8) pointwise split of the marked surviving records of a block into the same-block event of
(A9a') and the different-block event of (A8c). -/
theorem block_union (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (M₀ t₁ : ℕ) (ht₁ : 1 ≤ t₁) (Lsel : Fin X.L.length → ℕ) (A₀ : ℝ) (B : Finset ℤ)
    (blk : ℕ → ℕ) (L0 : ℕ) (hL0 : L0 = Nat.log 2 B.card)
    (hbstep : ∀ k < L0, blk k ≤ blk (k + 1) ∧ blk (k + 1) ≤ blk k + 1) :
    X.recMass V Lsel (fun a n τ => subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        X.Marked (t₁ * M₀) a τ ∧ X.Surv V i M₀ A₀ a n τ) ≤
      X.recMass V Lsel (fun a n τ => subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        X.Surv V i M₀ A₀ a n τ ∧
        ∃ l ∈ X.J τ, Nat.log 2 X.L[a].len ≤ l ∧
          l ≤ Nat.log 2 (subdivisionHost X.A X.L (t₁ * M₀) X.L[a]).card ∧
          blk l = blk (Nat.log 2 X.L[a].len)) +
      X.recMass V Lsel (fun a n τ => subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) ∧
        ∃ l₀ ∈ blkBoundary blk L0, Nat.log 2 X.L[a].len < l₀ ∧
          l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L (t₁ * M₀) X.L[a]).card) := by
  have hpt : ∀ (a : Fin X.L.length) (n : ℕ) (τ : LabelTuple X.S.Ω),
      (subdivisionHost X.A X.L M₀ X.L[a] = B ∧ X.Marked (t₁ * M₀) a τ ∧
        X.Surv V i M₀ A₀ a n τ) →
      (subdivisionHost X.A X.L M₀ X.L[a] = B ∧ X.Surv V i M₀ A₀ a n τ ∧
        ∃ l ∈ X.J τ, Nat.log 2 X.L[a].len ≤ l ∧
          l ≤ Nat.log 2 (subdivisionHost X.A X.L (t₁ * M₀) X.L[a]).card ∧
          blk l = blk (Nat.log 2 X.L[a].len)) ∨
      (subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) ∧
        ∃ l₀ ∈ blkBoundary blk L0, Nat.log 2 X.L[a].len < l₀ ∧
          l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L (t₁ * M₀) X.L[a]).card) := by
    intro a n τ ⟨hhost, hmk, hsurv⟩
    obtain ⟨l, hl⟩ := hmk
    simp only [Finset.mem_inter, Finset.mem_Icc] at hl
    obtain ⟨hlJ, hl1, hl2⟩ := hl
    by_cases hbl : blk l = blk (Nat.log 2 X.L[a].len)
    · exact Or.inl ⟨hhost, hsurv, l, hlJ, hl1, hl2, hbl⟩
    · right
      have hsub := subdivisionHost_mul_subset X.A X.L M₀ t₁ ht₁ X.L[a]
      rw [hhost] at hsub
      have hlL0 : l ≤ L0 := by
        rw [hL0]
        exact hl2.trans (Nat.log_mono_right (Finset.card_le_card hsub))
      obtain ⟨l₀, hl₀, hk, hle⟩ := blk_cross blk L0 hbstep _ l hl1 hlL0 hbl
      exact ⟨hhost, hsurv.1, l₀, hl₀, hk, hle.trans hl2⟩
  exact recMass_union X V Lsel _ _ _ hpt

open Classical in
/-- (D8) the marked surviving records of one good block `B = B_{M₀}(a)` cost at most
`(|B|/|A|)` times the same-block bound (A9a') plus the different-block bound (A8c), after
replacing the `E_*` sums on a good block by `e^{-Λ/2}`.  `Pp` is the polynomial bound of (A9a')
for `Rs`, `Eb` the resulting error. -/
theorem block_cost (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧ ∀ {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}
      (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
      (hV : 2 ≤ V.card) (i : Fin m) (hi : i ∈ V) (M₀ t₁ : ℕ) (hM₀ : 0 < M₀) (ht₁ : 1 ≤ t₁)
      (Lsel : Fin X.L.length → ℕ)
      (hLsel : ∀ a : Fin X.L.length, X.L[a].len ≤ Lsel a ∧
        Lsel a ≤ (subdivisionHost X.A X.L (t₁ * M₀) X.L[a]).card)
      (A₀ A₁ A₂ γ Jb lam Pp Eb : ℝ) (hA₀ : 1 ≤ A₀) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
      (hγ0 : 0 < γ) (hγ1 : γ < 1) (hJb0 : 0 ≤ Jb)
      (hJb : Jb = (2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C)
      (hlam : lam = Cstar * (2 + q + K + ξ⁻¹) ^ 2)
      (hPp : Pp = (2 + Cstar * (2 + q + K + ξ⁻¹) + c₂ * A₁ * A₀ ^ m +
        c₂ * (1 + Jb) * A₂ ^ m + γ⁻¹) ^ C)
      (hEb : Eb = γ + (c₂ * (1 + Jb) * Real.exp q + 1) * Real.exp (-lam / 2) +
        c₂ * (1 + Jb) * A₂⁻¹ * (1 + A₁) ^ (m + 1))
      (D₁ : ℕ) (Rho : ℝ) (hRho : 1 ≤ Rho)
      (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ 1 / Rho)
      (hD₁ : (2 + Real.logb 2 C₀) * (1 / Rho) ≤ 1 / D₁)
      (hP : Pp ≤ Rho) (h2P : 2 * Pp ≤ D₁)
      (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L) (hBc : Rho ≤ B.card)
      (hgood : ¬ X.BadBlock A₁ lam B),
      X.recMass V Lsel (fun a n τ => subdivisionHost X.A X.L M₀ X.L[a] = B ∧
          X.Marked (t₁ * M₀) a τ ∧ X.Surv V i M₀ A₀ a n τ) ≤
        (B.card / X.A.card : ℝ) * (A₀ ^ m * Eb + A₀ ^ m * D₁ * (2 + Real.logb 2 C₀) *
          (((t₁ * M₀ : ℕ) : ℝ)⁻¹ + 1 / Rho)) := by
  obtain ⟨c₂, hc₂, hsame⟩ := same_block_mass' hm b hb0 C₀ hC₀
  refine ⟨c₂, hc₂, ?_⟩
  intro κ C C₁ Cstar q K ξ X V hV i hi M₀ t₁ hM₀ ht₁ Lsel hLsel A₀ A₁ A₂ γ Jb lam Pp Eb hA₀ hA₁ hA₂
    hγ0 hγ1 hJb0 hJb hlam hPp hEb D₁ Rho hRho hh hD₁ hP h2P B hB hBc hgood
  subst hlam hPp hEb
  have hM₁ : 0 < t₁ * M₀ := Nat.mul_pos (by omega) hM₀
  have hdvd : M₀ ∣ t₁ * M₀ := Dvd.intro_left _ rfl
  obtain ⟨Jstar, hJstar, hMS⟩ := X.marks.1
  have hJ : ∀ τ : LabelTuple X.S.Ω, (∃ i, (τ i).isSome) → ((X.J τ).card : ℝ) ≤ Jb :=
    fun τ hτ => ((hMS τ hτ).1.trans hJstar).trans hJb.symm.le
  have hRho0 : 0 < Rho := by linarith
  obtain ⟨Rs, hRs1, hRsle, hrest⟩ := hsame X V hV i hi M₀ (t₁ * M₀) hdvd hM₁ Lsel
    (fun a => ⟨X.len_pos a, (hLsel a).1, (hLsel a).2⟩) A₀ A₁ A₂ γ Jb hA₀ hA₁ hA₂ hγ0 hγ1 hJb0 hJ
    B hB
    hgood D₁ (1 / Rho) hh hD₁
  have hRsB : Rs ≤ B.card := by
    have := hRsle.trans hP
    linarith
  have h2R : 2 * Rs ≤ D₁ := by
    linarith [hRsle, h2P]
  obtain ⟨blk, L0, hL0, hbl0, hbstep, hbD, hsameb⟩ := hrest hRsB h2R
  have hcard := blkBoundary_card blk L0 D₁ hbl0 hbstep hbD
  have hdiff := different_block_cost X hC₀ V M₀ (t₁ * M₀) hdvd hM₁ Lsel (1 / Rho)
    (by positivity) hh A₀ hA₀ B (blkBoundary blk L0)
  have hU := block_union X V i M₀ t₁ ht₁ Lsel A₀ B blk L0 hL0 hbstep
  -- numerics
  have hAcard : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hBcard : (0 : ℝ) < B.card := by linarith
  have key : ∀ x y : ℝ, (X.A.card / B.card : ℝ) * x ≤ y → x ≤ (B.card / X.A.card : ℝ) * y := by
    intro x y hxy
    have h1 : x = (B.card / X.A.card : ℝ) * ((X.A.card / B.card : ℝ) * x) := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hxy (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  -- the same-block part
  have hEgood : (B.card : ℝ)⁻¹ * ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y ≤
      Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2) / 2) := by
    by_contra hcon
    exact hgood (Or.inr (not_le.1 hcon))
  have hsubB : ∑ y ∈ B, X.Estar y ≤
      ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => X.Estar_nonneg y
    intro y hy
    simp only [enlarge, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨y, hy, by omega, by omega⟩
  have hEn : 0 ≤ ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y :=
    Finset.sum_nonneg fun y _ => X.Estar_nonneg y
  have hc₂J : 0 ≤ c₂ * (1 + Jb) := by positivity
  have hsameEb : (A₀ ^ m)⁻¹ * ((X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧ X.Surv V i M₀ A₀ a n τ ∧
        ∃ l ∈ X.J τ, Nat.log 2 X.L[a].len ≤ l ∧
          l ≤ Nat.log 2 (subdivisionHost X.A X.L (t₁ * M₀) X.L[a]).card ∧
          blk l = blk (Nat.log 2 X.L[a].len))) ≤
      γ + (c₂ * (1 + Jb) * Real.exp q + 1) * Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2) / 2) +
        c₂ * (1 + Jb) * A₂⁻¹ * (1 + A₁) ^ (m + 1) := by
    refine hsameb.le.trans ?_
    have e1 : c₂ * (1 + Jb) * Real.exp q * (B.card : ℝ)⁻¹ *
        ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y ≤
        c₂ * (1 + Jb) * Real.exp q * Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2) / 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hEgood (by positivity)
    have e2 : (B.card : ℝ)⁻¹ * ∑ y ∈ B, X.Estar y ≤
        Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2) / 2) :=
      (mul_le_mul_of_nonneg_left hsubB (by positivity)).trans hEgood
    nlinarith [e1, e2]
  have hA₀m : 0 < A₀ ^ m := by positivity
  have alg : ∀ (x E : ℝ), (A₀ ^ m)⁻¹ * ((X.A.card / B.card : ℝ) * x) ≤ E →
      (X.A.card / B.card : ℝ) * x ≤ A₀ ^ m * E := by
    intro x E hx
    have := mul_le_mul_of_nonneg_left hx hA₀m.le
    rwa [mul_inv_cancel_left₀ hA₀m.ne'] at this
  have h1 := alg _ _ hsameEb
  -- the different-block part
  have hVm : V.card ≤ m := by
    have := Finset.card_le_univ V
    rwa [Fintype.card_fin] at this
  have hlogb : 0 ≤ Real.logb 2 C₀ := Real.logb_nonneg (by norm_num) hC₀
  have h2 : (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) ∧
        ∃ l₀ ∈ blkBoundary blk L0, Nat.log 2 X.L[a].len < l₀ ∧
          l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L (t₁ * M₀) X.L[a]).card) ≤
      A₀ ^ m * D₁ * (2 + Real.logb 2 C₀) * (((t₁ * M₀ : ℕ) : ℝ)⁻¹ + 1 / Rho) := by
    refine hdiff.trans ?_
    have e1 : A₀ ^ V.card ≤ A₀ ^ m := pow_le_pow_right₀ hA₀ hVm
    have e2 : ((blkBoundary blk L0).card : ℝ) ≤ D₁ := by exact_mod_cast hcard
    have e3 : 0 ≤ 2 + Real.logb 2 C₀ := by linarith
    have e4 : 0 ≤ (((t₁ * M₀ : ℕ) : ℝ)⁻¹ + 1 / Rho) := by positivity
    gcongr
  refine (hU.trans (add_le_add (key _ _ h1) (key _ _ h2))).trans (le_of_eq ?_)
  ring

namespace StepData
variable (d : StepData)

end StepData
open Classical in
/-- (D8) the surviving records (the term `r5`): summing the per-block bounds over the blocks with
`t_{I_a} < Rt`, using (i) `blocks_total_size`. -/
theorem rem_bound (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧ ∀ {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}
      (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (hV : 2 ≤ V.card)
      (i : Fin m) (hi : i ∈ V) (M₀ : ℕ) (hM₀ : 0 < M₀) (ε Mb : ℝ) (hMb : (M₀ : ℝ) ≤ Mb)
      (d : StepData) (hd : d = stepData b C₀ C c₂ Cstar q K ξ ε Mb)
      (hbud : d.Budget (max C₁ 0)) (Lsel : Fin X.L.length → ℕ)
      (hLsel : ∀ a : Fin X.L.length, X.L[a].len ≤ Lsel a ∧
        Lsel a ≤ (subdivisionHost X.A X.L (d.t₁ * M₀) X.L[a]).card)
      (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ 1 / d.R0)
      (hcard : ∀ I ∈ Paper.occupiedHosts X.L, d.R0 ≤ I.card),
      X.recMass V Lsel
        (X.EvRem V i M₀ (d.t₁ * M₀) d.Rt d.A₀ (X.badUnion d.A₁ d.lam)) ≤ d.ε / 3 := by
  obtain ⟨c₂, hc₂, hblock⟩ := block_cost hm b hb0 C₀ hC₀
  refine ⟨c₂, hc₂, ?_⟩
  intro κ C C₁ Cstar q K ξ X V hV i hi M₀ hM₀ ε Mb hMb d hd hbud Lsel hLsel hh hcard
  have hJb : d.Jb = (2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C := by subst hd; rfl
  have hlam : d.lam = Cstar * (2 + q + K + ξ⁻¹) ^ 2 := by subst hd; rfl
  have hPp : d.P = (2 + Cstar * (2 + q + K + ξ⁻¹) + c₂ * d.A₁ * d.A₀ ^ m +
      c₂ * (1 + d.Jb) * d.A₂ ^ m + d.γ⁻¹) ^ C := by subst hd; rfl
  have hEb : d.Eb = d.γ + (c₂ * (1 + d.Jb) * Real.exp q + 1) * Real.exp (-d.lam / 2) +
      c₂ * (1 + d.Jb) * d.A₂⁻¹ * (1 + d.A₁) ^ (m + 1) := by subst hd; rfl
  have hcC : d.cC = 2 + Real.logb 2 C₀ := by subst hd; rfl
  have hmd : d.m = m := by subst hd; rfl
  have hMbd : d.Mb = Mb := by subst hd; rfl
  have hc₂d : d.c₂ = c₂ := by subst hd; rfl
  have hRt0 : 0 < d.Rt := hbud.hRt
  have hR0pos : 0 < d.R0 := by linarith [hbud.hR0]
  set U := X.badUnion d.A₁ d.lam with hU
  set M₁ := d.t₁ * M₀ with hM₁
  set T : Finset (Finset ℤ) :=
    (Finset.univ.filter fun a : Fin X.L.length => pathSum X.A X.L X.L[a].host < (d.Rt : ℝ)).image
      fun a => subdivisionHost X.A X.L M₀ X.L[a] with hT
  set Tg : Finset (Finset ℤ) := T.filter fun B => ¬ X.BadBlock d.A₁ d.lam B with hTg
  have hRem : ∀ (a : Fin X.L.length) (n : ℕ) (τ : LabelTuple X.S.Ω),
      X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ → subdivisionHost X.A X.L M₀ X.L[a] ∈ Tg := by
    intro a n τ h
    obtain ⟨-, -, hpath, hcen⟩ := h
    have hspec := subdivisionHost_spec b C₀ X.A X.isDyadicRoot X.L X.hL M₀ _ (X.mem_L a)
    refine Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpath⟩,
      rfl⟩, fun hbad => hcen ?_⟩
    have hmem : subdivisionHost X.A X.L M₀ X.L[a] ∈
        (Paper.occupiedHosts X.L).filter fun B => B ∈ dyadicGrid X.A ∧ X.BadBlock d.A₁ d.lam B :=
      Finset.mem_filter.2 ⟨hspec.2.2.1, hspec.1, hbad⟩
    exact Finset.subset_biUnion_of_mem id hmem (hspec.2.1 (X.center_mem_host a))
  refine (le_of_eq (recMass_blocks X V Lsel M₀ Tg (X.EvRem V i M₀ M₁ d.Rt d.A₀ U) hRem)).trans ?_
  -- the per-block bound
  set Cc : ℝ := d.A₀ ^ m * d.Eb + d.A₀ ^ m * d.D₁ * (2 + Real.logb 2 C₀) *
      (((M₁ : ℕ) : ℝ)⁻¹ + 1 / d.R0) with hCc
  have hper : ∀ B ∈ Tg, X.recMass V Lsel (fun a n τ => subdivisionHost X.A X.L M₀ X.L[a] = B ∧
      X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ) ≤ (B.card / X.A.card : ℝ) * Cc := by
    intro B hB
    obtain ⟨hBT, hgood⟩ := Finset.mem_filter.1 hB
    obtain ⟨a, -, haB⟩ := Finset.mem_image.1 hBT
    have hBocc : B ∈ Paper.occupiedHosts X.L :=
      haB ▸ (subdivisionHost_spec b C₀ X.A X.isDyadicRoot X.L X.hL M₀ _ (X.mem_L a)).2.2.1
    have hmono : X.recMass V Lsel (fun a n τ => subdivisionHost X.A X.L M₀ X.L[a] = B ∧
          X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ) ≤
        X.recMass V Lsel (fun a n τ => subdivisionHost X.A X.L M₀ X.L[a] = B ∧
          X.Marked M₁ a τ ∧ X.Surv V i M₀ d.A₀ a n τ) :=
      recMass_mono X V Lsel _ _ (by
        intro a' n τ h
        exact ⟨h.1, h.2.1, h.2.2.1⟩)
    refine le_trans hmono ?_
    exact hblock X V hV i hi M₀ d.t₁ hM₀ hbud.ht₁ Lsel hLsel d.A₀ d.A₁ d.A₂ d.γ d.Jb d.lam d.P
      d.Eb hbud.hA₀ hbud.hA₁ hbud.hA₂ hbud.hγ0 hbud.hγ1 hbud.hJb0 hJb hlam hPp hEb d.D₁ d.R0
      hbud.hR0 hh (by rw [← hcC]; exact hbud.hD) hbud.hP hbud.h2P B hBocc
      (hcard _ hBocc) hgood
  -- sum over the blocks
  have hc₂0 : 0 < c₂ := by linarith
  have hA₂0 : 0 < d.A₂ := by linarith [hbud.hA₂]
  have hA₁0 : 0 < d.A₁ := by linarith [hbud.hA₁]
  have hEb0 : 0 ≤ d.Eb := by
    rw [hEb]
    have := hbud.hγ0
    have := hbud.hJb0
    positivity
  have hCc0 : 0 ≤ Cc := by
    have h1 := hEb0
    have := hbud.hA₀
    have : (0 : ℝ) ≤ d.D₁ := Nat.cast_nonneg _
    have : 0 ≤ Real.logb 2 C₀ := Real.logb_nonneg (by norm_num) hC₀
    rw [hCc]
    positivity
  have hAcard : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hsum : ∑ B ∈ Tg, (B.card : ℝ) ≤ d.Rt * M₀ * X.A.card :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans
      (blocks_total_size b C₀ X.A X.isDyadicRoot X.L X.hL M₀ hM₀ d.Rt)
  have hfrac : (∑ B ∈ Tg, (B.card : ℝ)) / X.A.card ≤ d.Rt * M₀ := by
    rw [div_le_iff₀ hAcard]
    exact hsum
  refine (Finset.sum_le_sum hper).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_div]
  refine (mul_le_mul_of_nonneg_right hfrac hCc0).trans ?_
  have hnum := rem_numeric (d.Rt : ℝ) (M₀ : ℝ) Mb (d.A₀ ^ m) d.Eb d.D₁ d.cC d.t₁ d.R0 d.ε
    (Nat.cast_nonneg _) (by exact_mod_cast hM₀) hMb (by have := hbud.hA₀; positivity)
    hEb0 (Nat.cast_nonneg _)
    (by rw [hcC]; have : 0 ≤ Real.logb 2 C₀ := Real.logb_nonneg (by norm_num) hC₀; linarith)
    (by have := hbud.ht₁; exact_mod_cast (by omega : 0 < d.t₁)) hR0pos
    (by have h := hbud.n4; rw [hmd, hMbd] at h; exact h)
    (by have h := hbud.n5; rw [hmd, hMbd, hEb] at h; rw [hEb]; exact h)
  rw [hcC] at hnum
  simpa [hCc, hM₁, Nat.cast_mul] using hnum

open Classical in
/-- (D8) the per-context estimate of the induction step: given the induction hypothesis for the
singletons and `V ∖ {i}` at `M₀` (`hsing`, `hcomp`), and the numerical budget `d.Budget`, the
marked mass of `V` at `M₁ = t₁ M₀` is at most `ε`.  Assembly of (A3), (A4), (A5), (A8c), (A9a')
and the glue (i), (iii). -/
theorem step_main (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧ ∀ {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}
      (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (hV : 2 ≤ V.card)
      (i : Fin m) (hi : i ∈ V) (M₀ : ℕ) (hM₀ : 0 < M₀) (ε Mb : ℝ) (hMb : (M₀ : ℝ) ≤ Mb)
      (d : StepData) (hd : d = stepData b C₀ C c₂ Cstar q K ξ ε Mb)
      (hbud : d.Budget (max C₁ 0)) (Lsel : Fin X.L.length → ℕ)
      (hLsel : ∀ a : Fin X.L.length, X.L[a].len ≤ Lsel a ∧
        Lsel a ≤ (subdivisionHost X.A X.L (d.t₁ * M₀) X.L[a]).card)
      (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ 1 / d.R0)
      (hcard : ∀ I ∈ Paper.occupiedHosts X.L, d.R0 ≤ I.card)
      (hsing : ∀ j ∈ V, markedMass b X.S X.J {j} X.A X.L M₀ Lsel ≤ d.eps')
      (hcomp : markedMass b X.S X.J (V.erase i) X.A X.L M₀ Lsel ≤ d.eps'),
      markedMass b X.S X.J V X.A X.L (d.t₁ * M₀) Lsel ≤ ε := by
  obtain ⟨c₂, hc₂, hrem⟩ := rem_bound hm b hb0 C₀ hC₀
  refine ⟨c₂, hc₂, ?_⟩
  intro κ C C₁ Cstar q K ξ X V hV i hi M₀ hM₀ ε Mb hMb d hd hbud Lsel hLsel hh hcard hsing hcomp
  have hmd : d.m = m := by subst hd; rfl
  have hrd : d.r = readsK b K := by subst hd; rfl
  have hεd : d.ε = ε := by subst hd; rfl
  have hlam : d.lam = Cstar * (2 + q + K + ξ⁻¹) ^ 2 := by subst hd; rfl
  have hcbd : d.cb = 3 * (9 + 8 * (Paper.bStar b : ℝ)) := by subst hd; rfl
  have hKd : d.K = K := by subst hd; rfl
  have hqd : d.q = q := by subst hd; rfl
  have hr1 : 1 ≤ readsK b K := hrd ▸ hbud.hr
  have hVm : V.card ≤ m := by
    have := Finset.card_le_univ V
    rwa [Fintype.card_fin] at this
  have hpos : ∀ a : Fin X.L.length, 0 < Lsel a := fun a => lt_of_lt_of_le (X.len_pos a) (hLsel a).1
  have hLs : ∀ a : Fin X.L.length, Lsel a ≤ X.A.card := fun a =>
    (hLsel a).2.trans (X.host_card_le _ a)
  have hRt0 : 0 < d.Rt := hbud.hRt
  have hA₀0 : 0 < d.A₀ := by linarith [hbud.hA₀]
  have hVne : V.Nonempty := ⟨i, hi⟩
  have hVi : (V.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  rw [markedMass_eq_recMass]
  set U := X.badUnion d.A₁ d.lam with hU
  set M₁ := d.t₁ * M₀ with hM₁
  have hdec : ∀ (a : Fin X.L.length) (n : ℕ) (τ : LabelTuple X.S.Ω), X.Marked M₁ a τ →
      (∃ j ∈ V, X.EvSing M₀ j a n τ) ∨ (X.EvComp V i M₀ a n τ ∨ (X.EvTrunc V d.Rt d.A₀ a n τ ∨
        (X.EvBad U a n τ ∨ X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ))) :=
    fun a n τ h => marked_decomp X V i M₀ M₁ d.Rt d.A₀ U a n τ h
  have u1 := recMass_union X V Lsel (fun a _ τ => X.Marked M₁ a τ)
    (fun a n τ => ∃ j ∈ V, X.EvSing M₀ j a n τ)
    (fun a n τ => X.EvComp V i M₀ a n τ ∨ (X.EvTrunc V d.Rt d.A₀ a n τ ∨
        (X.EvBad U a n τ ∨ X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ))) hdec
  have u2 := recMass_union X V Lsel
    (fun a n τ => X.EvComp V i M₀ a n τ ∨ (X.EvTrunc V d.Rt d.A₀ a n τ ∨
        (X.EvBad U a n τ ∨ X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ)))
    (X.EvComp V i M₀) (fun a n τ => X.EvTrunc V d.Rt d.A₀ a n τ ∨
        (X.EvBad U a n τ ∨ X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ)) (fun a n τ h => h)
  have u3 := recMass_union X V Lsel
    (fun a n τ => X.EvTrunc V d.Rt d.A₀ a n τ ∨
        (X.EvBad U a n τ ∨ X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ))
    (X.EvTrunc V d.Rt d.A₀) (fun a n τ => X.EvBad U a n τ ∨ X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ)
    (fun a n τ h => h)
  have u4 := recMass_union X V Lsel
    (fun a n τ => X.EvBad U a n τ ∨ X.EvRem V i M₀ M₁ d.Rt d.A₀ U a n τ)
    (X.EvBad U) (X.EvRem V i M₀ M₁ d.Rt d.A₀ U) (fun a n τ h => h)
  -- r1: singleton deletions
  have b1 : X.recMass V Lsel (fun a n τ => ∃ j ∈ V, X.EvSing M₀ j a n τ) ≤
      V.card * (Real.sqrt d.eps' * readsK b K ^ V.card) := by
    refine (recMass_biUnion X V Lsel V _ (fun j => X.EvSing M₀ j) (fun a n τ h => h)).trans ?_
    have : ∀ j ∈ V, X.recMass V Lsel (X.EvSing M₀ j) ≤
        Real.sqrt d.eps' * readsK b K ^ V.card := fun j hj =>
      subtuple_loss X V {j} (Finset.singleton_subset_iff.2 hj) (Finset.singleton_nonempty j) M₀
        Lsel hpos hLs d.eps' (hsing j hj)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have b2 : X.recMass V Lsel (X.EvComp V i M₀) ≤ Real.sqrt d.eps' * readsK b K ^ V.card :=
    subtuple_loss X V (V.erase i) (Finset.erase_subset i V) hVi M₀ Lsel hpos hLs d.eps' hcomp
  have b3 : X.recMass V Lsel (X.EvTrunc V d.Rt d.A₀) ≤
      readsK b K ^ V.card / Real.sqrt d.Rt +
        V.card * readsK b K ^ (V.card + 1) / d.A₀ :=
    size_truncation_loss X V hVne Lsel hpos hLs d.Rt hRt0 d.A₀ hA₀0
  have b4 : X.recMass V Lsel (X.EvBad U) ≤
      readsK b K ^ V.card * Real.sqrt ((U.card : ℝ) / X.A.card) :=
    overlap_loss X V hVne Lsel hpos hLs U
  have hfrac : (U.card : ℝ) / X.A.card ≤ badFracBound m (3 * (9 + 8 * (Paper.bStar b : ℝ))) K
      d.A₁ q (max C₁ 0) (Cstar * (2 + q + K + ξ⁻¹) ^ 2) :=
    by rw [hU, hlam]; exact bad_fraction_le X hm d.A₁ (by linarith [hbud.hA₁])
  have b5 : X.recMass V Lsel (X.EvRem V i M₀ M₁ d.Rt d.A₀ U) ≤ d.ε / 3 :=
    hrem X V hV i hi M₀ hM₀ ε Mb hMb d hd hbud Lsel hLsel hh hcard
  -- numerics
  have n1 := hbud.n1
  have n2 := hbud.n2
  have n3 := hbud.n3
  rw [hmd] at n1 n2 n3
  rw [hrd] at n1 n2 n3
  have hsq : 0 ≤ Real.sqrt d.eps' := Real.sqrt_nonneg _
  have hrpow : readsK b K ^ V.card ≤ readsK b K ^ m := pow_le_pow_right₀ hr1 hVm
  have hrpow' : readsK b K ^ (V.card + 1) ≤ readsK b K ^ (m + 1) :=
    pow_le_pow_right₀ hr1 (by omega)
  have hVm' : (V.card : ℝ) ≤ m := by exact_mod_cast hVm
  have t12 : V.card * (Real.sqrt d.eps' * readsK b K ^ V.card) +
      Real.sqrt d.eps' * readsK b K ^ V.card ≤ d.ε / 6 := by
    refine le_trans ?_ n1
    have h0 : 0 ≤ readsK b K ^ V.card := by positivity
    calc V.card * (Real.sqrt d.eps' * readsK b K ^ V.card) + Real.sqrt d.eps' * readsK b K ^ V.card
        = ((V.card : ℝ) + 1) * (Real.sqrt d.eps' * readsK b K ^ V.card) := by ring
      _ ≤ ((m : ℝ) + 1) * (Real.sqrt d.eps' * readsK b K ^ m) := by gcongr
      _ = _ := by ring
  have t3 : readsK b K ^ V.card / Real.sqrt d.Rt + V.card * readsK b K ^ (V.card + 1) / d.A₀ ≤
      d.ε / 6 := by
    refine le_trans ?_ n2
    have hsR : 0 < Real.sqrt d.Rt := Real.sqrt_pos.2 (by exact_mod_cast hRt0)
    gcongr
  have t4 : readsK b K ^ V.card * Real.sqrt ((U.card : ℝ) / X.A.card) ≤ d.ε / 6 := by
    refine le_trans ?_ n3
    rw [hlam, hcbd, hKd, hqd]
    have hAcard : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
    gcongr
  have hε0 := hbud.hε0
  rw [hεd] at hε0 b5 t12 t3 t4
  have hall := u1.trans (add_le_add le_rfl (u2.trans (add_le_add le_rfl (u3.trans
    (add_le_add le_rfl u4)))))
  linarith

/-- (D8) **assembly of `avoidCore_step`** (uniform form).  Quantifier bookkeeping: the exponent
`a'` for the induction hypothesis comes from `step_eps_prime`; the induction hypothesis (at `a'`)
gives `Cs₀', CR'` independent of `Cstar`; `Mb = ∏ R0_j · R0_c ≤ W^{CR'(m+1)}`; `step_budget`
and `step_R0_poly` give `Cs₁`, `CR₁`; the case `|V| ≤ n` is the induction hypothesis itself. -/
theorem avoidCoreU_step (n : ℕ) (hn : 1 ≤ n) (h : AvoidUpToU b C₀ κ C C₁ n) :
    AvoidCoreUpToU b C₀ κ C C₁ (n + 1) := by
  intro hm2 hinj hb0 h8 a_star ha
  have hm : 1 ≤ m := by omega
  have hC₀ : 1 ≤ C₀ := by
    have h1 : (1 : ℝ) ≤ (Paper.bStar b : ℝ) := by exact_mod_cast one_le_bStar hm b hb0
    linarith
  obtain ⟨c₂, hc₂, hmain⟩ := step_main hm b hb0 C₀ hC₀
  obtain ⟨cr, hcrdef⟩ : ∃ cr : ℝ,
      cr = max 1 (readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ))) := ⟨_, rfl⟩
  have hcr : 1 ≤ cr := hcrdef ▸ le_max_left _ _
  obtain ⟨a', ha', heps⟩ := step_eps_prime m hm cr a_star hcr ha
  obtain ⟨Cs₀, hCs₀, CR₀, hIH0⟩ := h hm2 hinj hb0 h8 a_star ha
  obtain ⟨Cs₀', hCs₀', CR', hIH'⟩ := h hm2 hinj hb0 h8 a' ha'
  have hcb : 1 ≤ 3 * (9 + 8 * (Paper.bStar b : ℝ)) := by
    have := Nat.cast_nonneg (α := ℝ) (Paper.bStar b)
    linarith
  have hcC : 2 ≤ 2 + Real.logb 2 C₀ := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hC₀
    linarith
  obtain ⟨Cs₁, hCs₁, hbud⟩ := step_budget m C (3 * (9 + 8 * (Paper.bStar b : ℝ)))
    (2 + Real.logb 2 C₀) c₂ cr (max C₁ 0) a_star (CR' * (m + 1)) hm2 hcb hcC hc₂ hcr
    (le_max_right _ _) ha
  obtain ⟨CR₁, hR0p⟩ := step_R0_poly m C (3 * (9 + 8 * (Paper.bStar b : ℝ)))
    (2 + Real.logb 2 C₀) c₂ cr a_star (CR' * (m + 1)) hm2 hcb hcC hc₂ hcr ha
  refine ⟨max (max Cs₀ Cs₀') Cs₁, le_trans hCs₀ (le_trans (le_max_left _ _) (le_max_left _ _)),
    max CR₀ CR₁, ?_⟩
  intro Cstar hCstar V q K ξ ε hVne hVcard hq hK hξ0 hξ1 hε0 hε1 hεa
  have hCsA : Cs₀ ≤ Cstar := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCstar
  have hCsB : Cs₀' ≤ Cstar := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCstar
  have hCsC : Cs₁ ≤ Cstar := le_trans (le_max_right _ _) hCstar
  have hCs1 : 1 ≤ Cstar := le_trans hCs₁ hCsC
  have hξinv : 1 < ξ⁻¹ := (one_lt_inv₀ hξ0).2 hξ1
  have hQ6 : 6 ≤ 2 + q + K + ξ⁻¹ := by linarith
  have hW1 : 1 ≤ Cstar * (2 + q + K + ξ⁻¹) := by nlinarith
  by_cases hV1 : V.card ≤ n
  · obtain ⟨R0, hR01, hR0le, hX⟩ := hIH0 Cstar hCsA V q K ξ ε hVne hV1 hq hK hξ0 hξ1 hε0 hε1 hεa
    refine ⟨R0, hR01, hR0le.trans (pow_le_pow_right₀ hW1 (le_max_left _ _)), ?_⟩
    intro X hXd
    obtain ⟨M, hM1, hMle, hM⟩ := hX X hXd
    refine ⟨M, hM1, hMle, fun Lsel hLsel => ?_⟩
    simpa using hM 1 le_rfl Lsel (by simpa using hLsel)
  have hV2 : 2 ≤ V.card := by omega
  have hVn : V.card = n + 1 := by omega
  obtain ⟨i, hi⟩ := hVne
  have hVi : (V.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  have hVic : (V.erase i).card ≤ n := by rw [Finset.card_erase_of_mem hi]; omega
  -- the tolerance for the induction hypothesis
  obtain ⟨hr1, hr2⟩ := readsK_le b q K ξ hq hK hξ0
  rw [← hcrdef] at hr2
  obtain ⟨he0, he1, hea⟩ := heps (stepData b C₀ C c₂ Cstar q K ξ ε 0) rfl hq hK hξ0 hξ1 hε0 hε1
    hεa hr1 hr2
  have hsingle := fun j : Fin m => hIH' Cstar hCsB {j} q K ξ
    (stepData b C₀ C c₂ Cstar q K ξ ε 0).eps' ⟨j, Finset.mem_singleton_self j⟩
    (by simpa using hn) hq hK hξ0 hξ1 he0 he1 hea
  choose R0s hR0s1 hR0sle hXs using hsingle
  obtain ⟨R0c, hR0c1, hR0cle, hXc⟩ := hIH' Cstar hCsB (V.erase i) q K ξ
    (stepData b C₀ C c₂ Cstar q K ξ ε 0).eps' hVi hVic hq hK hξ0 hξ1 he0 he1 hea
  -- `Mb`, a bound for the product of the induction subdivisions
  have hprod1 : 1 ≤ ∏ j, R0s j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin m => (1 : ℝ)) (g := R0s)
      (fun _ _ => zero_le_one) (fun j _ => hR0s1 j)
    simpa using this
  have hprodW : ∏ j, R0s j ≤ ((Cstar * (2 + q + K + ξ⁻¹)) ^ CR') ^ m := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := R0s)
      (g := fun _ : Fin m => (Cstar * (2 + q + K + ξ⁻¹)) ^ CR')
      (fun j _ => zero_le_one.trans (hR0s1 j)) (fun j _ => hR0sle j)
    simpa using this
  have hMb1 : 1 ≤ (∏ j, R0s j) * R0c := by nlinarith
  have hMbW : (∏ j, R0s j) * R0c ≤ (Cstar * (2 + q + K + ξ⁻¹)) ^ (CR' * (m + 1)) := by
    have e : ((Cstar * (2 + q + K + ξ⁻¹)) ^ CR') ^ m * (Cstar * (2 + q + K + ξ⁻¹)) ^ CR' =
        (Cstar * (2 + q + K + ξ⁻¹)) ^ (CR' * (m + 1)) := by
      have e2 : CR' * m + CR' = CR' * (m + 1) := by ring
      rw [← pow_mul, ← pow_add, e2]
    rw [← e]
    exact mul_le_mul hprodW hR0cle (by linarith) (by positivity)
  set Mb := (∏ j, R0s j) * R0c with hMbdef
  have hB := hbud (stepData b C₀ C c₂ Cstar q K ξ ε Mb) rfl rfl rfl rfl rfl hCsC hq hK hξ0 hξ1 hε0
    hε1 hεa hr1 hr2 hMb1 hMbW
  obtain ⟨hR0le, ht₁Mb⟩ := hR0p (stepData b C₀ C c₂ Cstar q K ξ ε Mb) rfl rfl rfl rfl rfl hCs1 hq
    hK hξ0 hξ1 hε0 hε1 hεa hr1 hr2 hMb1 hMbW
  set d := stepData b C₀ C c₂ Cstar q K ξ ε Mb with hd
  refine ⟨d.R0, hB.hR0, hR0le.trans (pow_le_pow_right₀ hW1 (le_max_right _ _)), ?_⟩
  intro X hX
  have hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ 1 / d.R0 :=
    fun I hI => (le_max_left _ _).trans (hX I hI)
  have hR0pos : 0 < d.R0 := by linarith [hB.hR0]
  have hcard : ∀ I ∈ Paper.occupiedHosts X.L, d.R0 ≤ I.card := by
    intro I hI
    have h1 := (le_max_right _ _).trans (hX I hI)
    have hIpos : (0 : ℝ) < I.card := by exact_mod_cast X.card_host_pos I hI
    rw [one_div] at h1
    exact (inv_le_inv₀ hIpos hR0pos).1 h1
  have hMbd : d.Mb = Mb := rfl
  have hMbR0 : Mb ≤ d.R0 := by
    have ht1 : (1 : ℝ) ≤ d.t₁ := by exact_mod_cast hB.ht₁
    have h0 := mul_nonneg (sub_nonneg.2 ht1) (by linarith only [hMb1] : (0 : ℝ) ≤ Mb)
    rw [hMbd] at ht₁Mb
    linarith only [h0, ht₁Mb]
  have hprodle : ∀ j : Fin m, R0s j ≤ ∏ k, R0s k := by
    intro j
    have h1 : ∏ k ∈ Finset.univ.erase j, (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase j, R0s k :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun k _ => hR0s1 k)
    rw [Finset.prod_const_one] at h1
    have h2 := Finset.mul_prod_erase Finset.univ R0s (Finset.mem_univ j)
    rw [← h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith only [hR0s1 j] : (0 : ℝ) ≤ R0s j)
    linarith only [h3]
  have hdens : ∀ j : Fin m, ∀ I ∈ Paper.occupiedHosts X.L,
      max (density X.L I) ((I.card : ℝ)⁻¹) ≤ 1 / R0s j := by
    intro j I hI
    have hle : R0s j ≤ d.R0 := by
      refine le_trans ?_ hMbR0
      have h3 := hprodle j
      have h4 := mul_le_mul_of_nonneg_left hR0c1 (by linarith only [hprod1] : (0 : ℝ) ≤ ∏ k, R0s k)
      rw [hMbdef]
      linarith only [h3, h4, hprod1]
    exact (hX I hI).trans (one_div_le_one_div_of_le (by linarith only [hR0s1 j]) hle)
  have hdensc : ∀ I ∈ Paper.occupiedHosts X.L,
      max (density X.L I) ((I.card : ℝ)⁻¹) ≤ 1 / R0c := by
    intro I hI
    have hle : R0c ≤ d.R0 := by
      refine le_trans ?_ hMbR0
      have h4 := mul_le_mul_of_nonneg_right hprod1 (by linarith only [hR0c1] : (0 : ℝ) ≤ R0c)
      rw [hMbdef]
      linarith only [h4]
    exact (hX I hI).trans (one_div_le_one_div_of_le (by linarith only [hR0c1]) hle)
  choose Mj hMj1 hMjle hMjt using fun j => hXs j X (hdens j)
  obtain ⟨Mc, hMc1, hMcle, hMct⟩ := hXc X hdensc
  have hM₀pos : 0 < (∏ j, Mj j) * Mc :=
    Nat.mul_pos (Finset.prod_pos fun j _ => hMj1 j) hMc1
  have hM₀Mb : (((∏ j, Mj j) * Mc : ℕ) : ℝ) ≤ Mb := by
    push_cast
    refine mul_le_mul ?_ hMcle (by positivity) (by linarith)
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => hMjle j)
  set M₀ := (∏ j, Mj j) * Mc with hM₀
  refine ⟨d.t₁ * M₀, Nat.mul_pos (by have := hB.ht₁; omega) hM₀pos, ?_, ?_⟩
  · push_cast
    have ht0 : (0 : ℝ) ≤ d.t₁ := Nat.cast_nonneg _
    calc (d.t₁ : ℝ) * M₀ ≤ d.t₁ * Mb := mul_le_mul_of_nonneg_left hM₀Mb ht0
      _ ≤ d.R0 := ht₁Mb
  · intro Lsel hLsel
    have hLsel0 : ∀ a : Fin X.L.length, X.L[a].len ≤ Lsel a ∧
        Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card := fun a =>
      ⟨(hLsel a).1, (hLsel a).2.trans (Finset.card_le_card
        (subdivisionHost_mul_subset X.A X.L M₀ d.t₁ hB.ht₁ X.L[a]))⟩
    have hsing : ∀ j ∈ V, markedMass b X.S X.J {j} X.A X.L M₀ Lsel ≤ d.eps' := by
      intro j _
      obtain ⟨t, ht⟩ : Mj j ∣ M₀ :=
        Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · simp at ht; omega
        · exact h
      have e : t * Mj j = M₀ := by rw [ht, mul_comm]
      have := hMjt j t ht1 Lsel (by intro a; rw [e]; exact hLsel0 a)
      rw [e] at this
      exact this
    have hcomp : markedMass b X.S X.J (V.erase i) X.A X.L M₀ Lsel ≤ d.eps' := by
      obtain ⟨t, ht⟩ : Mc ∣ M₀ := Dvd.intro_left _ rfl
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · simp at ht; omega
        · exact h
      have e : t * Mc = M₀ := by rw [ht, mul_comm]
      have := hMct t ht1 Lsel (by intro a; rw [e]; exact hLsel0 a)
      rw [e] at this
      exact this
    exact hmain X V hV2 i hi M₀ hM₀pos ε Mb hM₀Mb d rfl hB Lsel hLsel hh hcard hsing hcomp

/-- (D8) **assembly of `avoidCore_one`** (uniform form), from (A2d) `oneSlot_main`, the bound
`one_slot_sum_le` (from A2a–A2c) and the tolerances. -/
theorem avoidCoreU_one : AvoidCoreUpToU b C₀ κ C C₁ 1 := by
  intro hm2 hinj hb0 h8 a_star ha
  have hm : 1 ≤ m := by omega
  have hC₀ : 1 ≤ C₀ := by
    have h1 : (1 : ℝ) ≤ (Paper.bStar b : ℝ) := by exact_mod_cast one_le_bStar hm b hb0
    linarith
  obtain ⟨cst, hcst, hmain⟩ := oneSlot_main hm b hb0 C₀ hC₀
  obtain ⟨CR, hCR⟩ := one_slot_tolerances cst hcst C a_star ha
  refine ⟨1, le_rfl, CR, ?_⟩
  intro Cstar hCs V q K ξ ε hVne hVcard hq hK hξ0 hξ1 hε0 hε1 hεa
  obtain ⟨i, rfl⟩ : ∃ i, V = {i} :=
    Finset.card_eq_one.1 (le_antisymm hVcard (Finset.card_pos.2 hVne))
  obtain ⟨hR, hε⟩ := hCR Cstar q K ξ ε _ hCs hq hK hξ0 hξ1 hε0 hε1 hεa rfl
  refine ⟨oneR0 cst _ ε, one_le_oneR0 _ _ _, hR, ?_⟩
  intro X hX
  refine ⟨oneM cst _ ε, one_le_oneM _ _ _, oneM_le_oneR0 _ _ _, ?_⟩
  intro Lsel hLsel
  have hR0 : 0 < oneR0 cst (oneSlotPhi q K ((2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C)) ε := by
    linarith [one_le_oneR0 cst (oneSlotPhi q K ((2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C)) ε]
  have hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤
      1 / oneR0 cst (oneSlotPhi q K ((2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C)) ε :=
    fun I hI => (le_max_left _ _).trans (hX I hI)
  have h1 := hmain X i (oneM cst _ ε) (one_le_oneM _ _ _) _ (by positivity) hh Lsel hLsel
  have h2 := one_slot_sum_le_of_xi_pos X hm (by linarith) hq hK hξ0 i
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hε)

/-- (D8) the whole lemma `avoid` by induction on `|V|`, in the uniform form. -/
theorem avoid_of_oneSlot_and_stepU (b : Fin m → ℤ) (C₀ : ℝ) (κ C : ℕ) (C₁ : ℝ) :
    AvoidStatement b C₀ κ C C₁ := by
  apply avoidStatement_of_upToU
  have : ∀ n, 1 ≤ n → AvoidUpToU b C₀ κ C C₁ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact avoidUpToU_of_core 1 avoidCoreU_one
    | succ n hn ih => exact avoidUpToU_of_core (n + 1) (avoidCoreU_step n hn ih)
  by_cases hm : 1 ≤ m
  · exact this m hm
  · intro h2; omega

end MultilinearJumps

end
