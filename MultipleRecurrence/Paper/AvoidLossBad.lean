module

public import Mathlib.Analysis.MeanInequalitiesPow
public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidSlotMain
public import MultipleRecurrence.Paper.AvoidLossBasic
public import MultipleRecurrence.Paper.AvoidLossSetup
public import MultipleRecurrence.Paper.AvoidLossWeak

/-! # Lemma `avoid`: the error mean and the bad blocks (A5)

The mean of `E_*` over `A⁺` (`Estar_mean_le`), the size of a union of bad dyadic blocks by the
weak `(1,1)` bound (`bad_union_card`), and the resulting bound `bad_fraction_le` for the fraction
of the root covered by the bad blocks. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidLoss

theorem enlarge_Icc (lo hi : ℤ) (hle : lo ≤ hi) (c : ℕ) :
    enlarge (Finset.Icc lo hi) c = Finset.Icc (lo - c) (hi + c) := by
  ext y
  simp only [enlarge, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, h1, h2⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨max lo (min y hi), ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

theorem block_star (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (B : Finset ℤ)
    (hB : B ∈ dyadicGrid X.A) :
    ∃ a b' : ℤ, B ⊆ Finset.Icc a b' ∧
      enlarge B ((4 + 4 * Paper.bStar b) * B.card) = Finset.Icc a b' ∧
      ((Finset.Icc a b').card : ℝ) = (9 + 8 * (Paper.bStar b : ℝ)) * B.card ∧
      Finset.Icc a b' ⊆ plusInterval b X.s X.e := by
  obtain ⟨hBA, s, K', k, j, hA, hk, hj, hBe⟩ := Subdivision.mem_dyadicGrid.1 hB
  set lo : ℤ := s + j * 2 ^ k with hlo
  set hi : ℤ := s + (j + 1) * 2 ^ k - 1 with hhi
  have h2k : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hdiff : hi - lo = 2 ^ k - 1 := by rw [hlo, hhi]; ring
  have hle : lo ≤ hi := by linarith
  have hloB : lo ∈ B := by rw [hBe]; exact Finset.mem_Icc.2 ⟨le_rfl, hle⟩
  have hhiB : hi ∈ B := by rw [hBe]; exact Finset.mem_Icc.2 ⟨hle, le_rfl⟩
  have hlA : lo ∈ X.A := hBA hloB
  have hhA : hi ∈ X.A := hBA hhiB
  simp only [AvoidCtx.A, Finset.mem_Icc] at hlA hhA
  set n : ℕ := B.card with hn
  have hnZ : (n : ℤ) = hi - lo + 1 := by
    rw [hn, hBe, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  have hnle : (n : ℤ) ≤ 2 ^ X.e := by omega
  set bs : ℕ := Paper.bStar b with hbs
  set c : ℕ := (4 + 4 * bs) * n with hc
  have hcZ : (c : ℤ) = (4 + 4 * bs) * n := by rw [hc]; push_cast; ring
  have hcle : (c : ℤ) ≤ (4 + 4 * bs) * 2 ^ X.e := by
    rw [hcZ]
    exact mul_le_mul_of_nonneg_left hnle (by positivity)
  have hP : (0 : ℤ) ≤ 2 ^ X.e := by positivity
  have hbsP : (0 : ℤ) ≤ bs * 2 ^ X.e := by positivity
  refine ⟨lo - c, hi + c, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hBe] at hy
    simp only [Finset.mem_Icc] at hy ⊢
    have : (0 : ℤ) ≤ c := by positivity
    omega
  · rw [hBe, enlarge_Icc lo hi hle c]
  · have hc0 : (0 : ℤ) ≤ c := by positivity
    have hcardZ : ((Finset.Icc (lo - c) (hi + c)).card : ℤ) = (9 + 8 * bs) * n := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega), hcZ]
      linear_combination (-1 : ℤ) * hnZ
    have : (((Finset.Icc (lo - c) (hi + c)).card : ℤ) : ℝ) = (((9 + 8 * bs) * n : ℤ) : ℝ) := by
      rw [hcardZ]
    push_cast at this
    exact this
  · intro y hy
    simp only [plusInterval, Finset.mem_Icc] at hy ⊢
    constructor <;> nlinarith

end AvoidLoss

open Classical in
/-- (A5.1) mean of `E_*` over `A⁺`, from `MarksSmall`. -/
theorem AvoidCtx.Estar_mean_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hC₁ : 0 ≤ C₁) :
    ((2 ^ X.e : ℕ) : ℝ)⁻¹ * ∑ y ∈ plusInterval b X.s X.e, X.Estar y ≤
      (Real.exp q + 1) ^ m * C₁ * Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2)) := by
  obtain ⟨⟨Jstar, -, hsmall⟩, -⟩ := X.marks
  unfold AvoidCtx.Estar
  rw [Finset.sum_comm, Finset.mul_sum]
  have hτ : ∀ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∃ i, (τ i).isSome),
      ((2 ^ X.e : ℕ) : ℝ)⁻¹ * ∑ y ∈ plusInterval b X.s X.e, X.errTuple τ y ≤
        C₁ * Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2)) := fun τ hτ =>
    (hsmall τ (Finset.mem_filter.1 hτ).2).2
  refine (Finset.sum_le_sum hτ).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∃ i, (τ i).isSome)).card : ℝ) ≤
      (Real.exp q + 1) ^ m := by
    have h1 : (Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∃ i, (τ i).isSome)).card ≤
        Fintype.card (LabelTuple X.S.Ω) := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_le _ _
    have h2 : (Fintype.card (LabelTuple X.S.Ω) : ℝ) =
        ∏ i, ((Fintype.card (X.S.Ω i) : ℝ) + 1) := by
      rw [Fintype.card_pi]
      push_cast
      simp [Fintype.card_option]
    calc ((Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∃ i, (τ i).isSome)).card : ℝ)
        ≤ (Fintype.card (LabelTuple X.S.Ω) : ℝ) := by exact_mod_cast h1
      _ = ∏ i, ((Fintype.card (X.S.Ω i) : ℝ) + 1) := h2
      _ ≤ ∏ _i : Fin m, (Real.exp q + 1) := Finset.prod_le_prod₀
          (fun i _ => by positivity) (fun i _ => by linarith [X.S.card_le i])
      _ = (Real.exp q + 1) ^ m := by simp
  have hE : 0 ≤ C₁ * Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2)) := by positivity
  calc _ ≤ (Real.exp q + 1) ^ m * (C₁ * Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2))) :=
        mul_le_mul_of_nonneg_right hcard hE
    _ = _ := by ring

open Classical in
theorem bad_union_card (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (A₁ Λ : ℝ) (hA₁ : 0 < A₁)
    (𝓑 : Finset (Finset ℤ)) (h𝓑 : ∀ B ∈ 𝓑, B ∈ dyadicGrid X.A ∧ X.BadBlock A₁ Λ B) :
    (((𝓑.biUnion id).card : ℕ) : ℝ) ≤ 3 * (9 + 8 * Paper.bStar b) *
      (∑ j, (∑ y ∈ plusInterval b X.s X.e, (∑ u, X.S.h j u y) ^ (4 * m)) / A₁ ^ (4 * m) +
        Real.exp (Λ / 2) * ∑ y ∈ plusInterval b X.s X.e, X.Estar y) := by
  set cb : ℝ := 9 + 8 * (Paper.bStar b : ℝ) with hcb
  have hcb0 : 0 < cb := by positivity
  set P := plusInterval b X.s X.e with hP
  have hA4 : 0 < A₁ ^ (4 * m) := by positivity
  have hHnn : ∀ j y, 0 ≤ (∑ u, X.S.h j u y) ^ (4 * m) := fun j y =>
    pow_nonneg (Finset.sum_nonneg fun u _ => X.h_nonneg j u y) _
  set gj : Fin m → ℤ → ℝ := fun j y => if y ∈ P then (∑ u, X.S.h j u y) ^ (4 * m) else 0 with hgj
  set gE : ℤ → ℝ := fun y => if y ∈ P then X.Estar y else 0 with hgE
  set Tj : Fin m → Finset ℤ := fun j => (𝓑.biUnion id).filter fun x =>
    ∃ B ∈ 𝓑, x ∈ B ∧ A₁ ^ (4 * m) < (B.card : ℝ)⁻¹ *
      ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), (∑ u, X.S.h j u y) ^ (4 * m) with hTj
  set TE : Finset ℤ := (𝓑.biUnion id).filter fun x =>
    ∃ B ∈ 𝓑, x ∈ B ∧ Real.exp (-Λ / 2) < (B.card : ℝ)⁻¹ *
      ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y with hTE
  have hcover : 𝓑.biUnion id ⊆ Finset.univ.biUnion Tj ∪ TE := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hx
    rw [id] at hxB
    rcases (h𝓑 B hB).2 with ⟨j, hj⟩ | hE
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2
        ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨hx, B, hB, hxB, hj⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, B, hB, hxB, hE⟩)
  have hcard : (((𝓑.biUnion id).card : ℕ) : ℝ) ≤ ∑ j, ((Tj j).card : ℝ) + (TE.card : ℝ) := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin m))) (t := Tj))
    have h3 : (𝓑.biUnion id).card ≤ ∑ j, (Tj j).card + TE.card := by
      have := Nat.add_le_add_right h2 TE.card
      exact h1.trans this
    exact_mod_cast h3
  have hTjb : ∀ j, ((Tj j).card : ℝ) ≤
      3 * cb * ((∑ y ∈ P, (∑ u, X.S.h j u y) ^ (4 * m)) / A₁ ^ (4 * m)) := by
    intro j
    have hlam : 0 < A₁ ^ (4 * m) / cb := by positivity
    have hw := AvoidLoss.weak_card (gj j) P
      (fun y => by simp only [hgj]; split_ifs
                   · exact hHnn j y
                   · exact le_rfl)
      (fun y hy => by simp [hgj, hy]) _ hlam (Tj j) ?_
    · refine hw.trans (le_of_eq ?_)
      have e : ∑ y ∈ P, gj j y = ∑ y ∈ P, (∑ u, X.S.h j u y) ^ (4 * m) :=
        Finset.sum_congr rfl fun y hy => by simp [hgj, hy]
      rw [e]
      field_simp
    · intro x hx
      obtain ⟨-, B, hB, hxB, hcond⟩ := Finset.mem_filter.1 hx
      obtain ⟨a, b', hBsub, henl, hcardR, hPsub⟩ := AvoidLoss.block_star X B (h𝓑 B hB).1
      have hBpos : (0 : ℝ) < B.card := by
        exact_mod_cast Subdivision.card_pos_of_isDyadicIn (Subdivision.mem_dyadicGrid.1
          (h𝓑 B hB).1).2
      have hxI := Finset.mem_Icc.1 (hBsub hxB)
      refine ⟨a, b', hxI.1, hxI.2, ?_⟩
      have e : ∑ y ∈ Finset.Icc a b', gj j y = ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card),
          (∑ u, X.S.h j u y) ^ (4 * m) := by
        rw [henl]
        exact Finset.sum_congr rfl fun y hy => by
          have hyP : y ∈ P := hPsub hy
          simp [hgj, hyP]
      rw [e, hcardR]
      have h1 : A₁ ^ (4 * m) * B.card < ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card),
          (∑ u, X.S.h j u y) ^ (4 * m) := by
        rwa [inv_mul_eq_div, lt_div_iff₀ hBpos] at hcond
      calc A₁ ^ (4 * m) / cb * (cb * B.card) = A₁ ^ (4 * m) * B.card := by field_simp
        _ < _ := h1
  have hTEb : (TE.card : ℝ) ≤ 3 * cb * (Real.exp (Λ / 2) * ∑ y ∈ P, X.Estar y) := by
    have hlam : 0 < Real.exp (-Λ / 2) / cb := by positivity
    have hw := AvoidLoss.weak_card gE P
      (fun y => by simp only [hgE]; split_ifs
                   · exact X.Estar_nonneg y
                   · exact le_rfl)
      (fun y hy => by simp [hgE, hy]) _ hlam TE ?_
    · refine hw.trans (le_of_eq ?_)
      have e : ∑ y ∈ P, gE y = ∑ y ∈ P, X.Estar y :=
        Finset.sum_congr rfl fun y hy => by simp [hgE, hy]
      rw [e]
      have : Real.exp (-Λ / 2) = (Real.exp (Λ / 2))⁻¹ := by rw [neg_div, Real.exp_neg]
      rw [this]
      field_simp
    · intro x hx
      obtain ⟨-, B, hB, hxB, hcond⟩ := Finset.mem_filter.1 hx
      obtain ⟨a, b', hBsub, henl, hcardR, hPsub⟩ := AvoidLoss.block_star X B (h𝓑 B hB).1
      have hBpos : (0 : ℝ) < B.card := by
        exact_mod_cast Subdivision.card_pos_of_isDyadicIn (Subdivision.mem_dyadicGrid.1
          (h𝓑 B hB).1).2
      have hxI := Finset.mem_Icc.1 (hBsub hxB)
      refine ⟨a, b', hxI.1, hxI.2, ?_⟩
      have e : ∑ y ∈ Finset.Icc a b', gE y =
          ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y := by
        rw [henl]
        exact Finset.sum_congr rfl fun y hy => by
          have hyP : y ∈ P := hPsub hy
          simp [hgE, hyP]
      rw [e, hcardR]
      have h1 : Real.exp (-Λ / 2) * B.card <
          ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y := by
        rwa [inv_mul_eq_div, lt_div_iff₀ hBpos] at hcond
      calc Real.exp (-Λ / 2) / cb * (cb * B.card) = Real.exp (-Λ / 2) * B.card := by
            field_simp
        _ < _ := h1
  calc _ ≤ ∑ j, ((Tj j).card : ℝ) + (TE.card : ℝ) := hcard
    _ ≤ ∑ j, 3 * cb * ((∑ y ∈ P, (∑ u, X.S.h j u y) ^ (4 * m)) / A₁ ^ (4 * m)) +
          3 * cb * (Real.exp (Λ / 2) * ∑ y ∈ P, X.Estar y) :=
        add_le_add (Finset.sum_le_sum fun j _ => hTjb j) hTEb
    _ = _ := by rw [← Finset.mul_sum]; ring

namespace AvoidLoss

theorem plus_sum_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hm : 1 ≤ m) (j : Fin m) :
    ∑ y ∈ plusInterval b X.s X.e, (∑ u, X.S.h j u y) ^ (4 * m) ≤ K ^ (4 * m) * X.A.card := by
  have hAP : X.A ⊆ plusInterval b X.s X.e := by
    intro y hy
    simp only [AvoidCtx.A, plusInterval, Finset.mem_Icc] at hy ⊢
    have h1 : (0 : ℤ) ≤ 2 ^ X.e := by positivity
    have h2 : (0 : ℤ) ≤ (Paper.bStar b : ℤ) * 2 ^ X.e := by positivity
    constructor <;> nlinarith
  have hsum : ∑ y ∈ plusInterval b X.s X.e, (∑ u, X.S.h j u y) ^ (4 * m) =
      ∑ y ∈ X.A, (∑ u, X.S.h j u y) ^ (4 * m) := by
    symm
    refine Finset.sum_subset hAP fun y hy hyA => ?_
    have : ∑ u, X.S.h j u y = 0 :=
      Finset.sum_eq_zero fun u _ => X.hsupp j u y hy hyA
    rw [this, zero_pow (by omega)]
  rw [hsum]
  have hcardpos : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hK0 : 0 ≤ K := AvoidLoss.K_nonneg X j
  have hKj := X.hK j
  unfold avgNorm at hKj
  set s : ℝ := 100 * (m : ℝ) with hs
  have hs0 : 0 < s := by positivity
  set Hf : ℤ → ℝ := fun y => ∑ u, X.S.h j u y with hHf
  have hHnn : ∀ y, 0 ≤ Hf y := fun y => Finset.sum_nonneg fun u _ => X.h_nonneg j u y
  -- the moment of order `100 m`
  have hmom : (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, Hf y ^ (100 * m) ≤ K ^ (100 * m) := by
    have hx0 : 0 ≤ (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, |Hf y| ^ s :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by positivity)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) hKj hs0.le
    rw [← Real.rpow_mul hx0, one_div, inv_mul_cancel₀ hs0.ne', Real.rpow_one] at h1
    have hsn : s = ((100 * m : ℕ) : ℝ) := by rw [hs]; push_cast; ring
    rw [hsn, Real.rpow_natCast] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [abs_of_nonneg (hHnn y), Real.rpow_natCast]
  have hpm := Real.pow_arith_mean_le_arith_mean_pow X.A (fun _ => (X.A.card : ℝ)⁻¹)
    (fun y => Hf y ^ (4 * m)) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcardpos.ne'])
    (fun y _ => pow_nonneg (hHnn y) _) 25
  have h25 : ∀ y, (Hf y ^ (4 * m)) ^ 25 = Hf y ^ (100 * m) := fun y => by
    rw [← pow_mul]; congr 1; ring
  simp only [h25, ← Finset.mul_sum] at hpm
  have hK25 : K ^ (100 * m) = (K ^ (4 * m)) ^ 25 := by rw [← pow_mul]; congr 1; ring
  have hle : ((X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A, Hf y ^ (4 * m)) ^ 25 ≤ (K ^ (4 * m)) ^ 25 :=
    hpm.trans (hmom.trans_eq hK25)
  have hle2 := le_of_pow_le_pow_left₀ (by norm_num) (pow_nonneg hK0 _) hle
  rw [inv_mul_eq_div, div_le_iff₀ hcardpos] at hle2
  exact hle2

end AvoidLoss

open Classical in
/-- (D8-G2) `bad_union_card` + the `4m`-th moment from `hK`, `hsupp` (power-mean) +
`Estar_mean_le` (applied with `max C₁ 0`; if `C₁ < 0` the context has no nonempty tuple and
`Estar = 0`). -/
theorem bad_fraction_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hm : 1 ≤ m) (A₁ : ℝ)
    (hA₁ : 0 < A₁) :
    ((X.badUnion A₁ (Cstar * (2 + q + K + ξ⁻¹) ^ 2)).card : ℝ) / X.A.card ≤
      badFracBound m (3 * (9 + 8 * (Paper.bStar b : ℝ))) K A₁ q (max C₁ 0)
        (Cstar * (2 + q + K + ξ⁻¹) ^ 2) := by
  set Λ : ℝ := Cstar * (2 + q + K + ξ⁻¹) ^ 2 with hΛ
  have hcardpos : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hA4 : 0 < A₁ ^ (4 * m) := by positivity
  -- the mean of `E_*`
  have hE : ∑ y ∈ plusInterval b X.s X.e, X.Estar y ≤
      ((Real.exp q + 1) ^ m * max C₁ 0 * Real.exp (-Λ)) * X.A.card := by
    have hAc : (X.A.card : ℝ) = ((2 ^ X.e : ℕ) : ℝ) := by
      have := AvoidSlot.card_A X
      have h2 : (X.A.card : ℤ) = ((2 ^ X.e : ℕ) : ℤ) := by rw [this]; push_cast; ring
      exact_mod_cast h2
    rw [hAc]
    have h2e : (0 : ℝ) < ((2 ^ X.e : ℕ) : ℝ) := by positivity
    by_cases hC : 0 ≤ C₁
    · have := AvoidCtx.Estar_mean_le X hC
      rw [max_eq_left hC]
      rw [inv_mul_eq_div, div_le_iff₀ h2e] at this
      exact this
    · push Not at hC
      have hz : ∀ y, X.Estar y = 0 := by
        intro y
        unfold AvoidCtx.Estar
        refine Finset.sum_eq_zero fun τ hτ => ?_
        exfalso
        obtain ⟨⟨Jstar, -, hsmall⟩, -⟩ := X.marks
        have h := (hsmall τ (Finset.mem_filter.1 hτ).2).2
        have h0 : 0 ≤ ((2 ^ X.e : ℕ) : ℝ)⁻¹ * ∑ y ∈ plusInterval b X.s X.e,
            ∑ k ∈ Finset.range (X.e + 1) \ X.J τ,
              scaleOsc (slopeLists b) X.S.h (2 ^ X.e) τ k y :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun k _ =>
            NNReal.coe_nonneg _)
        have : C₁ * Real.exp (-(Cstar * (2 + q + K + ξ⁻¹) ^ 2)) < 0 :=
          mul_neg_of_neg_of_pos hC (Real.exp_pos _)
        linarith
      simp only [hz, Finset.sum_const_zero]
      positivity
  unfold AvoidCtx.badUnion
  refine le_trans (div_le_div_of_nonneg_right (bad_union_card X A₁ Λ hA₁ _
    fun B hB => (Finset.mem_filter.1 hB).2) hcardpos.le) ?_
  rw [div_le_iff₀ hcardpos]
  unfold badFracBound
  set cb : ℝ := 3 * (9 + 8 * (Paper.bStar b : ℝ)) with hcb
  have hcb0 : 0 ≤ cb := by positivity
  have hS : ∀ j : Fin m, (∑ y ∈ plusInterval b X.s X.e, (∑ u, X.S.h j u y) ^ (4 * m)) /
      A₁ ^ (4 * m) ≤ (K / A₁) ^ (4 * m) * X.A.card := by
    intro j
    rw [div_le_iff₀ hA4, div_pow]
    calc _ ≤ K ^ (4 * m) * X.A.card := AvoidLoss.plus_sum_le X hm j
      _ = _ := by field_simp
  calc cb * (∑ j, (∑ y ∈ plusInterval b X.s X.e, (∑ u, X.S.h j u y) ^ (4 * m)) / A₁ ^ (4 * m) +
        Real.exp (Λ / 2) * ∑ y ∈ plusInterval b X.s X.e, X.Estar y)
      ≤ cb * (∑ _j : Fin m, (K / A₁) ^ (4 * m) * X.A.card +
        Real.exp (Λ / 2) * (((Real.exp q + 1) ^ m * max C₁ 0 * Real.exp (-Λ)) * X.A.card)) := by
        gcongr with j _
        exact hS j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end MultilinearJumps

end
