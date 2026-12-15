module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidGlue
public import MultipleRecurrence.Paper.AvoidSlotMain
public import MultipleRecurrence.Paper.AvoidLossBasic
public import MultipleRecurrence.Paper.AvoidLossTuple
public import MultipleRecurrence.Paper.RecordMass

/-! # Lemma `avoid`: the record measure `σ` and its Hölder bounds

The finite measure `σ` on the pairs `(a, n)` of an `AvoidCtx`, the slot heights `H_i(y_i)`, the
`L^{2m}(σ)` bound of every slot from `reads`, and the mixed Hölder bound
`∫ ∏_{V'} H_j ∏_{V ∖ V'} H_j² dσ ≤ r^{2|V|}`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidLoss

section

variable (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ)

/-- The index set `{(a, n) : 1 ≤ n ≤ L_a}`. -/
abbrev Idx (Lsel : Fin X.L.length → ℕ) : Finset (Σ _ : Fin X.L.length, ℕ) :=
  Finset.univ.sigma fun a => Finset.Icc 1 (Lsel a)

/-- The weight `σ(a, n) = w_a / (H L_a)`. -/
noncomputable def sg (Lsel : Fin X.L.length → ℕ) (p : Σ _ : Fin X.L.length, ℕ) : ℝ :=
  X.L[p.1].weight / (X.A.card * Lsel p.1)

/-- The slot height `H_i(y_i) = ∑_u h_{i,u}(x_a + b_i n)`. -/
noncomputable def Hh (i : Fin m) (p : Σ _ : Fin X.L.length, ℕ) : ℝ :=
  ∑ u, X.S.h i u (X.L[p.1].center + b i * p.2)

theorem sg_nonneg (Lsel : Fin X.L.length → ℕ) (p : Σ _ : Fin X.L.length, ℕ) :
    0 ≤ sg X Lsel p :=
  AvoidGlue.coeff_nonneg X p.1 (Lsel p.1)

theorem Hh_nonneg (i : Fin m) (p : Σ _ : Fin X.L.length, ℕ) : 0 ≤ Hh X i p :=
  Finset.sum_nonneg fun u _ => X.h_nonneg i u _

theorem site_fin : ∀ y ∈ X.A,
    ∑ a ∈ Finset.univ.filter (fun a : Fin X.L.length => X.L[a].center = y), X.L[a].weight ≤ 1 := by
  intro y hy
  have h := X.hsite y hy
  rw [AvoidTrunc.list_sum_filter] at h
  calc ∑ a ∈ Finset.univ.filter (fun a : Fin X.L.length => X.L[a].center = y), X.L[a].weight
      = ∑ a : Fin X.L.length, (fun e : Paper.Entry =>
          if decide (e.center = y) = true then e.weight else 0) X.L[a] := by
        rw [Finset.sum_filter]; simp
    _ = _ := AvoidSlot.sum_fin_getElem X.L (fun e : Paper.Entry =>
          if decide (e.center = y) = true then e.weight else 0)
    _ ≤ 1 := h

theorem weight_pos (a : Fin X.L.length) : 0 < X.L[a].weight :=
  (X.hL _ (X.mem_L a)).2.2.2

theorem isDyadicIn_self : Paper.IsDyadicIn X.A X.A :=
  (Subdivision.mem_dyadicGrid.1 (Subdivision.root_mem_dyadicGrid X.isDyadicRoot)).2

theorem center_mem_A (a : Fin X.L.length) : X.L[a].center ∈ X.A := (X.hL _ (X.mem_L a)).1

theorem sample_mem (Lsel : Fin X.L.length → ℕ) (hLs : ∀ a, Lsel a ≤ X.A.card)
    (a : Fin X.L.length) (i : Fin m) (n : ℕ) (hn : n ∈ Finset.Icc 1 (Lsel a)) :
    X.L[a].center + b i * n ∈ plusInterval b X.s X.e := by
  have hcA : X.L[a].center ∈ Finset.Icc X.s (X.s + 2 ^ X.e - 1) := center_mem_A X a
  rw [Finset.mem_Icc] at hcA
  have hn' : (n : ℤ) ≤ 2 ^ X.e := by
    have h3 : (n : ℤ) ≤ (X.A.card : ℤ) := by
      exact_mod_cast (Finset.mem_Icc.1 hn).2.trans (hLs a)
    rwa [AvoidSlot.card_A X] at h3
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg _
  have hb := AvoidSlot.abs_b_le (b := b) i
  have hP : (0 : ℤ) ≤ 2 ^ X.e := by positivity
  have hbn : |b i * (n : ℤ)| ≤ (Paper.bStar b : ℤ) * 2 ^ X.e := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul hb hn' hn0 (by positivity)
  have hbs0 : (0 : ℤ) ≤ (Paper.bStar b : ℤ) * 2 ^ X.e := by positivity
  rw [abs_le] at hbn
  simp only [plusInterval, Finset.mem_Icc]
  constructor <;> nlinarith

theorem Hh_eq (Lsel : Fin X.L.length → ℕ) (hLs : ∀ a, Lsel a ≤ X.A.card) (i : Fin m)
    (p : Σ _ : Fin X.L.length, ℕ) (hp : p ∈ Idx X Lsel) :
    (if X.L[p.1].center + b i * p.2 ∈ X.A then ∑ u, X.S.h i u (X.L[p.1].center + b i * p.2)
      else 0) = Hh X i p := by
  have hp' := Finset.mem_sigma.1 hp
  split_ifs with h
  · rfl
  · unfold Hh
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    exact X.hsupp i u _ (sample_mem X Lsel hLs p.1 i p.2 hp'.2) h

theorem hK_form (i : Fin m) :
    (∑ B ∈ Finset.univ.image (fun _ : Fin X.L.length => X.A),
        ∑ y ∈ B, (X.A.card : ℝ)⁻¹ * |∑ u, X.S.h i u y| ^ (100 * (m : ℝ))) ^ (1 / (100 * (m : ℝ))) ≤
      K := by
  have hK := X.hK i
  unfold avgNorm at hK
  refine le_trans ?_ hK
  refine Real.rpow_le_rpow ?_ ?_ (by positivity)
  · exact Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun y _ => by positivity
  · have hsub : (∑ B ∈ Finset.univ.image (fun _ : Fin X.L.length => X.A),
        ∑ y ∈ B, (X.A.card : ℝ)⁻¹ * |∑ u, X.S.h i u y| ^ (100 * (m : ℝ))) ≤
        ∑ B ∈ ({X.A} : Finset (Finset ℤ)),
          ∑ y ∈ B, (X.A.card : ℝ)⁻¹ * |∑ u, X.S.h i u y| ^ (100 * (m : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun B _ _ =>
        (Finset.sum_nonneg fun y _ => by positivity)
      intro B hB
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hB
      exact Finset.mem_singleton_self _
    refine hsub.trans (le_of_eq ?_)
    rw [Finset.sum_singleton, Finset.mul_sum]

theorem readsConst_nonneg (s t : ℝ) (ht : 0 < t) (hts : t < s) :
    0 ≤ readsConst (Paper.bStar b) s t := by
  unfold readsConst maximalConst
  have h1 : 0 ≤ s / t - 1 := by
    rw [sub_nonneg, le_div_iff₀ ht]; linarith
  have h2 : 0 ≤ s / t := by
    have : 0 < s := ht.trans hts
    positivity
  positivity

include X in
theorem K_nonneg (i : Fin m) : 0 ≤ K := by
  have hK := X.hK i
  unfold avgNorm at hK
  exact le_trans (Real.rpow_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => by positivity)) _) hK

theorem one_le_readsK : 1 ≤ readsK b K := le_max_left _ _

/-- the `L^{2m}(σ)` bound of every slot -/
theorem hnorm (Lsel : Fin X.L.length → ℕ) (hpos : ∀ a, 0 < Lsel a)
    (hLs : ∀ a, Lsel a ≤ X.A.card) (i : Fin m) :
    (∑ p ∈ Idx X Lsel, sg X Lsel p * Hh X i p ^ (2 * (m : ℝ))) ^ (1 / (2 * (m : ℝ))) ≤
      readsK b K := by
  have hm : 0 < m := Fin.pos i
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have key := RecordMass.norm_le b {i} X.A X.isDyadicRoot (fun a => X.L[a].center)
    (fun a => center_mem_A X a) (fun a => X.L[a].weight) (fun a => weight_pos X a)
    (site_fin X) (fun _ => X.A) (fun a => ⟨isDyadicIn_self X, center_mem_A X a⟩)
    (fun i _ y => ∑ u, X.S.h i u y)
    (fun i _ y => Finset.sum_nonneg fun u _ => X.h_nonneg i u y) Lsel hpos
    (s := 100 * (m : ℝ)) (t := 2 * (m : ℝ)) (by linarith) (by linarith)
    (K := K) (fun i' _ => hK_form X i')
    (fun i a n => if X.L[a].center + b i * n ∈ X.A then ∑ u, X.S.h i u (X.L[a].center + b i * n)
      else 0) (fun _ _ _ => rfl) i (Finset.mem_singleton_self i)
  have hsum : ∑ p ∈ Idx X Lsel, sg X Lsel p * Hh X i p ^ (2 * (m : ℝ)) =
      ∑ p ∈ Finset.univ.sigma (fun a : Fin X.L.length => Finset.Icc 1 (Lsel a)),
        X.L[p.1].weight / (X.A.card * Lsel p.1) *
          (if X.L[p.1].center + b i * p.2 ∈ X.A then
            ∑ u, X.S.h i u (X.L[p.1].center + b i * p.2) else 0) ^ (2 * (m : ℝ)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Hh_eq X Lsel hLs i p hp]
    rfl
  rw [hsum]
  refine key.trans ?_
  unfold readsK
  exact le_max_right _ _

theorem sg_mass (Lsel : Fin X.L.length → ℕ) (hpos : ∀ a, 0 < Lsel a) :
    ∑ p ∈ Idx X Lsel, sg X Lsel p ≤ 1 :=
  RecordMass.mass_le X.A X.isDyadicRoot (fun a => X.L[a].center) (fun a => center_mem_A X a)
    (fun a => X.L[a].weight) (site_fin X) Lsel hpos

theorem rpow_sq_aux (S : ℝ) (hS : 0 ≤ S) (hmR : (0 : ℝ) < m) :
    S ^ (1 / (m : ℝ)) = (S ^ (1 / (2 * (m : ℝ)))) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  congr 1
  push_cast
  field_simp

/-- mixed Hölder: `∫ ∏_{V'} H_j ∏_{V ∖ V'} H_j² dσ ≤ r^{2|V|}`. -/
theorem mixed_holder (Lsel : Fin X.L.length → ℕ) (hpos : ∀ a, 0 < Lsel a)
    (hLs : ∀ a, Lsel a ≤ X.A.card) (V V' : Finset (Fin m)) (hV' : V' ⊆ V) :
    ∑ p ∈ Idx X Lsel, sg X Lsel p * ((∏ i ∈ V', Hh X i p) * ∏ i ∈ V \ V', Hh X i p ^ 2) ≤
      readsK b K ^ (2 * V.card) := by
  set r := readsK b K with hr
  have hr1 : 1 ≤ r := one_le_readsK
  have hσ := sg_nonneg X Lsel
  have hmass := sg_mass X Lsel hpos
  rcases V.eq_empty_or_nonempty with rfl | hV
  · have : V' = ∅ := Finset.subset_empty.1 hV'
    subst this
    simpa using hmass
  · obtain ⟨i0, hi0⟩ := hV
    have hm : 0 < m := Fin.pos i0
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hVm : (V.card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_univ V).trans (by simp)
    set f : Fin m → (Σ _ : Fin X.L.length, ℕ) → ℝ :=
      fun i p => if i ∈ V' then Hh X i p else Hh X i p ^ 2 with hfdef
    have hf : ∀ i p, 0 ≤ f i p := fun i p => by
      have := Hh_nonneg X i p
      simp only [hfdef]; split_ifs <;> positivity
    have h := RecordMass.holder (Idx X Lsel) (sg X Lsel) hσ hmass V f hf hVm
    have hprod : ∀ p, ∏ i ∈ V, f i p = (∏ i ∈ V', Hh X i p) * ∏ i ∈ V \ V', Hh X i p ^ 2 := by
      intro p
      rw [← Finset.prod_sdiff hV', mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [hfdef, hi]
      · exact Finset.prod_congr rfl fun i hi => by simp [hfdef, (Finset.mem_sdiff.1 hi).2]
    simp only [hprod] at h
    refine h.trans ?_
    have hfac : ∀ i ∈ V, (∑ p ∈ Idx X Lsel, sg X Lsel p * f i p ^ (m : ℝ)) ^ (1 / (m : ℝ)) ≤
        r ^ 2 := by
      intro i _
      have hn := hnorm X Lsel hpos hLs i
      have hr2 : r ≤ r ^ 2 := le_self_pow₀ hr1 two_ne_zero
      by_cases hi : i ∈ V'
      · have e : ∀ p, f i p = Hh X i p := fun p => by simp [hfdef, hi]
        simp only [e]
        refine le_trans ?_ (hn.trans hr2)
        exact RecordMass.lp_mono (Idx X Lsel) (sg X Lsel) hσ hmass (Hh X i)
          (Hh_nonneg X i) hmR (by linarith)
      · have e : ∀ p, f i p ^ (m : ℝ) = Hh X i p ^ (2 * (m : ℝ)) := fun p => by
          simp only [hfdef, hi, ↓reduceIte]
          rw [← Real.rpow_natCast (Hh X i p) 2, ← Real.rpow_mul (Hh_nonneg X i p)]
          norm_num
        simp only [e]
        have hS0 : 0 ≤ ∑ p ∈ Idx X Lsel, sg X Lsel p * Hh X i p ^ (2 * (m : ℝ)) :=
          Finset.sum_nonneg fun p _ => mul_nonneg (hσ p) (Real.rpow_nonneg (Hh_nonneg X i p) _)
        rw [rpow_sq_aux _ hS0 hmR]
        exact pow_le_pow_left₀ (Real.rpow_nonneg hS0 _) hn 2
    calc ∏ i ∈ V, (∑ p ∈ Idx X Lsel, sg X Lsel p * f i p ^ (m : ℝ)) ^ (1 / (m : ℝ))
        ≤ ∏ i ∈ V, r ^ 2 := Finset.prod_le_prod₀
          (fun i _ => Real.rpow_nonneg (Finset.sum_nonneg fun p _ =>
            mul_nonneg (hσ p) (Real.rpow_nonneg (hf i p) _)) _) hfac
      _ = r ^ (2 * V.card) := by rw [Finset.prod_const, ← pow_mul]

end

end AvoidLoss

end MultilinearJumps

end
