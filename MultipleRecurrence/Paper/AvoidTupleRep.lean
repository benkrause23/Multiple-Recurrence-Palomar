module

public import MultipleRecurrence.Paper.AvoidTupleBase

/-! # Lemma `avoid`: the tuple bound at one representative length

For a representative length `U`, the sum over the block of the product mean is bounded by the
product mean of the tuple on the enlarged window at length `|B|`, up to the error
`h_{i,u_i} e_{τ'}`, `τ'` the tuple with slot `i` removed (slot removal and the complementary
deletion). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

theorem prod_split_slot {Ω : Fin m → Type} (h : (i : Fin m) → Ω i → ℤ → ℝ) (τ : LabelTuple Ω)
    (i : Fin m) (c : Fin m → ℤ) (hc : c i = 0) (y : ℤ) (n : ℕ) :
    ∏ j, (τ j).elim 1 (fun u => h j u (y + c j * n)) =
      (τ i).elim 1 (fun u => h i u y) *
        ∏ j, (Function.update τ i none j).elim 1 (fun u => h j u (y + c j * n)) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ
      (fun j => (τ j).elim 1 (fun u => h j u (y + c j * n))) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => (Function.update τ i none j).elim 1 (fun u => h j u (y + c j * n)))
      (Finset.mem_univ i)]
  simp only [Function.update_self, Option.elim_none, one_mul, hc, Int.zero_mul, add_zero]
  refine congrArg₂ (· * ·) rfl ?_
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem elim_nonneg {Ω : Fin m → Type} (h : (i : Fin m) → Ω i → ℤ → ℝ)
    (hh : ∀ i u y, 0 ≤ h i u y) (τ : LabelTuple Ω) (i : Fin m) (y : ℤ) :
    0 ≤ (τ i).elim 1 (fun u => h i u y) := by
  cases hi : τ i with
  | none => simp
  | some u => simpa using hh i u y

theorem abs_sub_le_two (b : Fin m → ℤ) (i j : Fin m) :
    |b j - b i| ≤ 2 * (Paper.bStar b : ℤ) := by
  have h1 := AvoidSlot.abs_b_le (b := b) i
  have h2 := AvoidSlot.abs_b_le (b := b) j
  calc |b j - b i| ≤ |b j| + |b i| := abs_sub _ _
    _ ≤ _ := by linarith

/-- the geometry of the window: points reached from `B0` by slopes `b_j - b_i` and lengths `≤ |B|`
lie in `B*`. -/
theorem window_mem (b : Fin m → ℤ) (B : Finset ℤ) (i j : Fin m) (y : ℤ) (n : ℕ)
    (hy : y ∈ enlarge B (Paper.bStar b * B.card)) (hn : n ≤ B.card) :
    y + (b j - b i) * n ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card) := by
  obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.1 hy
  rw [Finset.mem_Icc] at hxy
  refine Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_Icc.2 ?_⟩
  have h1 := abs_sub_le_two b i j
  have hbn : |(b j - b i) * (n : ℤ)| ≤ 2 * (Paper.bStar b : ℤ) * B.card := by
    rw [abs_mul, Nat.abs_cast]
    have : (n : ℤ) ≤ B.card := by exact_mod_cast hn
    exact mul_le_mul h1 this (Nat.cast_nonneg _) (by positivity)
  have h3 := abs_le.1 hbn
  push_cast at hxy ⊢
  constructor <;> nlinarith [h3.1, h3.2, hxy.1, hxy.2, (Nat.cast_nonneg B.card : (0 : ℤ) ≤ B.card),
    (Nat.cast_nonneg (Paper.bStar b) : (0 : ℤ) ≤ Paper.bStar b),
    mul_nonneg (Nat.cast_nonneg (Paper.bStar b) : (0 : ℤ) ≤ Paper.bStar b)
      (Nat.cast_nonneg B.card : (0 : ℤ) ≤ B.card)]

set_option linter.unusedFintypeInType false in
/-- the bound for one representative length. -/
theorem rep_bound (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L) (τ : LabelTuple X.S.Ω) (i : Fin m) (U : ℕ)
    (hU1 : 1 ≤ U) (hUS : U ≤ B.card) (a₀ : Fin X.L.length)
    (ha₀ : subdivisionHost X.A X.L M₀ X.L[a₀] = B) (hLU : X.L[a₀].len ≤ U)
    (hnm : ¬ X.Marked M₀ a₀ (Function.update τ i none)) :
    ∑ y ∈ B, labelProduct X.S.h b τ U y ≤
      (B.card : ℝ)⁻¹ * ∑ y ∈ enlarge B (Paper.bStar b * B.card), ∑ n ∈ Finset.Icc 1 B.card,
          ∏ j, (τ j).elim 1 (fun u => X.S.h j u (y + (b j - b i) * n)) +
        ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card),
          (τ i).elim 1 (fun u => X.S.h i u y) * X.errTuple (Function.update τ i none) y := by
  classical
  have hh : ∀ i u y, 0 ≤ X.S.h i u y := fun i u y => X.h_nonneg i u y
  set τ' : LabelTuple X.S.Ω := Function.update τ i none with hτ'
  set c : Fin m → ℤ := fun j => b j - b i with hc
  set B0 := enlarge B (Paper.bStar b * B.card) with hB0
  set Bs := enlarge B ((4 + 4 * Paper.bStar b) * B.card) with hBs
  have hS1 : 1 ≤ B.card := hU1.trans hUS
  have hlogS : Nat.log 2 B.card ≤ X.e := by
    have h1 : Nat.log 2 B.card ≤ Nat.log 2 (2 ^ X.e) :=
      Nat.log_mono_right (card_host_le X B hB)
    rwa [Nat.log_pow (by norm_num)] at h1
  have hnn : ∀ y, 0 ≤ (τ i).elim 1 (fun u => X.S.h i u y) := fun y => elim_nonneg X.S.h hh τ i y
  have herr : ∀ y, 0 ≤ X.errTuple τ' y := fun y =>
    Finset.sum_nonneg fun k _ => AvoidLoss.scaleOsc_nonneg X.S.h _ _ τ' k y
  have hlp : ∀ N y, 0 ≤ labelProduct X.S.h c τ' N y := fun N y =>
    labelProduct_nonneg' X.S.h hh c τ' N y
  -- (a) slot removal
  have h1 := slot_removal X.S.h hh b τ i B U hU1
  -- (b) pointwise comparison of `U` and `|B|`
  have hpt : ∀ y, labelProduct X.S.h c τ' U y ≤ labelProduct X.S.h c τ' B.card y +
      X.errTuple τ' y := by
    intro y
    have hdiff := labelProduct_diff_le X.S.h (slopeLists b) c (sub_mem_slopeLists b i) τ' X.e U
      B.card hU1 hUS (card_host_le X B hB) y
    have hsub : Finset.Icc (Nat.log 2 U) (Nat.log 2 B.card) ⊆
        Finset.range (X.e + 1) \ X.J τ' := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_sdiff, Finset.mem_range]
      refine ⟨by omega, fun hkJ => hnm ?_⟩
      refine ⟨k, Finset.mem_inter.2 ⟨hkJ, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩⟩
      · exact (Nat.log_mono_right hLU).trans hk.1
      · rw [ha₀]; exact hk.2
    have hsum : ∑ k ∈ Finset.Icc (Nat.log 2 U) (Nat.log 2 B.card),
        scaleOsc (slopeLists b) X.S.h (2 ^ X.e) τ' k y ≤ X.errTuple τ' y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        AvoidLoss.scaleOsc_nonneg X.S.h _ _ τ' k y
    have := (abs_le.1 (hdiff.trans hsum)).2
    linarith
  -- (c) the windows
  have hwin : enlarge B ((b i).natAbs * U) ⊆ B0 := by
    refine enlarge_mono B ?_
    exact Nat.mul_le_mul (Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i)) hUS
  have hB0s : B0 ⊆ Bs := enlarge_mono B (Nat.mul_le_mul (by omega) le_rfl)
  have hid : ∀ y, (τ i).elim 1 (fun u => X.S.h i u y) * labelProduct X.S.h c τ' B.card y =
      (B.card : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 B.card,
        ∏ j, (τ j).elim 1 (fun u => X.S.h j u (y + (b j - b i) * n)) := by
    intro y
    unfold labelProduct
    have : ∀ n : ℕ, ∏ j, (τ j).elim 1 (fun u => X.S.h j u (y + (b j - b i) * n)) =
        (τ i).elim 1 (fun u => X.S.h i u y) *
          ∏ j, (τ' j).elim 1 (fun u => X.S.h j u (y + c j * n)) := fun n =>
      prod_split_slot X.S.h τ i c (by simp [hc]) y n
    simp only [this, ← Finset.mul_sum]
    ring
  calc ∑ y ∈ B, labelProduct X.S.h b τ U y
      ≤ ∑ y ∈ enlarge B ((b i).natAbs * U), (τ i).elim 1 (fun u => X.S.h i u y) *
          labelProduct X.S.h c τ' U y := h1
    _ ≤ ∑ y ∈ B0, (τ i).elim 1 (fun u => X.S.h i u y) * labelProduct X.S.h c τ' U y :=
        Finset.sum_le_sum_of_subset_of_nonneg hwin fun y _ _ => mul_nonneg (hnn y) (hlp U y)
    _ ≤ ∑ y ∈ B0, (τ i).elim 1 (fun u => X.S.h i u y) *
          (labelProduct X.S.h c τ' B.card y + X.errTuple τ' y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hnn y)
    _ = ∑ y ∈ B0, (τ i).elim 1 (fun u => X.S.h i u y) * labelProduct X.S.h c τ' B.card y +
          ∑ y ∈ B0, (τ i).elim 1 (fun u => X.S.h i u y) * X.errTuple τ' y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [Finset.mul_sum]
          refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
          rw [hid y]
        · exact Finset.sum_le_sum_of_subset_of_nonneg hB0s fun y _ _ =>
            mul_nonneg (hnn y) (herr y)

end AvoidTuple

end MultilinearJumps

end
