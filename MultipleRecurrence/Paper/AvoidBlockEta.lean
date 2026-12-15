module

public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidSlotMain
public import MultipleRecurrence.Paper.AvoidLossSetup
public import MultipleRecurrence.Paper.PathBound

/-! # Lemma `avoid`: the block mass `η_B` and the label error sum (A6.1, A6.3)

The site condition bounds the weight of the entries of a block (`site_block_le`); `η_B` has total
mass at most one (`etaB_sum_le`), atoms at most `(2 + log₂ C₀) h` (`etaB_atom_le`), and the error
terms of the one-label bound sum to at most `|B|⁻¹ ∑_B E_*` (`one_label_error_sum`). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidBlock

/-- Entries of the block `B`, weighted by a nonnegative function of the center, sum to at most
the sum of that function over `B` (site condition). -/
theorem site_block_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ) (B : Finset ℤ)
    (P : Fin X.L.length → Prop) [DecidablePred P] (f : ℤ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ P a then
      X.L[a].weight * f X.L[a].center else 0) ≤ ∑ y ∈ B, f y := by
  set g : Fin X.L.length → ℝ := fun a => if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ P a then
    X.L[a].weight * f X.L[a].center else 0 with hg
  have hg0 : ∀ a, 0 ≤ g a := fun a => by
    simp only [hg]
    split_ifs
    · exact mul_nonneg (AvoidLoss.weight_pos X a).le (hf _)
    · exact le_rfl
  by_cases hex : ∃ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B
  · obtain ⟨a₀, ha₀⟩ := hex
    have hBA : B ⊆ X.A := ha₀ ▸ X.host_subset M₀ a₀
    have hgB : ∀ a, g a ≠ 0 → X.L[a].center ∈ B := by
      intro a ha
      by_contra hc
      apply ha
      simp only [hg]
      split_ifs with h
      · exfalso; apply hc
        rw [← h.1]
        have := (subdivisionHost_spec b C₀ X.A X.isDyadicRoot X.L X.hL M₀ _ (X.mem_L a)).2.1
        exact this (X.center_mem_host a)
      · rfl
    calc ∑ a, g a = ∑ a : Fin X.L.length, ∑ y ∈ B, if X.L[a].center = y then g a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_ite_eq]
          by_cases h1 : X.L[a].center ∈ B
          · simp only [h1, ↓reduceIte]
          · have : g a = 0 := by
              by_contra h
              exact h1 (hgB a h)
            simp only [h1, ↓reduceIte, this]
      _ = ∑ y ∈ B, ∑ a : Fin X.L.length, if X.L[a].center = y then g a else 0 := Finset.sum_comm
      _ ≤ ∑ y ∈ B, f y := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hsite := AvoidLoss.site_fin X y (hBA hy)
          calc ∑ a : Fin X.L.length, (if X.L[a].center = y then g a else 0)
              ≤ ∑ a : Fin X.L.length, (if X.L[a].center = y then X.L[a].weight * f y else 0) := by
                refine Finset.sum_le_sum fun a _ => ?_
                split_ifs with h1
                · simp only [hg]
                  split_ifs
                  · rw [h1]
                  · exact mul_nonneg (AvoidLoss.weight_pos X a).le (hf y)
                · exact le_rfl
            _ = (∑ a ∈ Finset.univ.filter (fun a : Fin X.L.length => X.L[a].center = y),
                  X.L[a].weight) * f y := by
                rw [Finset.sum_mul, Finset.sum_filter]
            _ ≤ 1 * f y := mul_le_mul_of_nonneg_right hsite (hf y)
            _ = f y := one_mul _
  · push Not at hex
    have : ∀ a, g a = 0 := fun a => by
      simp only [hg]
      simp only [hex a, false_and, ↓reduceIte]
    simp only [this, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun y _ => hf y

end AvoidBlock

theorem etaB_sum_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ) (B : Finset ℤ)
    (hB : B ∈ dyadicGrid X.A) (t : Finset ℕ) : ∑ k ∈ t, X.etaB M₀ B k ≤ 1 := by
  have hBpos : (0 : ℝ) < B.card := by
    exact_mod_cast Subdivision.card_pos_of_isDyadicIn (Subdivision.mem_dyadicGrid.1 hB).2
  unfold AvoidCtx.etaB
  rw [← Finset.mul_sum]
  have h1 : ∑ k ∈ t, ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
      Nat.log 2 X.L[a].len = k then X.L[a].weight else 0) ≤
      ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ True then
        X.L[a].weight * 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hh : subdivisionHost X.A X.L M₀ X.L[a] = B
    · simp only [hh, true_and, mul_one, ↓reduceIte]
      rw [Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · exact (AvoidLoss.weight_pos X a).le
    · have hr : (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ True then X.L[a].weight * 1 else 0)
          = 0 := by simp only [hh, false_and, ↓reduceIte]
      have hl : ∀ x ∈ t, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = x
          then X.L[a].weight else 0) = 0 := fun x _ => by simp only [hh, false_and, ↓reduceIte]
      rw [hr, Finset.sum_eq_zero hl]
  have h2 : ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ True then
        X.L[a].weight * 1 else 0) ≤ ∑ y ∈ B, (1 : ℝ) :=
    AvoidBlock.site_block_le X M₀ B (fun _ => True) (fun _ => 1) (fun _ => zero_le_one)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hBpos.le)
  rw [inv_mul_cancel₀ hBpos.ne'] at h3
  exact h3

namespace AvoidBlock

theorem errTuple_nonneg (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (τ : LabelTuple X.S.Ω) (y : ℤ) :
    0 ≤ X.errTuple τ y :=
  Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _

theorem single_sum_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (y : ℤ) :
    ∑ j, ∑ u : X.S.Ω j, X.errTuple (Function.update (fun _ => none) j (some u)) y ≤
      X.Estar y := by
  classical
  rw [Finset.sum_sigma', Finset.univ_sigma_univ]
  have hinj : Function.Injective (fun p : (Σ j, X.S.Ω j) =>
      (Function.update (fun _ => none) p.1 (some p.2) : LabelTuple X.S.Ω)) := by
    rintro ⟨j, u⟩ ⟨j', u'⟩ h
    have h1 := congrFun h j
    simp only [Function.update_self] at h1
    by_cases hj : j = j'
    · subst hj
      have := congrFun h j
      simp only [Function.update_self, Option.some.injEq] at this
      subst this; rfl
    · rw [Function.update_of_ne hj] at h1
      exact absurd h1 (by simp)
  have himg : ∑ p : (Σ j, X.S.Ω j), X.errTuple
      (Function.update (fun _ => none) p.1 (some p.2)) y =
      ∑ τ ∈ Finset.univ.image (fun p : (Σ j, X.S.Ω j) =>
        (Function.update (fun _ => none) p.1 (some p.2) : LabelTuple X.S.Ω)),
        X.errTuple τ y := by
    rw [Finset.sum_image (fun p _ q _ h => hinj h)]
  rw [himg]
  unfold AvoidCtx.Estar
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun τ _ _ => errTuple_nonneg X τ y
  intro τ hτ
  obtain ⟨⟨j, u⟩, -, rfl⟩ := Finset.mem_image.1 hτ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, by simp⟩

end AvoidBlock

/-- (A6.3) the error terms of the one-label bound, summed, are small on a good block. -/
theorem one_label_error_sum (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ)
    (B : Finset ℤ) (hB : B ∈ dyadicGrid X.A) (A₀ : ℝ) (hA₀ : 0 ≤ A₀) :
    ∑ j, ∑ u : X.S.Ω j, ∑ k ∈ Finset.range (X.e + 1),
      (A₀ ^ (m - 1) / B.card) *
        ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
            Nat.log 2 X.L[a].len = k then X.L[a].weight else 0) *
          X.errTuple (Function.update (fun _ => none) j (some u)) X.L[a].center ≤
      A₀ ^ (m - 1) * (B.card : ℝ)⁻¹ * ∑ y ∈ B, X.Estar y := by
  have _ := hB
  have hc0 : 0 ≤ A₀ ^ (m - 1) / B.card := div_nonneg (pow_nonneg hA₀ _) (Nat.cast_nonneg _)
  simp only [← Finset.mul_sum]
  have hstep : ∀ (j : Fin m) (u : X.S.Ω j),
      ∑ k ∈ Finset.range (X.e + 1), ∑ a : Fin X.L.length,
        (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then
          X.L[a].weight else 0) *
          X.errTuple (Function.update (fun _ => none) j (some u)) X.L[a].center ≤
      ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ True then
        X.L[a].weight * X.errTuple (Function.update (fun _ => none) j (some u))
          X.L[a].center else 0) := by
    intro j u
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    set e := X.errTuple (Function.update (fun _ => none) j (some u)) X.L[a].center with he
    have he0 : 0 ≤ e := AvoidBlock.errTuple_nonneg X _ _
    by_cases hh : subdivisionHost X.A X.L M₀ X.L[a] = B
    · simp only [hh, true_and, ↓reduceIte, ← Finset.sum_mul]
      rw [Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · simpa using mul_nonneg (AvoidLoss.weight_pos X a).le he0
    · have hr : (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ True then X.L[a].weight * e else 0)
          = 0 := by simp only [hh, false_and, ↓reduceIte]
      have hl : ∀ x ∈ Finset.range (X.e + 1),
          (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = x
          then X.L[a].weight else 0) * e = 0 := fun x _ => by
        simp only [hh, false_and, ↓reduceIte, zero_mul]
      rw [hr, Finset.sum_eq_zero hl]
  have h1 : ∑ j, ∑ u : X.S.Ω j, ∑ k ∈ Finset.range (X.e + 1), ∑ a : Fin X.L.length,
      (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then
        X.L[a].weight else 0) *
        X.errTuple (Function.update (fun _ => none) j (some u)) X.L[a].center ≤
      ∑ j, ∑ u : X.S.Ω j, ∑ a : Fin X.L.length,
        (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ True then
          X.L[a].weight * X.errTuple (Function.update (fun _ => none) j (some u))
            X.L[a].center else 0) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ => hstep j u
  have h2 : ∑ j, ∑ u : X.S.Ω j, ∑ a : Fin X.L.length,
        (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ True then
          X.L[a].weight * X.errTuple (Function.update (fun _ => none) j (some u))
            X.L[a].center else 0) ≤
      ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ True then
        X.L[a].weight * X.Estar X.L[a].center else 0) := by
    rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hh : subdivisionHost X.A X.L M₀ X.L[a] = B
    · simp only [hh, true_and, ↓reduceIte]
      rw [Finset.sum_congr rfl (fun j _ => by rw [← Finset.mul_sum]), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (AvoidBlock.single_sum_le X _)
        (AvoidLoss.weight_pos X a).le
    · simp only [hh, false_and, ↓reduceIte, Finset.sum_const_zero, le_refl]
  have h3 : ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ True then
        X.L[a].weight * X.Estar X.L[a].center else 0) ≤ ∑ y ∈ B, X.Estar y :=
    AvoidBlock.site_block_le X M₀ B (fun _ => True) X.Estar X.Estar_nonneg
  calc A₀ ^ (m - 1) / B.card * _ ≤ A₀ ^ (m - 1) / B.card * ∑ y ∈ B, X.Estar y :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hc0
    _ = _ := by rw [div_eq_mul_inv]

namespace AvoidBlock

theorem occ_mem_grid (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) {I : Finset ℤ}
    (hI : I ∈ Paper.occupiedHosts X.L) : I ∈ dyadicGrid X.A := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hI)
  exact Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn (X.hL a ha).2.1,
    (X.hL a ha).2.1⟩

theorem len_le_card (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0)
    (a : Fin X.L.length) : X.L[a].len ≤ X.L[a].host.card := by
  obtain ⟨-, hdy, hadm, -⟩ := X.hL _ (X.mem_L a)
  obtain ⟨-, hcen, hsamp, -⟩ := hadm
  have hi := hsamp ⟨0, hm⟩
  have h1 := AvoidSlot.abs_sub_le_card_of_isDyadicIn hdy hcen hi
  have h2 : X.L[a].center + b ⟨0, hm⟩ * (X.L[a].len : ℤ) - X.L[a].center =
      b ⟨0, hm⟩ * (X.L[a].len : ℤ) := by ring
  rw [h2, abs_mul, Nat.abs_cast] at h1
  have h3 : (1 : ℤ) ≤ |b ⟨0, hm⟩| := Int.one_le_abs (hb0 _)
  have h4 : (X.L[a].len : ℤ) ≤ |b ⟨0, hm⟩| * (X.L[a].len : ℤ) := by
    nlinarith [(Nat.cast_nonneg X.L[a].len : (0 : ℤ) ≤ X.L[a].len)]
  exact_mod_cast h4.trans h1

theorem log_host_lt (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hC₀ : 1 ≤ C₀)
    (a : Fin X.L.length) :
    Nat.log 2 X.L[a].host.card < Nat.log 2 X.L[a].len + ⌈1 + Real.logb 2 C₀⌉₊ := by
  obtain ⟨-, hdy, hadm, -⟩ := X.hL _ (X.mem_L a)
  have hI : X.L[a].host ∈ dyadicGrid X.A := Subdivision.mem_dyadicGrid.2
    ⟨Subdivision.subset_of_isDyadicIn hdy, hdy⟩
  have hcard := hadm.2.2.2
  set l := Nat.log 2 X.L[a].len with hl
  have hN : (X.L[a].len : ℝ) < 2 ^ (l + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) X.L[a].len
  have hu : ((X.L[a].host.card : ℕ) : ℝ) = 2 ^ Nat.log 2 X.L[a].host.card := by
    exact_mod_cast PathBound.card_eq_pow hI
  have h2 : (2 : ℝ) ^ Nat.log 2 X.L[a].host.card < 2 ^ (l + 1) * C₀ := by
    rw [← hu]
    calc (X.L[a].host.card : ℝ) ≤ C₀ * X.L[a].len := hcard
      _ < C₀ * 2 ^ (l + 1) := mul_lt_mul_of_pos_left hN (by linarith)
      _ = _ := mul_comm _ _
  have h3 : (Nat.log 2 X.L[a].host.card : ℝ) < l + 1 + Real.logb 2 C₀ := by
    have h4 : (2 : ℝ) ^ (Nat.log 2 X.L[a].host.card : ℝ) <
        2 ^ ((l : ℝ) + 1 + Real.logb 2 C₀) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      have e1 : (2 : ℝ) ^ (((l : ℝ) + 1)) = 2 ^ (l + 1) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rw [e1, Real.rpow_natCast]
      exact h2
    exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 h4
  have h5 : (1 + Real.logb 2 C₀) ≤ (⌈1 + Real.logb 2 C₀⌉₊ : ℝ) := Nat.le_ceil _
  have : (Nat.log 2 X.L[a].host.card : ℝ) < ((l + ⌈1 + Real.logb 2 C₀⌉₊ : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

theorem eq_of_same_size {A I J : Finset ℤ} (hA : Paper.IsDyadicRoot A) (hI : I ∈ dyadicGrid A)
    (hJ : J ∈ dyadicGrid A) (hs : Nat.log 2 I.card = Nat.log 2 J.card) (hne : I ≠ J) :
    Disjoint I J := by
  have hc : I.card = J.card := by
    rw [PathBound.card_eq_pow hI, PathBound.card_eq_pow hJ, hs]
  rcases dyadic_nested_or_disjoint A hA hI hJ with h | h | h
  · exact absurd (Finset.eq_of_subset_of_card_le h hc.ge) hne
  · exact absurd (Finset.eq_of_subset_of_card_le h hc.le).symm hne
  · exact h

end AvoidBlock

/-- (A6.1) `η_B` has atoms `≤ (2+log₂C₀) h` and total mass `≤ 1`. -/
theorem etaB_atom_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0)
    (hC₀ : 1 ≤ C₀) (M₀ : ℕ) (h : ℝ) (hh0 : 0 ≤ h)
    (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ h) (B : Finset ℤ) (k : ℕ) :
    X.etaB M₀ B k ≤ (2 + Real.logb 2 C₀) * h := by
  classical
  have hc0 : 0 ≤ Real.logb 2 C₀ := Real.logb_nonneg (by norm_num) hC₀
  set K := ⌈1 + Real.logb 2 C₀⌉₊ with hK
  have hKle : (K : ℝ) ≤ 2 + Real.logb 2 C₀ := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 + Real.logb 2 C₀ by linarith)
    linarith
  have hrhs : 0 ≤ (2 + Real.logb 2 C₀) * h := mul_nonneg (by linarith) hh0
  unfold AvoidCtx.etaB
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · simp [h0, hrhs]
  have hposR : (0 : ℝ) < B.card := by exact_mod_cast hpos
  -- the fibre bound for one size class
  have hcls : ∀ s : ℕ, ∑ a : Fin X.L.length, (if (subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        Nat.log 2 X.L[a].len = k) ∧ Nat.log 2 X.L[a].host.card = s then X.L[a].weight else 0) ≤
      h * B.card := by
    intro s
    set E := (Paper.occupiedHosts X.L).filter
      (fun I => I ⊆ B ∧ Nat.log 2 I.card = s) with hE
    have h1 : ∑ a : Fin X.L.length, (if (subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        Nat.log 2 X.L[a].len = k) ∧ Nat.log 2 X.L[a].host.card = s then
          X.L[a].weight * 1 else 0) ≤
        ∑ I ∈ E, (∑ a : Fin X.L.length, (if X.L[a].host = I then X.L[a].weight else 0)) * 1 := by
      refine AvoidSlot.fiber_bound E _ (fun a : Fin X.L.length => X.L[a].host)
        (fun a => X.L[a].weight) (fun _ => 1) (fun a => (AvoidLoss.weight_pos X a).le)
        (fun _ => zero_le_one) ?_
      intro a ha
      simp only [hE, Finset.mem_filter]
      refine ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨X.L[a], X.mem_L a, rfl⟩), ?_, ha.2⟩
      rw [← ha.1.1]
      exact (subdivisionHost_spec b C₀ X.A X.isDyadicRoot X.L X.hL M₀ _ (X.mem_L a)).2.1
    have h2 : ∀ I ∈ E, (∑ a : Fin X.L.length, (if X.L[a].host = I then X.L[a].weight else 0)) * 1
        ≤ h * I.card := by
      intro I hI
      have hIocc := (Finset.mem_filter.1 hI).1
      have hIg := AvoidBlock.occ_mem_grid X hIocc
      rw [mul_one, AvoidSlot.sum_fin_host, ← Subdivision.density_mul_card hIg X.L]
      exact mul_le_mul_of_nonneg_right (hh I hIocc) (Nat.cast_nonneg _)
    have h3 : ∑ I ∈ E, I.card ≤ B.card := by
      have hdisj : ∀ I ∈ E, ∀ J ∈ E, I ≠ J → Disjoint I J := by
        intro I hI J hJ hne
        have hI' := Finset.mem_filter.1 hI
        have hJ' := Finset.mem_filter.1 hJ
        exact AvoidBlock.eq_of_same_size X.isDyadicRoot (AvoidBlock.occ_mem_grid X hI'.1)
          (AvoidBlock.occ_mem_grid X hJ'.1) (hI'.2.2.trans hJ'.2.2.symm) hne
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.2 fun I hI => (Finset.mem_filter.1 hI).2.1)
    calc _ ≤ _ := by simpa only [mul_one] using h1
      _ ≤ ∑ I ∈ E, h * I.card := Finset.sum_le_sum h2
      _ = h * ∑ I ∈ E, (I.card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ h * B.card := mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hh0
  have hmain : ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
      Nat.log 2 X.L[a].len = k then X.L[a].weight else 0) ≤ K * (h * B.card) := by
    have hsplit : ∀ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        Nat.log 2 X.L[a].len = k then X.L[a].weight else 0) =
        ∑ s ∈ Finset.Ico k (k + K), (if (subdivisionHost X.A X.L M₀ X.L[a] = B ∧
          Nat.log 2 X.L[a].len = k) ∧ Nat.log 2 X.L[a].host.card = s then
            X.L[a].weight else 0) := by
      intro a
      by_cases hG : subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k
      · simp only [hG, true_and, ↓reduceIte]
        have hmem : Nat.log 2 X.L[a].host.card ∈ Finset.Ico k (k + K) := by
          rw [Finset.mem_Ico]
          constructor
          · have h1 := AvoidBlock.len_le_card X hm hb0 a
            have h2 : 2 ^ k ≤ X.L[a].len := by
              rw [← hG.2]; exact Nat.pow_log_le_self 2 (by have := X.len_pos a; omega)
            exact Nat.le_log_of_pow_le (by norm_num) (h2.trans h1)
          · have := AvoidBlock.log_host_lt X hC₀ a
            rw [hG.2] at this
            exact this
        simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]
      · simp only [hG, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_comm]
    calc ∑ s ∈ Finset.Ico k (k + K), ∑ a : Fin X.L.length,
          (if (subdivisionHost X.A X.L M₀ X.L[a] = B ∧
            Nat.log 2 X.L[a].len = k) ∧ Nat.log 2 X.L[a].host.card = s then X.L[a].weight else 0)
        ≤ ∑ s ∈ Finset.Ico k (k + K), h * B.card := Finset.sum_le_sum fun s _ => hcls s
      _ = K * (h * B.card) := by simp
  calc (B.card : ℝ)⁻¹ * _ ≤ (B.card : ℝ)⁻¹ * (K * (h * B.card)) :=
        mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hposR.le)
    _ = K * h := by field_simp
    _ ≤ (2 + Real.logb 2 C₀) * h := mul_le_mul_of_nonneg_right hKle hh0

end MultilinearJumps

end
