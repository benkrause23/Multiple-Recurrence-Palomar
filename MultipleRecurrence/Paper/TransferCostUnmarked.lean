module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Paper.TransferDefs
public import MultipleRecurrence.Paper.AvoidLossBasic
public import MultipleRecurrence.Paper.AvoidGlue
public import MultipleRecurrence.Paper.TransferCostBasic

/-! # Proposition `transfer`: the cost of unmarked tuples

(T4) Telescoping through the unmarked octaves (`labelProduct_diff_le`), the smallness of the
unmarked oscillation (`MarksSmall`) and the site condition. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCost

theorem subdivisionHost_card_le (b : Fin m → ℤ) (C₀ : ℝ) (s : ℤ) (e : ℕ) (L : List Paper.Entry)
    (hL : ∀ a ∈ L, a.IsValid b C₀ (Finset.Icc s (s + 2 ^ e - 1))) (M : ℕ) (a : Paper.Entry)
    (ha : a ∈ L) : (subdivisionHost (Finset.Icc s (s + 2 ^ e - 1)) L M a).card ≤ 2 ^ e := by
  have hroot : Paper.IsDyadicRoot (Finset.Icc s (s + 2 ^ e - 1)) := ⟨s, e, rfl⟩
  obtain ⟨hB, -⟩ := subdivisionHost_spec b C₀ _ hroot L hL M a ha
  rw [← card_root s e]
  exact Finset.card_le_card (Subdivision.mem_dyadicGrid.1 hB).1

theorem card_tuples_le {q : ℝ} (Ω : Fin m → Type) [∀ i, Fintype (Ω i)]
    (hΩ : ∀ i, (Fintype.card (Ω i) : ℝ) ≤ Real.exp q) :
    ((Finset.univ.filter (fun τ : LabelTuple Ω => ∀ i, (τ i).isSome)).card : ℝ) ≤
      (Real.exp q + 1) ^ m := by
  have h1 : (Finset.univ.filter (fun τ : LabelTuple Ω => ∀ i, (τ i).isSome)).card ≤
      Fintype.card (LabelTuple Ω) := Finset.card_filter_le _ _
  have h2 : (Fintype.card (LabelTuple Ω) : ℝ) = ∏ i, ((Fintype.card (Ω i) : ℝ) + 1) := by
    rw [Fintype.card_pi]
    push_cast
    simp
  calc _ ≤ (Fintype.card (LabelTuple Ω) : ℝ) := by exact_mod_cast h1
    _ = _ := h2
    _ ≤ ∏ _i : Fin m, (Real.exp q + 1) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by linarith [hΩ i])
    _ = _ := by simp

end TransferCost

/-- (T4) unmarked tuples cost `≤ #tuples · C₁ e^{-Λ} H`. -/
theorem unmarked_cost {q Λ : ℝ} {κ : ℕ} (b : Fin m → ℤ) (C₀ : ℝ) (S : Summands m q Λ κ)
    (s : ℤ) (e : ℕ) (J : LabelTuple S.Ω → Finset ℕ) (Jstar C₁ : ℝ) (M : ℕ)
    (hsmall : MarksSmall b S s e J Jstar C₁) (hm : 1 ≤ m) (hC₁ : 0 ≤ C₁)
    (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ (Finset.Icc s (s + 2 ^ e - 1)))
    (hsite : Paper.SiteCondition (Finset.Icc s (s + 2 ^ e - 1)) L)
    (N Lsel : Fin L.length → ℕ) (hN : ∀ a, L[a].len ≤ N a ∧ N a ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost (Finset.Icc s (s + 2 ^ e - 1)) L M L[a]).card) :
    ∑ a : Fin L.length, L[a].weight *
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome),
        (if (J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost (Finset.Icc s (s + 2 ^ e - 1)) L M L[a]).card)) = ∅ then
          |labelProduct S.h b τ (N a) L[a].center - labelProduct S.h b τ (Lsel a) L[a].center|
         else 0) ≤
      (Real.exp q + 1) ^ m * C₁ * Real.exp (-Λ) * 2 ^ e := by
  classical
  set A := Finset.Icc s (s + 2 ^ e - 1) with hAdef
  set T := Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome) with hT
  let F : LabelTuple S.Ω → ℤ → ℝ := fun τ y =>
    ∑ k ∈ Finset.range (e + 1) \ J τ, scaleOsc (slopeLists b) S.h (2 ^ e) τ k y
  have hF : ∀ τ y, 0 ≤ F τ y := fun τ y =>
    Finset.sum_nonneg fun k _ => AvoidLoss.scaleOsc_nonneg _ _ _ _ _ _
  have hwpos : ∀ a : Fin L.length, 0 < L[a].weight := fun a =>
    (hL _ (List.getElem_mem _)).2.2.2
  have hcen : ∀ a : Fin L.length, L[a].center ∈ A := fun a => (hL _ (List.getElem_mem _)).1
  have hlen : ∀ a : Fin L.length, 1 ≤ L[a].len := fun a => (hL _ (List.getElem_mem _)).2.2.1.1
  have hb : b ∈ slopeLists b := Finset.mem_insert_self _ _
  -- pointwise bound
  have hpt : ∀ (a : Fin L.length) (τ : LabelTuple S.Ω),
      (if (J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost A L M L[a]).card)) = ∅ then
          |labelProduct S.h b τ (N a) L[a].center - labelProduct S.h b τ (Lsel a) L[a].center|
         else 0) ≤ F τ L[a].center := by
    intro a τ
    split_ifs with hemp
    · obtain ⟨h1, h2, h3⟩ := hN a
      have hmem : L[a] ∈ L := List.getElem_mem _
      have hcard := TransferCost.subdivisionHost_card_le b C₀ s e L hL M L[a] hmem
      have hLe : Lsel a ≤ 2 ^ e := h3.trans hcard
      have hN1 : 1 ≤ N a := (hlen a).trans h1
      have key := labelProduct_diff_le S.h (slopeLists b) b hb τ e (N a) (Lsel a) hN1 h2 hLe
        L[a].center
      refine key.trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun k _ _ => AvoidLoss.scaleOsc_nonneg _ _ _ _ _ _)
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_sdiff, Finset.mem_range]
      refine ⟨?_, fun hkJ => ?_⟩
      · have : Nat.log 2 (Lsel a) ≤ e := by
          rw [← Nat.log_pow (b := 2) (by norm_num) e]
          exact Nat.log_mono_right hLe
        omega
      · have hk' : k ∈ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost A L M L[a]).card) := by
          rw [Finset.mem_Icc]
          exact ⟨(Nat.log_mono_right h1).trans hk.1, hk.2.trans (Nat.log_mono_right h3)⟩
        have : k ∈ J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost A L M L[a]).card) := Finset.mem_inter.2 ⟨hkJ, hk'⟩
        rw [hemp] at this
        simp at this
    · exact hF _ _
  -- per tuple
  have hτ : ∀ τ ∈ T, ∑ a : Fin L.length, L[a].weight * F τ L[a].center ≤
      C₁ * Real.exp (-Λ) * 2 ^ e := by
    intro τ hτ
    have hsome : ∃ i, (τ i).isSome := ⟨⟨0, hm⟩, (Finset.mem_filter.1 hτ).2 _⟩
    have hms := (hsmall τ hsome).2
    have h1 := TransferCost.point_sum_le hsite hcen (F τ) (hF τ)
    have hAsub : A ⊆ plusInterval b s e := by
      intro y hy
      rw [hAdef, Finset.mem_Icc] at hy
      rw [plusInterval, Finset.mem_Icc]
      have : (0 : ℤ) ≤ (10 + 10 * (Paper.bStar b : ℤ)) * 2 ^ e := by positivity
      omega
    have h2 : ∑ y ∈ A, F τ y ≤ ∑ y ∈ plusInterval b s e, F τ y :=
      Finset.sum_le_sum_of_subset_of_nonneg hAsub fun y _ _ => hF τ y
    have h3 : ∑ y ∈ plusInterval b s e, F τ y ≤ 2 ^ e * (C₁ * Real.exp (-Λ)) := by
      have hpos : (0 : ℝ) < ((2 ^ e : ℕ) : ℝ) := by positivity
      have := (inv_mul_le_iff₀ hpos).1 hms
      simpa using this
    calc _ ≤ ∑ y ∈ A, F τ y := h1
      _ ≤ _ := h2.trans h3
      _ = _ := by ring
  calc _ ≤ ∑ a : Fin L.length, L[a].weight * ∑ τ ∈ T, F τ L[a].center := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hpt a τ) (hwpos a).le
    _ = ∑ τ ∈ T, ∑ a : Fin L.length, L[a].weight * F τ L[a].center := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _τ ∈ T, C₁ * Real.exp (-Λ) * 2 ^ e := Finset.sum_le_sum hτ
    _ = (T.card : ℝ) * (C₁ * Real.exp (-Λ) * 2 ^ e) := by simp
    _ ≤ (Real.exp q + 1) ^ m * (C₁ * Real.exp (-Λ) * 2 ^ e) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact TransferCost.card_tuples_le S.Ω S.card_le
    _ = _ := by ring

end MultilinearJumps

end
