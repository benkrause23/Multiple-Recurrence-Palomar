module

public import MultipleRecurrence.Paper.AvoidTuplePi
public import MultipleRecurrence.Paper.AvoidTupleMom
public import MultipleRecurrence.Paper.AvoidTupleProp
public import MultipleRecurrence.Paper.AvoidTupleTrunc

/-! # Lemma `avoid`: the same-block mass

(D8-A9a'): assembly of the one-label bound, the tuple bound, the label truncation and
`propagate_with_errors` into the bound for the mass of the records whose mark lies in the block of
`k_a`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

theorem trunc_pointwise {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] (n₀ : ℕ) [NeZero n₀]
    (b : Fin m → ℤ) (V : Finset (Fin m)) (F : (i : Fin m) → Ω i → ZMod n₀ → ℝ)
    (hF : ∀ i u y, 0 ≤ F i u y) (A₂ : ℝ) (hA₂ : 0 < A₂) (τ : LabelTuple Ω)
    (hτ : ∀ j, (τ j).isSome ↔ j ∈ V) :
    A₂ ^ V.card * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
        ∏ j, (τ j).elim 1 (fun u => F j u (x + (b j : ZMod n₀) * n) *
          (if ∑ v, F j v (x + (b j : ZMod n₀) * n) ≤ A₂ then 1 else 0) / A₂)) ≤
      (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
        ∏ j, (τ j).elim 1 (fun u => F j u (x + (b j : ZMod n₀) * n)) := by
  classical
  have hpoint : ∀ x n : ZMod n₀, A₂ ^ V.card * ∏ j, (τ j).elim 1 (fun u =>
      F j u (x + (b j : ZMod n₀) * n) *
        (if ∑ v, F j v (x + (b j : ZMod n₀) * n) ≤ A₂ then 1 else 0) / A₂) ≤
      ∏ j, (τ j).elim 1 (fun u => F j u (x + (b j : ZMod n₀) * n)) := by
    intro x n
    have hpow : A₂ ^ V.card = ∏ j : Fin m, (if j ∈ V then A₂ else 1) := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · cases hj : τ j with
      | none => by_cases hjV : j ∈ V <;> simp [hjV, hA₂.le]
      | some u =>
        simp only [Option.elim_some]
        refine mul_nonneg (by split_ifs <;> linarith) ?_
        split_ifs
        · exact div_nonneg (mul_nonneg (hF j u _) zero_le_one) hA₂.le
        · simp
    · cases hj : τ j with
      | none =>
        have : j ∉ V := fun h => by have := (hτ j).2 h; simp [hj] at this
        simp [this]
      | some u =>
        have hjV : j ∈ V := (hτ j).1 (by simp [hj])
        simp only [Option.elim_some, hjV, ite_true]
        have hF0 := hF j u (x + (b j : ZMod n₀) * n)
        by_cases hc : ∑ v, F j v (x + (b j : ZMod n₀) * n) ≤ A₂
        · simp only [hc, ite_true, mul_one]
          rw [mul_div_cancel₀ _ hA₂.ne']
        · simp only [hc, ite_false, mul_zero, zero_div, mul_zero]
          exact hF0
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun n _ => hpoint x n

theorem enlarge_geom (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L) :
    (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card = (9 + 8 * Paper.bStar b) * B.card ∧
      ∀ n₀ : ℕ, (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card ≤ n₀ →
        Set.InjOn (fun z : ℤ => (z : ZMod n₀)) (enlarge B ((4 + 4 * Paper.bStar b) * B.card)) := by
  obtain ⟨lo, hi', hlohi, hBeq⟩ := host_interval X B hB
  have hSint : ((B.card : ℕ) : ℤ) = hi' + 1 - lo := by
    rw [hBeq]; exact card_Icc_nat lo hi' hlohi
  have hBsIcc := enlarge_Icc lo hi' ((4 + 4 * Paper.bStar b) * B.card) hlohi
  rw [← hBeq] at hBsIcc
  have hcard : (enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card =
      (9 + 8 * Paper.bStar b) * B.card := by
    have h1 := card_Icc_nat (lo - (((4 + 4 * Paper.bStar b) * B.card : ℕ) : ℤ))
      (hi' + (((4 + 4 * Paper.bStar b) * B.card : ℕ) : ℤ)) (by omega)
    rw [← hBsIcc] at h1
    have h2 : ((enlarge B ((4 + 4 * Paper.bStar b) * B.card)).card : ℤ) =
        (((9 + 8 * Paper.bStar b) * B.card : ℕ) : ℤ) := by
      rw [h1]; push_cast; nlinarith
    exact_mod_cast h2
  refine ⟨hcard, fun n₀ hn => ?_⟩
  rw [hBsIcc]
  exact injOn_zmod _ _ n₀ (by rw [← hBsIcc]; exact hn)

theorem cycHs_nonneg {Ω : Fin m → Type} (n₀ : ℕ) [NeZero n₀]
    (b : Fin m → ℤ) (hs : (i : Fin m) → Ω i → ZMod n₀ → ℝ) (hs0 : ∀ i u y, 0 ≤ hs i u y)
    (τ : LabelTuple Ω) :
    0 ≤ (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
      ∏ j, (τ j).elim 1 (fun u => hs j u (x + (b j : ZMod n₀) * n)) := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun n _ => ?_)
  refine Finset.prod_nonneg fun j _ => ?_
  cases hj : τ j with
  | none => simp
  | some u => simpa using hs0 j u _

/-- the error terms of the one-label comparisons, summed over the scales of a block. -/
noncomputable def errLdef (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (M₀ : ℕ)
    (B : Finset ℤ) (A₀ : ℝ) (blk : ℕ → ℕ) (L0 : ℕ) (j : ℕ) (ι : Fin m) (u : X.S.Ω ι) : ℝ :=
  (A₀ ^ m)⁻¹ * ∑ k ∈ (Finset.range (L0 + 1)).filter (fun k => blk k = j),
    (A₀ ^ (V.card - 1) / B.card) *
      ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
          Nat.log 2 X.L[a].len = k then X.L[a].weight else 0) *
        X.errTuple (Function.update (fun _ => none) ι (some u)) X.L[a].center

theorem errLdef_nonneg (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (M₀ : ℕ)
    (B : Finset ℤ) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) (blk : ℕ → ℕ) (L0 : ℕ) (j : ℕ) (ι : Fin m)
    (u : X.S.Ω ι) : 0 ≤ errLdef X V M₀ B A₀ blk L0 j ι u := by
  have hA : 0 ≤ A₀ := by linarith
  unfold errLdef
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun a _ => mul_nonneg ?_ ?_))
  · split_ifs
    · exact (AvoidLoss.weight_pos X a).le
    · exact le_rfl
  · exact Finset.sum_nonneg fun k _ => AvoidLoss.scaleOsc_nonneg X.S.h _ _ _ k _

theorem errLdef_sum_le (hm : 1 ≤ m) (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (M₀ : ℕ) (B : Finset ℤ) (hBg : B ∈ dyadicGrid X.A) (A₀ : ℝ) (hA₀ : 1 ≤ A₀)
    (blk : ℕ → ℕ) (L0 : ℕ) (hL0 : L0 ≤ X.e) (hblkL : ∀ k ≤ L0, blk k ≤ k) :
    ∑ j ∈ Finset.range (L0 + 1), ∑ ι, ∑ u : X.S.Ω ι, errLdef X V M₀ B A₀ blk L0 j ι u ≤
      (B.card : ℝ)⁻¹ * ∑ y ∈ B, X.Estar y := by
  have hA : 0 ≤ A₀ := by linarith
  have hVm : V.card ≤ m := by simpa using Finset.card_le_univ V
  set g : ℕ → (ι : Fin m) → X.S.Ω ι → ℝ := fun k ι u =>
    (A₀ ^ (V.card - 1) / B.card) * ∑ a : Fin X.L.length,
      (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then
        X.L[a].weight else 0) *
        X.errTuple (Function.update (fun _ => none) ι (some u)) X.L[a].center with hg
  have hg0 : ∀ k ι u, 0 ≤ g k ι u := fun k ι u => by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => mul_nonneg ?_ ?_)
    · split_ifs
      · exact (AvoidLoss.weight_pos X a).le
      · exact le_rfl
    · exact Finset.sum_nonneg fun k _ => AvoidLoss.scaleOsc_nonneg X.S.h _ _ _ k _
  have h1 : ∑ j ∈ Finset.range (L0 + 1), ∑ ι, ∑ u : X.S.Ω ι, errLdef X V M₀ B A₀ blk L0 j ι u =
      (A₀ ^ m)⁻¹ * ∑ ι, ∑ u : X.S.Ω ι, ∑ k ∈ Finset.range (L0 + 1), g k ι u := by
    have swap : ∀ G : ℕ → (ι : Fin m) → X.S.Ω ι → ℝ,
        ∑ j ∈ Finset.range (L0 + 1), ∑ ι, ∑ u : X.S.Ω ι, G j ι u =
          ∑ ι, ∑ u : X.S.Ω ι, ∑ j ∈ Finset.range (L0 + 1), G j ι u := by
      intro G
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [Finset.sum_comm]
    have e1 : ∀ j ι u, errLdef X V M₀ B A₀ blk L0 j ι u =
        (A₀ ^ m)⁻¹ * ∑ k ∈ (Finset.range (L0 + 1)).filter (fun k => blk k = j), g k ι u :=
      fun j ι u => rfl
    simp only [e1]
    rw [swap (fun j ι u => (A₀ ^ m)⁻¹ * ∑ k ∈ (Finset.range (L0 + 1)).filter
      (fun k => blk k = j), g k ι u)]
    simp only [← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun u _ => ?_)
    exact Finset.sum_fiberwise_of_maps_to (g := blk) (s := Finset.range (L0 + 1))
      (t := Finset.range (L0 + 1)) (fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((hblkL k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))) (fun k => g k ι u)
  rw [h1]
  have h2 : ∑ ι, ∑ u : X.S.Ω ι, ∑ k ∈ Finset.range (L0 + 1), g k ι u ≤
      ∑ j, ∑ u : X.S.Ω j, ∑ k ∈ Finset.range (X.e + 1),
        (A₀ ^ (m - 1) / B.card) *
          ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
              Nat.log 2 X.L[a].len = k then X.L[a].weight else 0) *
            X.errTuple (Function.update (fun _ => none) j (some u)) X.L[a].center := by
    refine Finset.sum_le_sum fun ι _ => Finset.sum_le_sum fun u _ => ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (Nat.succ_le_succ hL0)) (fun k _ _ => hg0 k ι u))
      (Finset.sum_le_sum fun k _ => ?_)
    simp only [hg]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ => mul_nonneg ?_ ?_)
    · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hA₀ (by omega)) (Nat.cast_nonneg _)
    · split_ifs
      · exact (AvoidLoss.weight_pos X a).le
      · exact le_rfl
    · exact Finset.sum_nonneg fun k _ => AvoidLoss.scaleOsc_nonneg X.S.h _ _ _ k _
  have h3 := one_label_error_sum X M₀ B hBg A₀ hA
  have hAm : (A₀ ^ m)⁻¹ * A₀ ^ (m - 1) ≤ 1 := by
    have : A₀ ^ (m - 1) ≤ A₀ ^ m := pow_le_pow_right₀ hA₀ (by omega)
    have hpos : 0 < A₀ ^ m := by positivity
    rw [inv_mul_le_iff₀ hpos]; linarith
  have hE0 : 0 ≤ (B.card : ℝ)⁻¹ * ∑ y ∈ B, X.Estar y :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => X.Estar_nonneg y)
  calc (A₀ ^ m)⁻¹ * ∑ ι, ∑ u : X.S.Ω ι, ∑ k ∈ Finset.range (L0 + 1), g k ι u
      ≤ (A₀ ^ m)⁻¹ * (A₀ ^ (m - 1) * (B.card : ℝ)⁻¹ * ∑ y ∈ B, X.Estar y) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = ((A₀ ^ m)⁻¹ * A₀ ^ (m - 1)) * ((B.card : ℝ)⁻¹ * ∑ y ∈ B, X.Estar y) := by ring
    _ ≤ 1 * ((B.card : ℝ)⁻¹ * ∑ y ∈ B, X.Estar y) := mul_le_mul_of_nonneg_right hAm hE0
    _ = _ := one_mul _

end AvoidTuple

end MultilinearJumps

end
