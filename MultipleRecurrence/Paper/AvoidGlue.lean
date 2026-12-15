module

public import Mathlib.Algebra.Order.Floor.Ring
public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.MarksStatements
public import MultipleRecurrence.Paper.Subdivision
public import MultipleRecurrence.Paper.AvoidTruncation
public import MultipleRecurrence.Tests.Basic

/-! # Lemma `avoid`: bookkeeping and the induction skeleton

Record-mass bookkeeping (`markedMass_eq_recMass`, monotonicity, union, block partition),
monotonicity of the subdivision host, the total size of the blocks, the block boundary count,
and the two skeleton implications `avoidUpToU_of_core` and `avoidStatement_of_upToU`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidGlue

theorem h_nonneg {q Λ : ℝ} {κ : ℕ} (S : Summands m q Λ κ) (i : Fin m) (u : S.Ω i) (y : ℤ) :
    0 ≤ S.h i u y := by
  unfold Summands.h
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (Nils.mem_Icc (S.ψ_mem i u) _).1)
    (Nils.mem_Icc S.cut_mem _).1

theorem prod_nonneg' {q Λ : ℝ} {κ : ℕ} (S : Summands m q Λ κ) (τ : LabelTuple S.Ω)
    (f : Fin m → ℤ) : 0 ≤ ∏ i, (τ i).elim 1 (fun u => S.h i u (f i)) := by
  refine Finset.prod_nonneg fun i _ => ?_
  cases h : τ i with
  | none => simp
  | some u => simpa using h_nonneg S i u _

theorem labelProduct_nonneg {q Λ : ℝ} {κ : ℕ} (S : Summands m q Λ κ) (b : Fin m → ℤ)
    (τ : LabelTuple S.Ω) (N : ℕ) (y : ℤ) : 0 ≤ labelProduct S.h b τ N y := by
  unfold labelProduct
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun n _ => prod_nonneg' S τ _)

end AvoidGlue

theorem markedMass_eq_recMass (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (M : ℕ) (Lsel : Fin X.L.length → ℕ) :
    markedMass b X.S X.J V X.A X.L M Lsel = X.recMass V Lsel (fun a _ τ => X.Marked M a τ) := by
  classical
  unfold markedMass AvoidCtx.recMass
  refine Finset.sum_congr rfl fun a _ => ?_
  have key : ∀ τ : LabelTuple X.S.Ω,
      (if (X.J τ ∩ Finset.Icc (Nat.log 2 X.L[a].len)
          (Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card)).Nonempty
        then labelProduct X.S.h b τ (Lsel a) X.L[a].center else 0) =
      ∑ n ∈ Finset.Icc 1 (Lsel a), (↑(Lsel a))⁻¹ *
        (if X.Marked M a τ then ∏ i, (τ i).elim 1
          (fun u => X.S.h i u (X.L[a].center + b i * n)) else 0) := by
    intro τ
    by_cases hM : X.Marked M a τ
    · have hM' : (X.J τ ∩ Finset.Icc (Nat.log 2 X.L[a].len)
          (Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card)).Nonempty := hM
      simp only [hM', hM, ite_true, labelProduct]
      rw [Finset.mul_sum]
    · have hM' : ¬ (X.J τ ∩ Finset.Icc (Nat.log 2 X.L[a].len)
          (Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card)).Nonempty := hM
      simp only [hM', ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro n _
      simp only [hM, ↓reduceIte, mul_zero]
  simp only [key]
  conv_lhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

namespace AvoidGlue

theorem coeff_nonneg (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (a : Fin X.L.length) (N : ℕ) :
    0 ≤ X.L[a].weight / (X.A.card * N) :=
  div_nonneg (X.hL _ (X.mem_L a)).2.2.2.le (by positivity)

theorem tupleProd_nonneg (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (a : Fin X.L.length) (n : ℕ)
    (τ : LabelTuple X.S.Ω) :
    0 ≤ ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[a].center + b i * n)) :=
  prod_nonneg' X.S τ (fun i => X.L[a].center + b i * n)

end AvoidGlue

theorem recMass_mono (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (Lsel : Fin X.L.length → ℕ) (P Q : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (hPQ : ∀ a n τ, P a n τ → Q a n τ) : X.recMass V Lsel P ≤ X.recMass V Lsel Q := by
  classical
  unfold AvoidCtx.recMass
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun n _ => ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => ?_)
    (AvoidGlue.coeff_nonneg X a _)
  by_cases h : P a n τ
  · simp only [h, hPQ a n τ h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]
    split_ifs
    · exact AvoidGlue.tupleProd_nonneg X a n τ
    · exact le_rfl

theorem recMass_union (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (Lsel : Fin X.L.length → ℕ) (P Q₁ Q₂ : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (hP : ∀ a n τ, P a n τ → Q₁ a n τ ∨ Q₂ a n τ) :
    X.recMass V Lsel P ≤ X.recMass V Lsel Q₁ + X.recMass V Lsel Q₂ := by
  classical
  unfold AvoidCtx.recMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (AvoidGlue.coeff_nonneg X a _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have h0 := AvoidGlue.tupleProd_nonneg X a n τ
  by_cases h : P a n τ
  · have h' := hP a n τ h
    by_cases h1 : Q₁ a n τ <;> by_cases h2 : Q₂ a n τ <;>
      simp only [h, h1, h2, ↓reduceIte] <;> first | linarith | (exfalso; tauto)
  · simp only [h, ↓reduceIte]
    split_ifs <;> linarith

open Classical in
/-- (D8-G1) partition of a record mass by the value of the subdivision host `B_{M₀}(a)`. -/
theorem recMass_blocks (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (Lsel : Fin X.L.length → ℕ) (M₀ : ℕ) (T : Finset (Finset ℤ))
    (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (hP : ∀ a n τ, P a n τ → subdivisionHost X.A X.L M₀ X.L[a] ∈ T) :
    X.recMass V Lsel P = ∑ B ∈ T, X.recMass V Lsel
      (fun a n τ => subdivisionHost X.A X.L M₀ X.L[a] = B ∧ P a n τ) := by
  unfold AvoidCtx.recMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : P a n τ
  · simp only [h, ↓reduceIte, and_true]
    rw [Finset.sum_ite_eq]
    simp only [hP a n τ h, ↓reduceIte]
  · simp [h]

namespace AvoidGlue

theorem floor_eq_of_mul_natCast (t : ℕ) (ht : 1 ≤ t) {x y : ℝ}
    (h : ⌊(t : ℝ) * x⌋ = ⌊(t : ℝ) * y⌋) : ⌊x⌋ = ⌊y⌋ := by
  have ht' : (t : ℝ) ≠ 0 := by positivity
  have key : ∀ z : ℝ, ⌊z⌋ = ⌊(t : ℝ) * z⌋ / (t : ℤ) := by
    intro z
    rw [← Int.floor_div_natCast, mul_div_cancel_left₀ _ ht']
  rw [key x, key y, h]

end AvoidGlue

/-- (glue) the subdivision host is antitone in the multiplier: a finer
subdivision (multiplier `t * M`) gives a smaller host. -/
theorem subdivisionHost_mul_subset (A : Finset ℤ) (L : List Paper.Entry) (M t : ℕ) (ht : 1 ≤ t)
    (a : Paper.Entry) : subdivisionHost A L (t * M) a ⊆ subdivisionHost A L M a := by
  unfold subdivisionHost
  refine Finset.sup_mono fun B hB => ?_
  simp only [Finset.mem_filter] at hB ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hB
  refine ⟨h1, h2, h3, ?_⟩
  refine AvoidGlue.floor_eq_of_mul_natCast t ht ?_
  push_cast at h4
  simpa only [mul_assoc] using h4

open Classical in
/-- (D8-i) `∑_B |B| ≤ Rt · M₀ · |A|` over the blocks `B = B_{M₀}(a)` with `t_{I_a} < Rt`
(paper line ~960: "for each fixed value of `⌊M₀ t_B⌋ < R M₀` the largest occupied intervals in that
class are disjoint"; analogue of `destination_bound`). -/
theorem blocks_total_size (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ) (hA : Paper.IsDyadicRoot A)
    (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A) (M₀ : ℕ) (hM₀ : 0 < M₀) (Rt : ℕ) :
    ∑ B ∈ ((Finset.univ.filter fun a : Fin L.length => pathSum A L L[a].host < (Rt : ℝ)).image
        fun a => subdivisionHost A L M₀ L[a]), (B.card : ℝ) ≤ Rt * M₀ * A.card := by
  have h := sum_card_subdivisionHost_le b C₀ A hA L hL hM₀ Rt
  have hset : ((Finset.univ.filter fun a : Fin L.length => pathSum A L L[a].host < (Rt : ℝ)).image
        fun a => subdivisionHost A L M₀ L[a]) =
      ((L.filter fun a ↦ pathSum A L a.host < Rt).map (subdivisionHost A L M₀)).toFinset := by
    ext B
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨L[a], ⟨List.getElem_mem a.isLt, ha⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      exact ⟨⟨i, hi⟩, hlt, rfl⟩
  rw [hset]
  exact_mod_cast h

/-- (D8-iii a) there are at most `blk L0 ≤ D₁` boundaries. -/
theorem blkBoundary_card (blk : ℕ → ℕ) (L0 D₁ : ℕ) (h0 : blk 0 = 0)
    (hstep : ∀ k < L0, blk k ≤ blk (k + 1) ∧ blk (k + 1) ≤ blk k + 1) (hD : blk L0 ≤ D₁) :
    (blkBoundary blk L0).card ≤ D₁ := by
  have key : ∀ n ≤ L0, (blkBoundary blk n).card ≤ blk n := by
    intro n
    induction n with
    | zero => intro _; simp [blkBoundary, h0]
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      obtain ⟨hs1, hs2⟩ := hstep n (by omega)
      by_cases hlt : blk n < blk (n + 1)
      · have hsub : blkBoundary blk (n + 1) ⊆ insert (n + 1) (blkBoundary blk n) := by
          intro l hl
          simp only [blkBoundary, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hl ⊢
          by_cases hl1 : l = n + 1
          · exact Or.inl hl1
          · exact Or.inr ⟨⟨hl.1.1, by omega⟩, hl.2⟩
        calc _ ≤ (insert (n + 1) (blkBoundary blk n)).card := Finset.card_le_card hsub
          _ ≤ (blkBoundary blk n).card + 1 := Finset.card_insert_le _ _
          _ ≤ blk (n + 1) := by omega
      · have hsub : blkBoundary blk (n + 1) ⊆ blkBoundary blk n := by
          intro l hl
          simp only [blkBoundary, Finset.mem_filter, Finset.mem_Icc] at hl ⊢
          by_cases hl1 : l = n + 1
          · subst hl1
            exact absurd (by simpa using hl.2) hlt
          · exact ⟨⟨hl.1.1, by omega⟩, hl.2⟩
        exact (Finset.card_le_card hsub).trans (ih'.trans hs1)
  exact (key L0 le_rfl).trans hD

namespace AvoidGlue

theorem marked_mono (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M t : ℕ) (ht : 1 ≤ t)
    (a : Fin X.L.length) (τ : LabelTuple X.S.Ω) (h : X.Marked (t * M) a τ) : X.Marked M a τ := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  simp only [Finset.mem_inter, Finset.mem_Icc] at hj ⊢
  exact ⟨hj.1, hj.2.1, hj.2.2.trans (Nat.log_mono_right
    (Finset.card_le_card (subdivisionHost_mul_subset X.A X.L M t ht _)))⟩

end AvoidGlue

/-- (skeleton) as `avoidUpTo_of_core`: persistence from the core form (uses
`subdivisionHost_mul_subset`, `h ≥ 0`, `w > 0`, and `R0 ≥ 1`). -/
theorem avoidUpToU_of_core (n : ℕ) (h : AvoidCoreUpToU b C₀ κ C C₁ n) :
    AvoidUpToU b C₀ κ C C₁ n := by
  intro hm hinj hb0 hC a_star ha
  obtain ⟨Cs₀, hCs₀, CR, hCR⟩ := h hm hinj hb0 hC a_star ha
  refine ⟨Cs₀, hCs₀, CR, fun Cstar hCstar V q K ξ ε hV hVn hq hK hξ0 hξ1 hε0 hε1 hεq => ?_⟩
  obtain ⟨R0, hR1, hR2, hX⟩ := hCR Cstar hCstar V q K ξ ε hV hVn hq hK hξ0 hξ1 hε0 hε1 hεq
  refine ⟨R0, hR1, hR2, fun X hdens => ?_⟩
  obtain ⟨M, hM1, hMR, hmass⟩ := hX X hdens
  refine ⟨M, hM1, hMR, fun t ht Lsel hLsel => ?_⟩
  have hLsel' : ∀ a : Fin X.L.length, X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M X.L[a]).card := fun a =>
    ⟨(hLsel a).1, (hLsel a).2.trans (Finset.card_le_card
      (subdivisionHost_mul_subset X.A X.L M t ht _))⟩
  rw [markedMass_eq_recMass]
  refine le_trans (recMass_mono X V Lsel _ (fun a _ τ => X.Marked M a τ)
    (fun a _ τ hτ => AvoidGlue.marked_mono X M t ht a τ hτ)) ?_
  rw [← markedMass_eq_recMass]
  exact hmass Lsel hLsel'

/-- (skeleton) the uniform form at `n = m` gives the reviewed `AvoidStatement`: `V.card ≤ m`
always, and `Cstar ≤ Q ^ k` for some `k`, so `(Cstar Q)^CR ≤ Q ^ ((k+1) CR)`. -/
theorem avoidStatement_of_upToU (b : Fin m → ℤ) (C₀ : ℝ) (κ C : ℕ) (C₁ : ℝ)
    (h : AvoidUpToU b C₀ κ C C₁ m) : AvoidStatement b C₀ κ C C₁ := by
  intro hm hinj hb0 hC a_star ha
  obtain ⟨Cs₀, hCs₀, CR, hCR⟩ := h hm hinj hb0 hC a_star ha
  refine ⟨Cs₀, fun Cstar hCstar => ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt Cstar (by norm_num : (1 : ℝ) < 6)
  refine ⟨(k + 1) * CR, fun V q K ξ ε hV hq hK hξ0 hξ1 hε0 hε1 hεq => ?_⟩
  have hVm : V.card ≤ m := by simpa using Finset.card_le_univ V
  obtain ⟨R0, hR1, hR2, hX⟩ := hCR Cstar hCstar V q K ξ ε hV hVm hq hK hξ0 hξ1 hε0 hε1 hεq
  have hQ6 : (6 : ℝ) < 2 + q + K + ξ⁻¹ := by
    have : 1 < ξ⁻¹ := (one_lt_inv₀ hξ0).2 hξ1
    linarith
  have hCQ : Cstar ≤ (2 + q + K + ξ⁻¹) ^ k :=
    hk.le.trans (pow_le_pow_left₀ (by norm_num) hQ6.le k)
  have hCs0 : 0 ≤ Cstar := by linarith
  refine ⟨R0, ?_, ?_⟩
  · calc R0 ≤ (Cstar * (2 + q + K + ξ⁻¹)) ^ CR := hR2
      _ ≤ ((2 + q + K + ξ⁻¹) ^ k * (2 + q + K + ξ⁻¹)) ^ CR :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCQ (by linarith)) _
      _ = (2 + q + K + ξ⁻¹) ^ ((k + 1) * CR) := by rw [← pow_succ, ← pow_mul]
  · intro S s R J hJ hK' hsupp L hL hsite hdens
    obtain ⟨M, hM1, hMR, hM⟩ := hX ⟨S, s, R, J, hJ, hK', hsupp, L, hL, hsite⟩ hdens
    exact ⟨M, hM1, hMR, hM⟩

end MultilinearJumps

end
