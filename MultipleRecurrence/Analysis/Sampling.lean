module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-! # Moment sampling approximation
For `F = m_{A₂} * 1_K` on a finite abelian group, at least half of the `k`-tuples from `A₂`
have empirical average `k⁻¹ ∑ 1_K(· - a_i)` within `ε |K|^{1/p₀}` of `F` in `ℓ^{p₀}`,
once `k ≥ C₁ p₀² / ε²`. Proved by a centered moment expansion over finite sums. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace MultilinearJumps

namespace Sampling

variable {α : Type*}

private lemma prod_comp_fibre {k p : ℕ} (c : Fin k → ℝ) (J : Fin p → Fin k) :
    ∏ i, c (J i) = ∏ j, c j ^ (Finset.univ.filter fun i => J i = j).card := by
  rw [← Finset.prod_fiberwise Finset.univ J (fun i => c (J i))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => c j)
    (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.prod_const]

private lemma sum_prod_eq (A : Finset α) (f : α → ℝ) {k p : ℕ} (J : Fin p → Fin k) :
    ∑ a ∈ Fintype.piFinset fun _ : Fin k => A, ∏ i, f (a (J i)) =
      ∏ j : Fin k, ∑ y ∈ A, f y ^ (Finset.univ.filter fun i => J i = j).card := by
  rw [Finset.prod_univ_sum (fun _ : Fin k => A)
    (fun j y => f y ^ (Finset.univ.filter fun i => J i = j).card)]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact prod_comp_fibre (fun j => f (a j)) J

private lemma sum_prod_eq_zero (A : Finset α) (f : α → ℝ) (hsum : ∑ y ∈ A, f y = 0)
    {k p : ℕ} (J : Fin p → Fin k) (j : Fin k)
    (hj : (Finset.univ.filter fun i => J i = j).card = 1) :
    ∑ a ∈ Fintype.piFinset fun _ : Fin k => A, ∏ i, f (a (J i)) = 0 := by
  rw [sum_prod_eq]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simpa [hj] using hsum

private lemma sum_coord (A : Finset α) (g : α → ℝ) {k : ℕ} (j0 : Fin k) :
    ∑ a ∈ Fintype.piFinset fun _ : Fin k => A, g (a j0) =
      (∑ y ∈ A, g y) * (A.card : ℝ) ^ (k - 1) := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => A)
    (fun j y => if j = j0 then g y else 1)
  have h2 : ∀ a : Fin k → α, ∏ j, (if j = j0 then g (a j) else 1) = g (a j0) := by
    intro a; simp
  simp only [h2] at h
  rw [← h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
  have : ∀ j ∈ Finset.univ.erase j0, (∑ y ∈ A, if j = j0 then g y else 1) = (A.card : ℝ) := by
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  rw [Finset.prod_congr rfl this]
  simp

private lemma abs_sum_prod_le (A : Finset α) (f : α → ℝ) (hb : ∀ y, |f y| ≤ 1)
    {k p : ℕ} (hp : 0 < p) (J : Fin p → Fin k) :
    |∑ a ∈ Fintype.piFinset fun _ : Fin k => A, ∏ i, f (a (J i))| ≤
      (∑ y ∈ A, |f y|) * (A.card : ℝ) ^ (k - 1) := by
  rw [← sum_coord A (fun y => |f y|) (J ⟨0, hp⟩)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hp⟩ : Fin p))]
  refine mul_le_of_le_one_right (abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hb _))


private lemma card_image_le_of_no_single {p k q : ℕ} (hp : p = q + q) (J : Fin p → Fin k)
    (h : ∀ j, (Finset.univ.filter fun i => J i = j).card ≠ 1) :
    (Finset.univ.image J).card ≤ q := by
  have h1 := Finset.card_eq_sum_card_image J (Finset.univ : Finset (Fin p))
  have h2 : ∑ _a ∈ Finset.univ.image J, 2 ≤
      ∑ a ∈ Finset.univ.image J, (Finset.univ.filter fun i => J i = a).card := by
    apply Finset.sum_le_sum
    intro j hj
    have h0 : (Finset.univ.filter fun i => J i = j).card ≠ 0 := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
      exact (Finset.card_pos.2 ⟨i, by simp⟩).ne'
    have := h j
    omega
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega

private lemma card_few_image (p k q : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun J : Fin p → Fin k => (Finset.univ.image J).card ≤ q).card ≤
      (q + 1) * k ^ q * q ^ p := by
  classical
  set t : Finset (Finset (Fin k)) := Finset.univ.filter fun T => T.card ≤ q with ht
  have ht_card : t.card ≤ (q + 1) * k ^ q := by
    have hsub : t ⊆ (Finset.range (q + 1)).biUnion
        fun m => Finset.powersetCard m (Finset.univ : Finset (Fin k)) := by
      intro T hT
      simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨T.card, by omega, Finset.subset_univ _, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ m ∈ Finset.range (q + 1), (Finset.powersetCard m (Finset.univ : Finset (Fin k))).card
        ≤ ∑ _m ∈ Finset.range (q + 1), k ^ q := by
          apply Finset.sum_le_sum
          intro m hm
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          exact (Nat.choose_le_pow k m).trans
            (Nat.pow_le_pow_right hk (by simpa [Nat.lt_succ_iff] using hm))
      _ = (q + 1) * k ^ q := by simp
  rw [Finset.card_eq_sum_card_fiberwise (f := fun J => Finset.univ.image J) (t := t)]
  · calc _ ≤ ∑ _T ∈ t, q ^ p := by
          apply Finset.sum_le_sum
          intro T hT
          have hTq : T.card ≤ q := by simpa [ht] using hT
          have hsub : (Finset.univ.filter fun J : Fin p → Fin k =>
              (Finset.univ.image J).card ≤ q).filter (fun J => Finset.univ.image J = T) ⊆
              Fintype.piFinset fun _ : Fin p => T := by
            intro J hJ
            have hJT := (Finset.mem_filter.1 hJ).2
            rw [Fintype.mem_piFinset]
            intro i
            rw [← hJT]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          refine (Finset.card_le_card hsub).trans ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact Nat.pow_le_pow_left hTq p
      _ = t.card * q ^ p := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ht_card
  · intro J hJ
    simpa [ht] using (Finset.mem_filter.1 hJ).2

private lemma moment (A : Finset α) (f : α → ℝ) (hsum : ∑ y ∈ A, f y = 0)
    (hb : ∀ y, |f y| ≤ 1) {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin k => A), (∑ j, f (a j)) ^ (q + q) ≤
      (((q + 1) * k ^ q * q ^ (q + q) : ℕ) : ℝ) *
        ((∑ y ∈ A, |f y|) * (A.card : ℝ) ^ (k - 1)) := by
  have e : ∀ a : Fin k → α, (∑ j, f (a j)) ^ (q + q) =
      ∑ J : Fin (q + q) → Fin k, ∏ i, f (a (J i)) := by
    intro a
    calc (∑ j, f (a j)) ^ (q + q) = ∏ _i : Fin (q + q), ∑ j, f (a j) := by simp
      _ = ∑ J ∈ Fintype.piFinset (fun _ : Fin (q + q) => (Finset.univ : Finset (Fin k))),
            ∏ i, f (a (J i)) := Finset.prod_univ_sum _ _
      _ = _ := by rw [Fintype.piFinset_univ]
  rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_comm]
  set B : ℝ := (∑ y ∈ A, |f y|) * (A.card : ℝ) ^ (k - 1) with hB
  have hB0 : 0 ≤ B := by positivity
  calc _ ≤ ∑ J : Fin (q + q) → Fin k, (if (Finset.univ.image J).card ≤ q then B else 0) := by
        apply Finset.sum_le_sum
        intro J _
        split_ifs with hJ
        · exact (le_abs_self _).trans (abs_sum_prod_le A f hb (by omega) J)
        · have : ∃ j, (Finset.univ.filter fun i => J i = j).card = 1 := by
            by_contra hcon
            push Not at hcon
            exact hJ (card_image_le_of_no_single rfl J hcon)
          obtain ⟨j, hj⟩ := this
          exact (sum_prod_eq_zero A f hsum J j hj).le
    _ = ((Finset.univ.filter fun J : Fin (q + q) → Fin k =>
          (Finset.univ.image J).card ≤ q).card : ℝ) * B := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hB0
        exact_mod_cast card_few_image (q + q) k q hk


section Concrete

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `F x = |A|⁻¹ #{y ∈ A : x - y ∈ K}`. -/
private noncomputable def Fv (A K : Finset G) (x : G) : ℝ :=
  (A.card : ℝ)⁻¹ * ((A.filter fun y ↦ x - y ∈ K).card : ℝ)

/-- The centered indicator `1_K (x - y) - F x`. -/
private noncomputable def fv (A K : Finset G) (x y : G) : ℝ :=
  (if x - y ∈ K then (1 : ℝ) else 0) - Fv A K x

private lemma card_filter_eq (A K : Finset G) (hA : A.Nonempty) (x : G) :
    ((A.filter fun y ↦ x - y ∈ K).card : ℝ) = (A.card : ℝ) * Fv A K x := by
  have : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA.card_pos.ne'
  unfold Fv
  rw [mul_inv_cancel_left₀ this]

private lemma Fv_nonneg (A K : Finset G) (x : G) : 0 ≤ Fv A K x := by
  unfold Fv; positivity

private lemma Fv_le_one (A K : Finset G) (hA : A.Nonempty) (x : G) : Fv A K x ≤ 1 := by
  unfold Fv
  have hpos : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  rw [inv_mul_eq_div, div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

private lemma sum_fv (A K : Finset G) (hA : A.Nonempty) (x : G) :
    ∑ y ∈ A, fv A K x y = 0 := by
  unfold fv
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    card_filter_eq A K hA x, sub_self]

private lemma abs_fv_le_one (A K : Finset G) (hA : A.Nonempty) (x y : G) :
    |fv A K x y| ≤ 1 := by
  have h0 := Fv_nonneg A K x
  have h1 := Fv_le_one A K hA x
  unfold fv
  split_ifs
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

private lemma sum_abs_fv_le (A K : Finset G) (hA : A.Nonempty) (x : G) :
    ∑ y ∈ A, |fv A K x y| ≤ 2 * (A.card : ℝ) * Fv A K x := by
  have h0 := Fv_nonneg A K x
  calc ∑ y ∈ A, |fv A K x y| ≤ ∑ y ∈ A, ((if x - y ∈ K then (1 : ℝ) else 0) + Fv A K x) := by
        apply Finset.sum_le_sum
        intro y _
        unfold fv
        split_ifs
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
    _ = 2 * (A.card : ℝ) * Fv A K x := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
          card_filter_eq A K hA x]
        ring

private lemma sum_Fv [Fintype G] (A K : Finset G) (hA : A.Nonempty) :
    ∑ x, Fv A K x = (K.card : ℝ) := by
  have hne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA.card_pos.ne'
  have h1 : ∀ x, Fv A K x = (A.card : ℝ)⁻¹ * ∑ y ∈ A, (if x - y ∈ K then (1 : ℝ) else 0) := by
    intro x; unfold Fv; rw [Finset.sum_boole]
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ y : G, ∑ x : G, (if x - y ∈ K then (1 : ℝ) else 0) = K.card := by
    intro y
    rw [Fintype.sum_equiv (Equiv.subRight y) (fun x => if x - y ∈ K then (1 : ℝ) else 0)
      (fun z => if z ∈ K then (1 : ℝ) else 0) (fun x => rfl)]
    simp
  simp_rw [h2]
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Moment bound for a fixed `x`. -/
private lemma moment_x (A K : Finset G) (hA : A.Nonempty) (x : G) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin k => A), (∑ j, fv A K x (a j)) ^ (q + q) ≤
      (((q + 1) * k ^ q * q ^ (q + q) : ℕ) : ℝ) * (2 * (A.card : ℝ) ^ k * Fv A K x) := by
  refine (moment A (fv A K x) (sum_fv A K hA x) (abs_fv_le_one A K hA x) hk hq).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hk' : (A.card : ℝ) ^ k = (A.card : ℝ) * (A.card : ℝ) ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : 0 ≤ (A.card : ℝ) ^ (k - 1) := by positivity
  calc (∑ y ∈ A, |fv A K x y|) * (A.card : ℝ) ^ (k - 1)
      ≤ (2 * (A.card : ℝ) * Fv A K x) * (A.card : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (sum_abs_fv_le A K hA x) hp
    _ = 2 * (A.card : ℝ) ^ k * Fv A K x := by rw [hk']; ring


private lemma total_bound [Fintype G] (A K : Finset G) (hA : A.Nonempty) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin k => A), ∑ x,
        |(k : ℝ)⁻¹ * ∑ j, (if x - a j ∈ K then (1 : ℝ) else 0) - Fv A K x| ^ (q + q) ≤
      ((k : ℝ)⁻¹) ^ (q + q) *
        ((((q + 1) * k ^ q * q ^ (q + q) : ℕ) : ℝ) * (2 * (A.card : ℝ) ^ k * K.card)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : ∀ (a : Fin k → G) (x : G),
      |(k : ℝ)⁻¹ * ∑ j, (if x - a j ∈ K then (1 : ℝ) else 0) - Fv A K x| ^ (q + q) =
        ((k : ℝ)⁻¹) ^ (q + q) * (∑ j, fv A K x (a j)) ^ (q + q) := by
    intro a x
    have h1 : (k : ℝ)⁻¹ * ∑ j, (if x - a j ∈ K then (1 : ℝ) else 0) - Fv A K x =
        (k : ℝ)⁻¹ * ∑ j, fv A K x (a j) := by
      unfold fv
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [h1, abs_mul, mul_pow, Even.pow_abs ⟨q, rfl⟩, Even.pow_abs ⟨q, rfl⟩]
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ∑ x, ∑ a ∈ Fintype.piFinset (fun _ : Fin k => A), (∑ j, fv A K x (a j)) ^ (q + q)
      ≤ ∑ x, (((q + 1) * k ^ q * q ^ (q + q) : ℕ) : ℝ) *
          (2 * (A.card : ℝ) ^ k * Fv A K x) :=
        Finset.sum_le_sum fun x _ => moment_x A K hA x hk hq
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_Fv A K hA]

end Concrete

end Sampling

/-- An absolute constant for the sampling approximation. -/
noncomputable def samplingConst : ℝ := 16

/-- Graph node `localap#sampling-approximation`. -/
theorem sampling_approximation {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A₂ K : Finset G) (hA : A₂.Nonempty) {p₀ k : ℕ} (hp : 2 ≤ p₀) (hpe : Even p₀) {ε : ℝ}
    (hε : 0 < ε) (hk : samplingConst * p₀ ^ 2 / ε ^ 2 ≤ k) :
    ((A₂.card ^ k : ℕ) : ℝ) / 2 ≤
      (((Fintype.piFinset fun _ : Fin k ↦ A₂).filter fun a ↦
        (∑ x, |(k : ℝ)⁻¹ * ∑ j, (if x - a j ∈ K then (1 : ℝ) else 0) -
            (A₂.card : ℝ)⁻¹ * ((A₂.filter fun y ↦ x - y ∈ K).card : ℝ)| ^ p₀) ≤
          ε ^ p₀ * K.card).card : ℝ) := by
  obtain ⟨q, rfl⟩ := hpe
  have hq : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hεk : 64 * (q : ℝ) ^ 2 ≤ ε ^ 2 * k := by
    have h := hk
    unfold samplingConst at h
    rw [div_le_iff₀ (by positivity)] at h
    push_cast at h
    nlinarith
  have hk1 : 1 ≤ k := by
    by_contra h0
    have h00 : (k : ℝ) = 0 := by exact_mod_cast (by omega : k = 0)
    rw [h00] at hεk
    nlinarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  set P := Fintype.piFinset fun _ : Fin k ↦ A₂ with hP
  have hPcard : (P.card : ℝ) = ((A₂.card ^ k : ℕ) : ℝ) := by
    rw [hP, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hPcard]
  rcases K.eq_empty_or_nonempty with hK | hK
  · subst hK
    have hp0 : q + q ≠ 0 := by omega
    rw [Finset.filter_true_of_mem]
    · linarith [(Nat.cast_nonneg P.card : (0 : ℝ) ≤ P.card)]
    · intro a _
      have hz : (0 : ℝ) ^ (q + q) = 0 := zero_pow hp0
      simp [hz]
  · have hKpos : (0 : ℝ) < K.card := by exact_mod_cast hK.card_pos
    have htot := Sampling.total_bound A₂ K hA hk1 hq
    set M : ℝ := (((q + 1) * k ^ q * q ^ (q + q) : ℕ) : ℝ) with hM
    set N : ℝ := (A₂.card : ℝ) ^ k with hN
    have hNpos : 0 < N := by
      have : (0 : ℝ) < A₂.card := Nat.cast_pos.2 hA.card_pos
      positivity
    have key : 4 * M ≤ ε ^ (q + q) * (k : ℝ) ^ (q + q) := by
      have h64 : 4 * ((q : ℝ) + 1) ≤ 64 ^ q := by
        have : 4 * (q + 1) ≤ 64 ^ q := by
          calc 4 * (q + 1) ≤ 4 * 2 ^ q := by
                have := Nat.lt_two_pow_self (n := q); omega
            _ = 2 ^ (q + 2) := by ring
            _ ≤ 2 ^ (6 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 64 ^ q := by rw [pow_mul]; norm_num
        exact_mod_cast this
      have hpow : (64 * (q : ℝ) ^ 2) ^ q ≤ (ε ^ 2 * k) ^ q :=
        pow_le_pow_left₀ (by positivity) hεk q
      calc 4 * M = (4 * ((q : ℝ) + 1)) * (q : ℝ) ^ (q + q) * (k : ℝ) ^ q := by
            rw [hM]; push_cast; ring
        _ ≤ 64 ^ q * (q : ℝ) ^ (q + q) * (k : ℝ) ^ q := by gcongr
        _ = (64 * (q : ℝ) ^ 2) ^ q * (k : ℝ) ^ q := by
            rw [mul_pow, ← pow_mul, two_mul]
        _ ≤ (ε ^ 2 * k) ^ q * (k : ℝ) ^ q := by gcongr
        _ = ε ^ (q + q) * (k : ℝ) ^ (q + q) := by ring
    set g : (Fin k → G) → ℝ := fun a ↦ ∑ x, |(k : ℝ)⁻¹ * ∑ j,
      (if x - a j ∈ K then (1 : ℝ) else 0) - (A₂.card : ℝ)⁻¹ *
        ((A₂.filter fun y ↦ x - y ∈ K).card : ℝ)| ^ (q + q) with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a => Finset.sum_nonneg fun x _ => by positivity
    have htot' : ∑ a ∈ P, g a ≤
        ((k : ℝ)⁻¹) ^ (q + q) * (M * (2 * N * K.card)) := htot
    have hc : 0 < ε ^ (q + q) * K.card := by positivity
    have hmark : ((P.filter fun a => ¬ g a ≤ ε ^ (q + q) * K.card).card : ℝ) *
        (ε ^ (q + q) * K.card) ≤ ∑ a ∈ P, g a := by
      have h1 := Finset.card_nsmul_le_sum (P.filter fun a => ¬ g a ≤ ε ^ (q + q) * K.card) g
        (ε ^ (q + q) * K.card) (fun a ha => (not_le.1 (Finset.mem_filter.1 ha).2).le)
      rw [nsmul_eq_mul] at h1
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => hg0 a))
    have hkp : 0 < (k : ℝ) ^ (q + q) := by positivity
    have hnum : ((k : ℝ)⁻¹) ^ (q + q) * (M * (2 * N * K.card)) ≤
        N / 2 * (ε ^ (q + q) * K.card) := by
      have h1 : ((k : ℝ) ^ (q + q))⁻¹ * (4 * M) ≤ ε ^ (q + q) := by
        rw [inv_mul_le_iff₀ hkp]; linarith [key]
      have h2 : ((k : ℝ) ^ (q + q))⁻¹ * (4 * M) * (N / 2 * K.card) ≤
          ε ^ (q + q) * (N / 2 * K.card) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [inv_pow]
      calc ((k : ℝ) ^ (q + q))⁻¹ * (M * (2 * N * K.card))
          = ((k : ℝ) ^ (q + q))⁻¹ * (4 * M) * (N / 2 * K.card) := by ring
        _ ≤ ε ^ (q + q) * (N / 2 * K.card) := h2
        _ = N / 2 * (ε ^ (q + q) * K.card) := by ring
    have hbad : ((P.filter fun a => ¬ g a ≤ ε ^ (q + q) * K.card).card : ℝ) ≤ N / 2 :=
      le_of_mul_le_mul_right (hmark.trans (htot'.trans hnum)) hc
    have hsplit := Finset.card_filter_add_card_filter_not (s := P)
      (fun a => g a ≤ ε ^ (q + q) * K.card)
    have hsplitR : ((P.filter fun a => g a ≤ ε ^ (q + q) * K.card).card : ℝ) +
        ((P.filter fun a => ¬ g a ≤ ε ^ (q + q) * K.card).card : ℝ) = P.card := by
      exact_mod_cast hsplit
    have hNP : N = P.card := by rw [hPcard, hN]; push_cast; rfl
    change (P.card : ℝ) / 2 ≤ ((P.filter fun a => g a ≤ ε ^ (q + q) * K.card).card : ℝ)
    linarith

end MultilinearJumps

end
