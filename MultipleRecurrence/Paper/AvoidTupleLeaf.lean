module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidLossBasic

/-! # Lemma `avoid`: the leaves of the tuple bound

`scale_reps` (A7a): at most `2|J_τ|+1` representative lengths; `slot_removal` (A7b): removing a slot
by the change of variable `y = x + b_i n`; `cycle_embed` (A7d): embedding a window of integers in a
prime cycle. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace AvoidTuple

theorem labelProduct_nonneg' {Ω : Fin m → Type} (h : (i : Fin m) → Ω i → ℤ → ℝ)
    (hh : ∀ i u y, 0 ≤ h i u y) (c : Fin m → ℤ) (τ : LabelTuple Ω) (N : ℕ) (y : ℤ) :
    0 ≤ labelProduct h c τ N y := by
  unfold labelProduct
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ => ?_)
  refine Finset.prod_nonneg fun i _ => ?_
  cases hi : τ i with
  | none => simp
  | some u => simpa using hh i u _

theorem prod_nonneg_elim {Ω : Fin m → Type} (h : (i : Fin m) → Ω i → ℤ → ℝ)
    (hh : ∀ i u y, 0 ≤ h i u y) (τ : LabelTuple Ω) (f : Fin m → ℤ) :
    0 ≤ ∏ i, (τ i).elim 1 (fun u => h i u (f i)) := by
  refine Finset.prod_nonneg fun i _ => ?_
  cases hi : τ i with
  | none => simp
  | some u => simpa using hh i u _

open Classical in
/-- the class of an octave index: runs of unmarked indices are numbered by the number of marked
indices below them. -/
noncomputable def cls (J : Finset ℕ) (k : ℕ) : ℕ ⊕ ℕ :=
  if k ∈ J then Sum.inr k else Sum.inl ((J.filter (fun x => x < k)).card)

theorem cls_mem (J : Finset ℕ) (k : ℕ) :
    cls J k ∈ (Finset.range (J.card + 1)).disjSum J := by
  classical
  unfold cls
  split_ifs with h
  · simp [h]
  · simp only [Finset.mem_disjSum, reduceCtorEq, and_false, exists_false, Sum.inl.injEq,
      exists_eq_right, Finset.mem_range]
    exact Or.inl (Nat.lt_succ_of_le (Finset.card_filter_le J (fun x => x < k)))

theorem cls_inl {J : Finset ℕ} {k r : ℕ} (h : cls J k = Sum.inl r) :
    k ∉ J ∧ (J.filter (fun x => x < k)).card = r := by
  classical
  by_cases hk : k ∈ J
  · simp [cls, hk] at h
  · simp only [cls, hk, ite_false] at h
    exact ⟨hk, Sum.inl.inj h⟩

theorem cls_inr {J : Finset ℕ} {k r : ℕ} (h : cls J k = Sum.inr r) : k ∈ J ∧ r = k := by
  classical
  by_cases hk : k ∈ J
  · simp only [cls, hk, ite_true] at h
    exact ⟨hk, (Sum.inr.inj h).symm⟩
  · simp [cls, hk] at h

theorem no_mark_between {J : Finset ℕ} {k k' : ℕ} (hkk : k ≤ k')
    (hc : (J.filter (fun x => x < k)).card = (J.filter (fun x => x < k')).card) (hk' : k' ∉ J) :
    ∀ j ∈ Finset.Icc k k', j ∉ J := by
  classical
  intro j hj hjJ
  rw [Finset.mem_Icc] at hj
  have hsub : J.filter (· < k) ⊆ J.filter (· < k') := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hkk⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hc.ge
  by_cases hjk : j = k'
  · exact hk' (hjk ▸ hjJ)
  · have : j ∈ J.filter (· < k') := by
      simp only [Finset.mem_filter]; exact ⟨hjJ, by omega⟩
    rw [← heq] at this
    simp only [Finset.mem_filter] at this
    omega

end AvoidTuple

set_option linter.unusedFintypeInType false in
/-- (A7a) at most `2|J_τ|+1` representative lengths. -/
theorem scale_reps {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    (h : (i : Fin m) → Ω i → ℤ → ℝ) (hh : ∀ i u y, 0 ≤ h i u y) (S : Finset (Fin m → ℤ))
    (c : Fin m → ℤ) (hc : c ∈ S) (τ : LabelTuple Ω) (e : ℕ) (J : Finset ℕ) {ι : Type}
    (ℓ : ι → ℕ) (Sz : ℕ) (hℓ : ∀ a, 1 ≤ ℓ a ∧ ℓ a ≤ Sz) (hSz : Sz ≤ 2 ^ e) :
    ∃ reps : Finset ℕ, reps.card ≤ 2 * J.card + 1 ∧
      (∀ U ∈ reps, 1 ≤ U ∧ U ≤ Sz ∧ ∃ a, ℓ a ≤ U) ∧
      ∀ a, ∃ U ∈ reps, ∀ y, labelProduct h c τ (ℓ a) y ≤
        2 * labelProduct h c τ U y +
          ∑ k ∈ Finset.range (e + 1) \ J, scaleOsc S h (2 ^ e) τ k y := by
  classical
  let rep : ℕ ⊕ ℕ → ℕ := fun γ =>
    Sum.elim (fun r => sInf {u | ∃ a, AvoidTuple.cls J (Nat.log 2 (ℓ a)) = Sum.inl r ∧ ℓ a = u})
      (fun k => min (2 ^ (k + 1)) Sz) γ
  let T : Finset (ℕ ⊕ ℕ) := (Finset.range (J.card + 1)).disjSum J
  have hkey : ∀ a, ∃ U, U = rep (AvoidTuple.cls J (Nat.log 2 (ℓ a))) ∧
      (1 ≤ U ∧ U ≤ Sz ∧ ∃ a', ℓ a' ≤ U) ∧
      ∀ y, labelProduct h c τ (ℓ a) y ≤ 2 * labelProduct h c τ U y +
          ∑ k ∈ Finset.range (e + 1) \ J, scaleOsc S h (2 ^ e) τ k y := by
    intro a
    obtain ⟨ha1, haS⟩ := hℓ a
    have hpow : 2 ^ Nat.log 2 (ℓ a) ≤ ℓ a := Nat.pow_log_le_self 2 (by omega)
    have hlt : ℓ a < 2 ^ (Nat.log 2 (ℓ a) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hle_e : Nat.log 2 (ℓ a) ≤ e := by
      have h1 : Nat.log 2 (ℓ a) ≤ Nat.log 2 (2 ^ e) := Nat.log_mono_right (haS.trans hSz)
      rwa [Nat.log_pow (by norm_num)] at h1
    have herr : ∀ y, 0 ≤ ∑ k ∈ Finset.range (e + 1) \ J, scaleOsc S h (2 ^ e) τ k y :=
      fun y => Finset.sum_nonneg fun k _ => AvoidLoss.scaleOsc_nonneg h S _ τ k y
    by_cases hkJ : Nat.log 2 (ℓ a) ∈ J
    · have hcls : AvoidTuple.cls J (Nat.log 2 (ℓ a)) = Sum.inr (Nat.log 2 (ℓ a)) := by
        simp [AvoidTuple.cls, hkJ]
      refine ⟨min (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz, by simp [rep, hcls], ⟨?_, min_le_right _ _,
        a, le_min hlt.le haS⟩, ?_⟩
      · exact le_min (Nat.one_le_two_pow) (by omega)
      · intro y
        have hU : ℓ a ≤ min (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz := le_min hlt.le haS
        have hmul := labelProduct_mul_le h hh c τ (ℓ a) _ hU y
        have hU2 : (min (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz : ℕ) ≤ 2 * ℓ a := by
          have : 2 ^ (Nat.log 2 (ℓ a) + 1) = 2 * 2 ^ Nat.log 2 (ℓ a) := by ring
          have := min_le_left (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz
          omega
        have hU2' : ((min (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz : ℕ) : ℝ) ≤ 2 * (ℓ a : ℝ) := by
          exact_mod_cast hU2
        have hP0 := AvoidTuple.labelProduct_nonneg' h hh c τ
          (min (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz) y
        have hℓpos : (0 : ℝ) < ℓ a := by exact_mod_cast ha1
        have h3 : (ℓ a : ℝ) * labelProduct h c τ (ℓ a) y ≤
            (ℓ a : ℝ) * (2 * labelProduct h c τ (min (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz) y) := by
          calc (ℓ a : ℝ) * labelProduct h c τ (ℓ a) y
              ≤ ((min (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz : ℕ) : ℝ) *
                  labelProduct h c τ (min (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz) y := hmul
            _ ≤ (2 * (ℓ a : ℝ)) * labelProduct h c τ (min (2 ^ (Nat.log 2 (ℓ a) + 1)) Sz) y :=
                mul_le_mul_of_nonneg_right hU2' hP0
            _ = _ := by ring
        have := le_of_mul_le_mul_left h3 hℓpos
        linarith [herr y]
    · obtain ⟨r, hr⟩ : ∃ r, AvoidTuple.cls J (Nat.log 2 (ℓ a)) = Sum.inl r :=
        ⟨(J.filter (fun x => x < Nat.log 2 (ℓ a))).card, by simp [AvoidTuple.cls, hkJ]⟩
      have hne : {u | ∃ a', AvoidTuple.cls J (Nat.log 2 (ℓ a')) = Sum.inl r ∧ ℓ a' = u}.Nonempty :=
        ⟨ℓ a, a, hr, rfl⟩
      obtain ⟨a₀, ha₀, hU⟩ := Nat.sInf_mem hne
      have hUdef : rep (AvoidTuple.cls J (Nat.log 2 (ℓ a))) = ℓ a₀ := by
        simp only [rep, hr, Sum.elim_inl]
        exact hU.symm
      have hUle : ℓ a₀ ≤ ℓ a := by
        have : sInf {u | ∃ a', AvoidTuple.cls J (Nat.log 2 (ℓ a')) = Sum.inl r ∧ ℓ a' = u} ≤
            ℓ a := Nat.sInf_le ⟨a, hr, rfl⟩
        rw [← hU] at this; exact this
      refine ⟨ℓ a₀, hUdef.symm, ⟨(hℓ a₀).1, (hℓ a₀).2, a₀, le_rfl⟩, ?_⟩
      intro y
      have hk0 := AvoidTuple.cls_inl ha₀
      have hk1 := AvoidTuple.cls_inl hr
      have hkle : Nat.log 2 (ℓ a₀) ≤ Nat.log 2 (ℓ a) := Nat.log_mono_right hUle
      have hnm := AvoidTuple.no_mark_between hkle (hk0.2.trans hk1.2.symm) hk1.1
      have hdiff := labelProduct_diff_le h S c hc τ e (ℓ a₀) (ℓ a) (hℓ a₀).1 hUle
        (haS.trans hSz) y
      have hsub : Finset.Icc (Nat.log 2 (ℓ a₀)) (Nat.log 2 (ℓ a)) ⊆ Finset.range (e + 1) \ J := by
        intro k hk
        rw [Finset.mem_sdiff, Finset.mem_range]
        exact ⟨by rw [Finset.mem_Icc] at hk; omega, hnm k hk⟩
      have hsum : ∑ k ∈ Finset.Icc (Nat.log 2 (ℓ a₀)) (Nat.log 2 (ℓ a)),
          scaleOsc S h (2 ^ e) τ k y ≤
          ∑ k ∈ Finset.range (e + 1) \ J, scaleOsc S h (2 ^ e) τ k y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
          AvoidLoss.scaleOsc_nonneg h S _ τ k y
      have hP0 := AvoidTuple.labelProduct_nonneg' h hh c τ (ℓ a₀) y
      have := (abs_le.1 (hdiff.trans hsum)).1
      linarith
  choose U hUeq hUprop hUbound using hkey
  refine ⟨(T.filter (fun γ => ∃ a, AvoidTuple.cls J (Nat.log 2 (ℓ a)) = γ)).image rep, ?_, ?_, ?_⟩
  · calc _ ≤ (T.filter (fun γ => ∃ a, AvoidTuple.cls J (Nat.log 2 (ℓ a)) = γ)).card :=
          Finset.card_image_le
      _ ≤ T.card := Finset.card_filter_le _ _
      _ = 2 * J.card + 1 := by
        simp only [T, Finset.card_disjSum, Finset.card_range]; ring
  · intro V hV
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hV
    obtain ⟨-, a, ha⟩ := Finset.mem_filter.1 hγ
    rw [← ha, ← hUeq a]
    exact hUprop a
  · intro a
    refine ⟨U a, ?_, hUbound a⟩
    rw [hUeq a]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨AvoidTuple.cls_mem J _, a, rfl⟩)

set_option linter.unusedFintypeInType false in
/-- (A7b) removing slot `i` by the change of variable `y = x + b_i n`. -/
theorem slot_removal {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    (h : (i : Fin m) → Ω i → ℤ → ℝ) (hh : ∀ i u y, 0 ≤ h i u y) (b : Fin m → ℤ)
    (τ : LabelTuple Ω) (i : Fin m) (B : Finset ℤ) (U : ℕ) (hU : 1 ≤ U) :
    ∑ x ∈ B, labelProduct h b τ U x ≤
      ∑ y ∈ enlarge B ((b i).natAbs * U), (τ i).elim 1 (fun u => h i u y) *
        labelProduct h (fun j => b j - b i) (Function.update τ i none) U y := by
  classical
  have _ := hU
  let F : ℕ → ℤ → ℝ := fun n y => (τ i).elim 1 (fun u => h i u y) *
    ∏ j, (Function.update τ i none j).elim 1 (fun u => h j u (y + (b j - b i) * n))
  have hF : ∀ n y, 0 ≤ F n y := by
    intro n y
    refine mul_nonneg ?_ (AvoidTuple.prod_nonneg_elim h hh _ (fun j => y + (b j - b i) * n))
    cases hi : τ i with
    | none => simp
    | some u => simpa using hh i u y
  have hprod : ∀ (x : ℤ) (n : ℕ), ∏ j, (τ j).elim 1 (fun u => h j u (x + b j * n)) =
      F n (x + b i * n) := by
    intro x n
    simp only [F]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun j => (τ j).elim 1 (fun u => h j u (x + b j * n))) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => (Function.update τ i none j).elim 1
          (fun u => h j u (x + b i * n + (b j - b i) * n))) (Finset.mem_univ i)]
    simp only [Function.update_self, Option.elim_none, one_mul]
    refine congrArg₂ (· * ·) rfl ?_
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    congr 1; ext u; congr 1; ring
  have hmem : ∀ n ∈ Finset.Icc 1 U, ∀ x ∈ B, x + b i * n ∈ enlarge B ((b i).natAbs * U) := by
    intro n hn x hx
    obtain ⟨-, hnU⟩ := Finset.mem_Icc.1 hn
    unfold enlarge
    refine Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_Icc.2 ?_⟩
    have habs : |b i * (n : ℤ)| ≤ (((b i).natAbs * U : ℕ) : ℤ) := by
      rw [abs_mul, Nat.abs_cast, Nat.cast_mul, Int.natCast_natAbs]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnU) (abs_nonneg _)
    have := abs_le.1 habs
    constructor <;> linarith [this.1, this.2]
  have hstep : ∀ n ∈ Finset.Icc 1 U, ∑ x ∈ B, F n (x + b i * n) ≤
      ∑ y ∈ enlarge B ((b i).natAbs * U), F n y := by
    intro n hn
    have : ∑ x ∈ B, F n (x + b i * n) = ∑ y ∈ B.image (fun x => x + b i * n), F n y := by
      rw [Finset.sum_image]
      intro x _ x' _ hxx
      simpa using hxx
    rw [this]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hF n y)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hmem n hn x hx
  have hL : ∑ x ∈ B, labelProduct h b τ U x =
      (U : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 U, ∑ x ∈ B, F n (x + b i * n) := by
    unfold labelProduct
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun x _ => hprod x n
  have hR : ∑ y ∈ enlarge B ((b i).natAbs * U), (τ i).elim 1 (fun u => h i u y) *
        labelProduct h (fun j => b j - b i) (Function.update τ i none) U y =
      (U : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 U, ∑ y ∈ enlarge B ((b i).natAbs * U), F n y := by
    unfold labelProduct
    have h1 : ∀ y, (τ i).elim 1 (fun u => h i u y) *
        ((U : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 U, ∏ j, (Function.update τ i none j).elim 1
          (fun u => h j u (y + (fun j => b j - b i) j * n))) =
        (U : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 U, F n y := by
      intro y
      simp only [F, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl (fun y _ => h1 y), ← Finset.mul_sum, Finset.sum_comm]
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (inv_nonneg.2 (Nat.cast_nonneg _))

set_option linter.unusedFintypeInType false in
/-- (A7d) embedding a window of integers in a prime cycle. -/
theorem cycle_embed {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    (h : (i : Fin m) → Ω i → ℤ → ℝ) (hh : ∀ i u y, 0 ≤ h i u y) (c : Fin m → ℤ)
    (τ : LabelTuple Ω) (B₀ B' : Finset ℤ) (Sz n₀ : ℕ) [NeZero n₀] (hSz : 1 ≤ Sz) (hSn : Sz ≤ n₀)
    (hpts : ∀ y ∈ B₀, ∀ n ∈ Finset.Icc 1 Sz, ∀ j, y + c j * n ∈ B')
    (hB₀ : B₀ ⊆ B') (hinj : Set.InjOn (fun z : ℤ => (z : ZMod n₀)) B') :
    (Sz : ℝ)⁻¹ * ∑ y ∈ B₀, ∑ n ∈ Finset.Icc 1 Sz,
        ∏ j, (τ j).elim 1 (fun u => h j u (y + c j * n)) ≤
      (n₀ : ℝ) ^ 2 / Sz * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ y : ZMod n₀, ∑ n : ZMod n₀,
        ∏ j, (τ j).elim 1 (fun u => cycleCopy B' n₀ (h j u) (y + (c j : ZMod n₀) * n))) := by
  classical
  have hn₀ : (n₀ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n₀
  have hSz0 : (Sz : ℝ) ≠ 0 := by exact_mod_cast (by omega : Sz ≠ 0)
  let G : ZMod n₀ → ZMod n₀ → ℝ := fun y n =>
    ∏ j, (τ j).elim 1 (fun u => cycleCopy B' n₀ (h j u) (y + (c j : ZMod n₀) * n))
  have hcc_nonneg : ∀ i u (z : ZMod n₀), 0 ≤ cycleCopy B' n₀ (h i u) z := by
    intro i u z
    unfold cycleCopy
    exact Finset.sum_nonneg fun z' _ => by split_ifs <;> simp [hh i u z']
  have hGnn : ∀ y n, 0 ≤ G y n := by
    intro y n
    refine Finset.prod_nonneg fun j _ => ?_
    cases hj : τ j with
    | none => simp
    | some u => simpa using hcc_nonneg j u _
  have hcc : ∀ (f : ℤ → ℝ) (z : ℤ), z ∈ B' → cycleCopy B' n₀ f ((z : ℤ) : ZMod n₀) = f z := by
    intro f z hz
    unfold cycleCopy
    rw [Finset.sum_eq_single z]
    · simp
    · intro z' hz' hne
      exact ite_eq_right_iff.2 fun heq => absurd (hinj hz' hz heq) hne
    · intro hz'
      exact absurd hz hz'
  have hterm : ∀ y ∈ B₀, ∀ n ∈ Finset.Icc 1 Sz,
      ∏ j, (τ j).elim 1 (fun u => h j u (y + c j * n)) = G (y : ZMod n₀) ((n : ℕ) : ZMod n₀) := by
    intro y hy n hn
    refine Finset.prod_congr rfl fun j _ => ?_
    cases hj : τ j with
    | none => simp
    | some u =>
      simp only [Option.elim_some]
      have := hcc (h j u) (y + c j * n) (hpts y hy n hn j)
      rw [← this]
      push_cast
      rfl
  have hinjn : ∀ n ∈ Finset.Icc 1 Sz, ∀ n' ∈ Finset.Icc 1 Sz,
      ((n : ℕ) : ZMod n₀) = ((n' : ℕ) : ZMod n₀) → n = n' := by
    intro n hn n' hn' hnn
    rw [Finset.mem_Icc] at hn hn'
    rw [ZMod.natCast_eq_natCast_iff'] at hnn
    rcases Nat.lt_or_ge n n₀ with h1 | h1 <;> rcases Nat.lt_or_ge n' n₀ with h2 | h2
    · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hnn
    · have : n' = n₀ := by omega
      subst this
      rw [Nat.mod_self, Nat.mod_eq_of_lt h1] at hnn
      omega
    · have : n = n₀ := by omega
      subst this
      rw [Nat.mod_self, Nat.mod_eq_of_lt h2] at hnn
      omega
    · omega
  have hLHS : ∑ y ∈ B₀, ∑ n ∈ Finset.Icc 1 Sz, ∏ j, (τ j).elim 1 (fun u => h j u (y + c j * n)) ≤
      ∑ y : ZMod n₀, ∑ n : ZMod n₀, G y n := by
    have e1 : ∑ y ∈ B₀, ∑ n ∈ Finset.Icc 1 Sz, ∏ j, (τ j).elim 1 (fun u => h j u (y + c j * n)) =
        ∑ p ∈ B₀ ×ˢ Finset.Icc 1 Sz, G (p.1 : ZMod n₀) ((p.2 : ℕ) : ZMod n₀) := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun n hn => hterm y hy n hn
    rw [e1]
    have e2 : ∑ p ∈ B₀ ×ˢ Finset.Icc 1 Sz, G (p.1 : ZMod n₀) ((p.2 : ℕ) : ZMod n₀) =
        ∑ q ∈ (B₀ ×ˢ Finset.Icc 1 Sz).image
          (fun p : ℤ × ℕ => ((p.1 : ZMod n₀), ((p.2 : ℕ) : ZMod n₀))), G q.1 q.2 := by
      rw [Finset.sum_image]
      intro p hp p' hp' hpp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hp'
      simp only [Prod.mk.injEq] at hpp
      exact Prod.ext (hinj (hB₀ hp.1) (hB₀ hp'.1) hpp.1) (hinjn _ hp.2 _ hp'.2 hpp.2)
    rw [e2]
    calc _ ≤ ∑ q : ZMod n₀ × ZMod n₀, G q.1 q.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun q _ _ => hGnn q.1 q.2)
      _ = _ := Fintype.sum_prod_type _
  have : (n₀ : ℝ) ^ 2 / Sz * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ y : ZMod n₀, ∑ n : ZMod n₀, G y n) =
      (Sz : ℝ)⁻¹ * ∑ y : ZMod n₀, ∑ n : ZMod n₀, G y n := by
    field_simp
  change _ ≤ (n₀ : ℝ) ^ 2 / Sz * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ y : ZMod n₀, ∑ n : ZMod n₀, G y n)
  rw [this]
  exact mul_le_mul_of_nonneg_left hLHS (inv_nonneg.2 (Nat.cast_nonneg _))

end MultilinearJumps

end
