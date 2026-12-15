module

public import MultipleRecurrence.Analysis.FormalDescent
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith

/-! # The child counts of the formal descent

For the child `y(c) + (b_a - b_i) n_v` of a parent in slot `i`, in slot `a ≠ i`: the number `k` of
nonzero primary coefficients drops by `⌊k/r₀⌋` and the number `w` of nonzero auxiliary
coefficients becomes `w - ⌊w/r₀⌋ + 2` (for a fresh pair), where `r₀ = m - 1`. -/

@[expose] public section

namespace MultilinearJumps.Descent

namespace Counts

variable {t A m : ℕ}

theorem mem_block {α : Type*} {g j : ℕ} {l : List α} {x : α} (h : x ∈ block g j l) :
    ∃ p, ∃ hp : p < l.length, l[p] = x ∧ j * g ≤ p ∧ p < j * g + g := by
  unfold block at h
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 h
  simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop] at hq ⊢
  refine ⟨j * g + q, by omega, rfl, by omega, by omega⟩

theorem block_subset {α : Type*} (g j : ℕ) (l : List α) : block g j l ⊆ l :=
  fun _ hx => List.drop_subset _ _ (List.take_subset _ _ hx)

theorem block_nodup {α : Type*} (g j : ℕ) {l : List α} (hl : l.Nodup) : (block g j l).Nodup :=
  hl.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

theorem block_length {α : Type*} {g j : ℕ} {l : List α} (h : (j + 1) * g ≤ l.length) :
    (block g j l).length = g := by
  unfold block
  simp only [List.length_take, List.length_drop]
  rw [add_mul, one_mul] at h
  omega

theorem block_disjoint {α : Type*} {g j j' : ℕ} {l : List α} (hl : l.Nodup) (hj : j ≠ j')
    {x : α} (h1 : x ∈ block g j l) (h2 : x ∈ block g j' l) : False := by
  obtain ⟨p, hp, rfl, h1a, h1b⟩ := mem_block h1
  obtain ⟨p', hp', hx, h2a, h2b⟩ := mem_block h2
  have : p' = p := (hl.getElem_inj_iff.1 hx)
  subst this
  rcases Nat.lt_or_gt_of_ne hj with h | h
  · have := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega

theorem find_eq_some {α : Type*} (O : List α) (p : α → Bool) (a : α) (ha : a ∈ O) (hp : p a = true)
    (h : ∀ x ∈ O, p x = true → x = a) : O.find? p = some a := by
  induction O with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hx : p x = true
    · rw [List.find?_cons_of_pos hx, h x (by simp) hx]
    · rw [List.find?_cons_of_neg hx]
      have hax : a ≠ x := fun e => hx (e ▸ hp)
      exact ih (by simpa [hax] using ha) (fun y hy hpy => h y (by simp [hy]) hpy)

theorem length_others (i : Fin m) : (others i).length = m - 1 := by
  unfold others
  rw [Finset.length_sort, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem mem_others {i a : Fin m} : a ∈ others i ↔ a ≠ i := by
  unfold others
  rw [Finset.mem_sort]
  simp

theorem nodup_others (i : Fin m) : (others i).Nodup := Finset.sort_nodup _ _

theorem idxOf_lt {i a : Fin m} (h : a ≠ i) : (others i).idxOf a < m - 1 := by
  rw [← length_others i]
  exact List.idxOf_lt_length_iff.2 (mem_others.2 h)

theorem factor_eq_zero_iff {ι : Type*} [DecidableEq ι] (b : Fin m → ℤ) (hb : Function.Injective b)
    (i a : Fin m) (hai : a ≠ i) (G : Fin m → List ι) (l : ι)
    (hG : l ∈ G a → (others i).find? (fun a' => decide (l ∈ G a')) = some a) :
    factor b i a ((others i).find? (fun a' => decide (l ∈ G a'))) = 0 ↔ l ∈ G a := by
  have hne : ∀ x y : Fin m, x ≠ y → ((b x - b y : ℤ) : ℚ) ≠ 0 := fun x y hxy => by
    have : b x - b y ≠ 0 := sub_ne_zero.2 (fun e => hxy (hb e))
    exact_mod_cast this
  generalize ho : (others i).find? (fun a' => decide (l ∈ G a')) = o
  rw [ho] at hG
  cases o with
  | none =>
    simp only [factor, one_ne_zero, false_iff]
    intro h; simpa using hG h
  | some a' =>
    have h1 := List.find?_some ho
    have h2 := mem_others.1 (List.mem_of_find?_eq_some ho)
    simp only [decide_eq_true_eq] at h1
    by_cases haa : a' = a
    · subst haa
      simp only [factor, iff_true, h1]
      rw [div_self (hne _ _ hai)]; simp
    · have : ¬ l ∈ G a := fun h => haa (Option.some.inj ((hG h).symm.trans rfl)).symm
      simp only [factor, this, iff_false]
      have h3 := hne a' i h2
      have h4 := hne a' a haa
      intro h0
      have h5 := sub_eq_zero.1 h0
      rw [eq_comm, div_eq_one_iff_eq h3] at h5
      apply h4
      push_cast at h5 ⊢
      linarith

theorem find_group {ι : Type*} [DecidableEq ι] {i a : Fin m} (hai : a ≠ i) (s : List ι)
    (hs : s.Nodup) (g : ℕ) (l : ι) (hl : l ∈ block g ((others i).idxOf a) s) :
    (others i).find? (fun a' => decide (l ∈ (fun a' => if a' = i then [] else
      block g ((others i).idxOf a') s) a')) = some a := by
  apply find_eq_some _ _ a (mem_others.2 hai)
  · simp [hai, hl]
  · intro x hx hpx
    have hxi := mem_others.1 hx
    simp only [hxi, ite_false, decide_eq_true_eq] at hpx
    by_contra hxa
    refine block_disjoint hs ?_ hpx hl
    intro e
    exact hxa ((List.idxOf_inj hx).1 e)

end Counts

open Counts

section

variable {t A m : ℕ}

private theorem group_prim_eq (c : FormalVec t A) (i : Fin m) :
    groupPrim c i = fun a' => if a' = i then [] else
      block (kCount c / (m - 1)) ((others i).idxOf a') (primSupp c) := rfl

private theorem group_aux_eq (c : FormalVec t A) (i : Fin m) :
    groupAux c i = fun a' => if a' = i then [] else
      block (wCount c / (m - 1)) ((others i).idxOf a') (auxSupp c) := rfl

private theorem primSupp_nodup (c : FormalVec t A) : (primSupp c).Nodup := Finset.sort_nodup _ _
private theorem auxSupp_nodup (c : FormalVec t A) : (auxSupp c).Nodup := Finset.sort_nodup _ _

private theorem mem_primSupp {c : FormalVec t A} {l : Fin t} : l ∈ primSupp c ↔ c.prim l ≠ 0 := by
  unfold primSupp; rw [Finset.mem_sort]; simp

private theorem mem_auxSupp {c : FormalVec t A} {l : Fin A} : l ∈ auxSupp c ↔ c.aux l ≠ 0 := by
  unfold auxSupp; rw [Finset.mem_sort]; simp

private theorem kCount_eq (c : FormalVec t A) :
    kCount c = (Finset.univ.filter fun l => c.prim l ≠ 0).card := by
  unfold kCount primSupp; rw [Finset.length_sort]

private theorem wCount_eq (c : FormalVec t A) :
    wCount c = (Finset.univ.filter fun l => c.aux l ≠ 0).card := by
  unfold wCount auxSupp; rw [Finset.length_sort]

private theorem groupPrim_length (c : FormalVec t A) {i a : Fin m} (hai : a ≠ i) :
    (groupPrim c i a).length = kCount c / (m - 1) := by
  simp only [groupPrim, hai, ite_false]
  apply block_length
  have h1 := idxOf_lt hai
  have h2 : (m - 1) * (kCount c / (m - 1)) ≤ kCount c := Nat.mul_div_le _ _
  have h3 : ((others i).idxOf a + 1) * (kCount c / (m - 1)) ≤ (m - 1) * (kCount c / (m - 1)) :=
    Nat.mul_le_mul_right _ h1
  exact h3.trans h2

private theorem groupAux_length (c : FormalVec t A) {i a : Fin m} (hai : a ≠ i) :
    (groupAux c i a).length = wCount c / (m - 1) := by
  simp only [groupAux, hai, ite_false]
  apply block_length
  have h1 := idxOf_lt hai
  have h2 : (m - 1) * (wCount c / (m - 1)) ≤ wCount c := Nat.mul_div_le _ _
  have h3 : ((others i).idxOf a + 1) * (wCount c / (m - 1)) ≤ (m - 1) * (wCount c / (m - 1)) :=
    Nat.mul_le_mul_right _ h1
  exact h3.trans h2

private theorem groupPrim_subset (c : FormalVec t A) (i a : Fin m) :
    groupPrim c i a ⊆ primSupp c := by
  unfold groupPrim; split_ifs
  · simp
  · exact block_subset _ _ _

private theorem groupAux_subset (c : FormalVec t A) (i a : Fin m) :
    groupAux c i a ⊆ auxSupp c := by
  unfold groupAux; split_ifs
  · simp
  · exact block_subset _ _ _

private theorem groupPrim_nodup (c : FormalVec t A) (i a : Fin m) : (groupPrim c i a).Nodup := by
  unfold groupPrim; split_ifs
  · simp
  · exact block_nodup _ _ (primSupp_nodup c)

private theorem groupAux_nodup (c : FormalVec t A) (i a : Fin m) : (groupAux c i a).Nodup := by
  unfold groupAux; split_ifs
  · simp
  · exact block_nodup _ _ (auxSupp_nodup c)

private theorem child_prim_ne (b : Fin m → ℤ) (hb : Function.Injective b) (c : FormalVec t A)
    (i a : Fin m) (hai : a ≠ i) (z₁ z₂ : Fin A) (v : ℕ) (l : Fin t) :
    (child b c i a z₁ z₂ v).prim l ≠ 0 ↔ c.prim l ≠ 0 ∧ l ∉ groupPrim c i a := by
  have key := factor_eq_zero_iff b hb i a hai (groupPrim c i) l (by
    intro hl
    have hl' : l ∈ block (kCount c / (m - 1)) ((others i).idxOf a) (primSupp c) := by
      simpa [groupPrim, hai] using hl
    exact find_group hai (primSupp c) (primSupp_nodup c) _ l hl')
  simp only [child, mul_ne_zero_iff, ne_eq]
  unfold primOwner
  rw [key]

private theorem child_aux_ne (b : Fin m → ℤ) (hb : Function.Injective b) (c : FormalVec t A)
    (i a : Fin m) (hai : a ≠ i) (z₁ z₂ : Fin A) (hz : z₁ ≠ z₂) (hz₁ : c.aux z₁ = 0)
    (hz₂ : c.aux z₂ = 0) (v : ℕ) (hv : 1 ≤ v) (l : Fin A) :
    (child b c i a z₁ z₂ v).aux l ≠ 0 ↔
      (c.aux l ≠ 0 ∧ l ∉ groupAux c i a) ∨ l = z₁ ∨ l = z₂ := by
  have hne : ((b a - b i : ℤ) : ℚ) ≠ 0 := by
    have : b a - b i ≠ 0 := sub_ne_zero.2 (fun e => hai (hb e))
    exact_mod_cast this
  have key := factor_eq_zero_iff b hb i a hai (groupAux c i) l (by
    intro hl
    have hl' : l ∈ block (wCount c / (m - 1)) ((others i).idxOf a) (auxSupp c) := by
      simpa [groupAux, hai] using hl
    exact find_group hai (auxSupp c) (auxSupp_nodup c) _ l hl')
  have hne' : (b a : ℚ) - b i ≠ 0 := by push_cast at hne; exact hne
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  by_cases h1 : l = z₁
  · subst h1
    have : auxOwner c i l = none := by
      unfold auxOwner
      rw [List.find?_eq_none]
      intro x hx
      have := groupAux_subset c i x
      simp only [decide_eq_true_eq]
      intro hm
      exact (mem_auxSupp.1 (this hm)) hz₁
    simp [child, this, factor, hz₁, hz, hne']
  · by_cases h2 : l = z₂
    · subst h2
      have : auxOwner c i l = none := by
        unfold auxOwner
        rw [List.find?_eq_none]
        intro x hx
        have := groupAux_subset c i x
        simp only [decide_eq_true_eq]
        intro hm
        exact (mem_auxSupp.1 (this hm)) hz₂
      simp [child, this, factor, hz₂, hz.symm, hv', hne']
    · have : (child b c i a z₁ z₂ v).aux l = c.aux l * factor b i a (auxOwner c i l) := by
        simp [child, h1, h2]
      rw [this, mul_ne_zero_iff]
      unfold auxOwner
      simp only [ne_eq, key]
      simp [h1, h2]

end

variable {t A m : ℕ}

theorem child_kCount (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m) (c : FormalVec t A)
    (i a : Fin m) (hai : a ≠ i) (z₁ z₂ : Fin A) (v : ℕ) :
    kCount (child b c i a z₁ z₂ v) = kCount c - kCount c / (m - 1) := by
  have _ := hm
  have hset : (Finset.univ.filter fun l => (child b c i a z₁ z₂ v).prim l ≠ 0) =
      (Finset.univ.filter fun l => c.prim l ≠ 0) \ (groupPrim c i a).toFinset := by
    ext l
    simp [child_prim_ne b hb c i a hai z₁ z₂ v l]
  rw [kCount_eq, hset, Finset.card_sdiff_of_subset, ← kCount_eq,
    List.toFinset_card_of_nodup (groupPrim_nodup c i a), groupPrim_length c hai]
  intro l hl
  have := mem_primSupp.1 (groupPrim_subset c i a (List.mem_toFinset.1 hl))
  simp [this]

theorem child_wCount (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m) (c : FormalVec t A)
    (i a : Fin m) (hai : a ≠ i) (z₁ z₂ : Fin A) (hz : z₁ ≠ z₂) (hz₁ : c.aux z₁ = 0)
    (hz₂ : c.aux z₂ = 0) (v : ℕ) (hv : 1 ≤ v) :
    wCount (child b c i a z₁ z₂ v) = wCount c - wCount c / (m - 1) + 2 := by
  have _ := hm
  have hset : (Finset.univ.filter fun l => (child b c i a z₁ z₂ v).aux l ≠ 0) =
      ((Finset.univ.filter fun l => c.aux l ≠ 0) \ (groupAux c i a).toFinset) ∪ {z₁, z₂} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
      child_aux_ne b hb c i a hai z₁ z₂ hz hz₁ hz₂ v hv l]
  have hsub : (groupAux c i a).toFinset ⊆ (Finset.univ.filter fun l => c.aux l ≠ 0) := by
    intro l hl
    have := mem_auxSupp.1 (groupAux_subset c i a (List.mem_toFinset.1 hl))
    simp [this]
  have hdis : Disjoint ((Finset.univ.filter fun l => c.aux l ≠ 0) \ (groupAux c i a).toFinset)
      {z₁, z₂} := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hl hl'
    rcases hl' with rfl | rfl
    · exact hl.1 hz₁
    · exact hl.1 hz₂
  rw [wCount_eq, hset, Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hsub,
    ← wCount_eq, List.toFinset_card_of_nodup (groupAux_nodup c i a), groupAux_length c hai,
    Finset.card_pair hz]

end MultilinearJumps.Descent

end
