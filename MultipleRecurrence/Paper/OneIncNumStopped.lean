module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1: the weight at stopped seeds
(C3b) The weight of the entries whose host is a stopped seed is at most `a₀ |P|`: stopped seeds
are covered by points with many updates, and the total size of the updates is bounded. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncNum

/-- Sum over a list, split by center. -/
private lemma sum_split (S : Finset ℤ) (f : Paper.Entry → ℝ) (L : List Paper.Entry)
    (h : ∀ a ∈ L, a.center ∈ S) :
    (L.map f).sum = ∑ x ∈ S, ((L.filter fun a => decide (a.center = x)).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hx := h a List.mem_cons_self
    have : ∀ x ∈ S, (((a :: L).filter fun a => decide (a.center = x)).map f).sum =
        (if a.center = x then f a else 0) +
          ((L.filter fun a => decide (a.center = x)).map f).sum := by
      intro x _
      by_cases hax : a.center = x <;> simp [hax]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← ih']
    simp [hx]

/-- Restricting the filter to stopped hosts decreases a nonnegative-weight sum. -/
private lemma filter_sum_le (st : Finset (Finset ℤ)) (x : ℤ) (L : List Paper.Entry)
    (hw : ∀ a ∈ L, 0 ≤ a.weight) :
    (((L.filter fun a => decide (a.host ∈ st)).filter fun a => decide (a.center = x)).map
        Paper.Entry.weight).sum ≤
      ((L.filter fun a => decide (a.center = x)).map Paper.Entry.weight).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have ha := hw a List.mem_cons_self
    by_cases h1 : a.host ∈ st <;> by_cases h2 : a.center = x <;>
      simp only [List.filter_cons, h1, h2, decide_true, decide_false, ite_true, ite_false,
        List.map_cons, List.sum_cons, Bool.false_eq_true] <;> linarith

/-- Counting: points covered by many updates. -/
private lemma count_le (P : Finset ℤ) (l : List (Update m)) :
    ∑ y ∈ P, ((l.filter fun up => decide (y ∈ up.J)).length : ℝ) ≤
      (l.map fun up => (up.J.card : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons up l ih =>
    have h1 : ∀ y ∈ P, (((up :: l).filter fun up => decide (y ∈ up.J)).length : ℝ) =
        (if y ∈ up.J then 1 else 0) + ((l.filter fun up => decide (y ∈ up.J)).length : ℝ) := by
      intro y _
      by_cases hy : y ∈ up.J
      · simp [hy]; ring
      · simp [hy]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have h2 : ∑ y ∈ P, (if y ∈ up.J then (1 : ℝ) else 0) ≤ up.J.card := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card (fun y hy => (Finset.mem_filter.1 hy).2)
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma stopped_card_le (hm : 1 ≤ m) (b : Fin m → ℤ) {C₀ a₀ pstar : ℝ} (hC₀ : 1 ≤ C₀)
    (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs) :
    (((P.filter fun x => ∃ I ∈ co.stopped, x ∈ I).card : ℕ) : ℝ) ≤ a₀ * P.card := by
  classical
  obtain ⟨-, hA, -, hsum, -⟩ := tolerances_spec hm hC₀ ha₀ ha₀1
  set U : Fin m → Finset ℤ := fun i => P.filter fun y =>
    tolT m C₀ a₀ (i + 1) + 1 ≤ ((co.allUps i).filter fun up => decide (y ∈ up.J)).length with hU
  have hcov : (P.filter fun x => ∃ I ∈ co.stopped, x ∈ I) ⊆ Finset.univ.biUnion U := by
    intro x hx
    obtain ⟨hxP, I, hI, hxI⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, hi⟩ := co.stopped_cover I hI x hxI
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hxP, hi⟩⟩
  have hbd : ∀ i : Fin m, ((U i).card : ℝ) ≤
      C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 / tolT m C₀ a₀ (i + 1) * P.card := by
    intro i
    have ha := (hA (i + 1) (by omega)).1
    have hTpos : (0 : ℝ) < tolT m C₀ a₀ (i + 1) := by
      have : (0 : ℝ) < m * C₀ ^ 2 / (a₀ * tolA m C₀ a₀ (i + 1) ^ 2) := by
        have : (0 : ℝ) < m := by exact_mod_cast hm
        positivity
      exact lt_of_lt_of_le this (Nat.le_ceil _)
    have h1 : ((U i).card : ℝ) * (tolT m C₀ a₀ (i + 1) + 1) ≤
        ∑ y ∈ U i, (((co.allUps i).filter fun up => decide (y ∈ up.J)).length : ℝ) := by
      have := Finset.card_nsmul_le_sum (U i)
        (fun y => (((co.allUps i).filter fun up => decide (y ∈ up.J)).length : ℝ))
        (((tolT m C₀ a₀ (i + 1) + 1 : ℕ)) : ℝ) (fun y hy => by
          have := (Finset.mem_filter.1 hy).2
          exact_mod_cast this)
      rw [nsmul_eq_mul] at this
      push_cast at this
      linarith
    have h2 : ∑ y ∈ U i, (((co.allUps i).filter fun up => decide (y ∈ up.J)).length : ℝ) ≤
        ∑ y ∈ P, (((co.allUps i).filter fun up => decide (y ∈ up.J)).length : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    have h3 := count_le P (co.allUps i)
    have h4 := co.size i
    rw [div_mul_eq_mul_div, le_div_iff₀ hTpos]
    have : (0 : ℝ) ≤ (U i).card := Nat.cast_nonneg _
    have h5 : ((U i).card : ℝ) * tolT m C₀ a₀ (i + 1) ≤
        ((U i).card : ℝ) * (tolT m C₀ a₀ (i + 1) + 1) := by nlinarith
    linarith
  have hsumF : ∑ i : Fin m, C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 / tolT m C₀ a₀ (i + 1) ≤ a₀ := by
    have e : ∑ i : Fin m, C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 / tolT m C₀ a₀ (i + 1) =
        ∑ i ∈ Finset.Icc 1 m, C₀ ^ 2 / tolA m C₀ a₀ i ^ 2 / tolT m C₀ a₀ i := by
      rw [Fin.sum_univ_eq_sum_range (fun i => C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 /
        tolT m C₀ a₀ (i + 1)) m]
      have := Finset.sum_Ico_eq_sum_range
        (fun i => C₀ ^ 2 / tolA m C₀ a₀ i ^ 2 / tolT m C₀ a₀ i) 1 (m + 1)
      rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) from rfl, this]
      simp [add_comm]
    rw [e]; exact hsum
  calc (((P.filter fun x => ∃ I ∈ co.stopped, x ∈ I).card : ℕ) : ℝ)
      ≤ ((Finset.univ.biUnion U).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
    _ ≤ ∑ i : Fin m, ((U i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ i : Fin m, C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 / tolT m C₀ a₀ (i + 1) * P.card :=
        Finset.sum_le_sum fun i _ => hbd i
    _ = (∑ i : Fin m, C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 / tolT m C₀ a₀ (i + 1)) * P.card := by
        rw [Finset.sum_mul]
    _ ≤ a₀ * P.card := by gcongr

end OneIncNum

open OneIncNum in
/-- (C3b) the weight at stopped seeds is at most `a₀ |P|`. -/
theorem stopped_weight_le (hm : 1 ≤ m) (b : Fin m → ℤ) {C₀ a₀ pstar : ℝ} (hC₀ : 1 ≤ C₀)
    (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs)
    (L : List Paper.Entry) (hsite : Paper.SiteCondition P L) (hc : ∀ a ∈ L, a.center ∈ P)
    (hhost : ∀ a ∈ L, a.center ∈ a.host) (hw : ∀ a ∈ L, 0 ≤ a.weight) :
    ((L.filter fun a => decide (a.host ∈ co.stopped)).map Paper.Entry.weight).sum ≤
      a₀ * P.card := by
  classical
  refine le_trans ?_ (stopped_card_le hm b hC₀ ha₀ ha₀1 co)
  rw [sum_split P _ _ (fun a ha => hc a (List.mem_of_mem_filter ha))]
  calc _ ≤ ∑ x ∈ P, (if x ∈ P.filter (fun x => ∃ I ∈ co.stopped, x ∈ I) then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun x hx => ?_
        by_cases hxU : x ∈ P.filter (fun x => ∃ I ∈ co.stopped, x ∈ I)
        · simp only [hxU, ↓reduceIte]
          exact le_trans (filter_sum_le co.stopped x L hw) (hsite x hx)
        · simp only [hxU, ↓reduceIte]
          have : ((L.filter fun a => decide (a.host ∈ co.stopped)).filter
              fun a => decide (a.center = x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha
            have hh := (List.mem_filter.1 ha)
            have h1 : a.host ∈ co.stopped := by simpa using hh.2
            intro hcx
            have hcx' : a.center = x := by simpa using hcx
            apply hxU
            refine Finset.mem_filter.2 ⟨hx, a.host, h1, ?_⟩
            rw [← hcx']; exact hhost a hh.1
          rw [this]; simp
    _ = _ := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
        simp

end MultilinearJumps

end
