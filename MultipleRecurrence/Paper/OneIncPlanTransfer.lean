module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncreaseDefs
public import MultipleRecurrence.Paper.OneIncDyadic
public import MultipleRecurrence.Paper.OneIncCostBasic

/-! # Lemma 4.1: applying `transfer` in every kept group (C8)

In each kept group `A`, apply Proposition `transfer` with `ξ = a₀ / (T_* + 1)`; the bounds add up to
at most `a₀ |P|` by the mass bound. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlan

/-- Re-indexing a filtered list: sums over `Fin L.length` restricted by a predicate are sums over
the indices of the filtered list. -/
theorem filter_reindex {α : Type} (L : List α) (p : α → Prop) [DecidablePred p] (l : List α)
    (h : l = L.filter fun x => decide (p x)) :
    ∃ e : Fin l.length → Fin L.length, (∀ k, L[e k] = l[k]) ∧
      ∀ H : Fin L.length → ℝ, ∑ a : Fin L.length, (if p L[a] then H a else 0) = ∑ k, H (e k) := by
  induction L generalizing l with
  | nil =>
    subst h
    exact ⟨fun k => k.elim0, fun k => k.elim0, fun H => by
      rw [Finset.sum_eq_zero (fun k _ => k.elim0), Finset.sum_eq_zero (fun k _ => k.elim0)]⟩
  | cons x L ih =>
    by_cases hp : p x
    · rw [List.filter_cons_of_pos (by simpa using hp)] at h
      subst h
      obtain ⟨e', he1, he2⟩ := ih (L.filter fun x => decide (p x)) rfl
      refine ⟨Fin.cases 0 (fun k => (e' k).succ), ?_, ?_⟩
      · intro k
        refine Fin.cases ?_ ?_ k
        · simp
        · intro k; simpa using he1 k
      · intro H
        have := he2 (fun a => H a.succ)
        refine (Fin.sum_univ_succ (n := L.length) _).trans ?_
        refine Eq.trans ?_ (Fin.sum_univ_succ (n := (L.filter fun x => decide (p x)).length) _).symm
        simp only [Fin.cases_zero, Fin.cases_succ, List.getElem_cons_zero, hp, ite_true,
          Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ, Fin.val_zero] at this ⊢
        rw [this]
    · rw [List.filter_cons_of_neg (by simpa using hp)] at h
      obtain ⟨e', he1, he2⟩ := ih l h
      refine ⟨fun k => (e' k).succ, fun k => by simpa using he1 k, fun H => ?_⟩
      have := he2 (fun a => H a.succ)
      refine (Fin.sum_univ_succ (n := L.length) _).trans ?_
      simp only [Fin.getElem_fin, List.getElem_cons_zero, hp, ite_false, zero_add,
        List.getElem_cons_succ, Fin.val_succ, Fin.val_zero] at this ⊢
      rw [this]

variable {C₀ a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {b : Fin m → ℤ}
  {Hs : Finset (Finset ℤ)}

theorem group_valid (co : ChainOutcome b C₀ a₀ pstar P v Hs) (L : List Paper.Entry)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) {A : Finset ℤ} (hA : A ∈ co.groups) :
    ∀ a ∈ groupEntries Hs co.stopped co.grp L A, a.IsValid b C₀ A := by
  intro a ha
  obtain ⟨haL, hHs, hst, hgrp⟩ := OneIncCost.mem_groupEntries.1 ha
  obtain ⟨hc, hd, hadm, hw⟩ := hL a haL
  obtain ⟨-, hsub⟩ := co.grp_mem a.host hHs hst
  rw [hgrp] at hsub
  have hAP := (Subdivision.mem_dyadicGrid.1 (co.groups_sub A hA)).2
  have hx : a.center ∈ a.host := hadm.2.1
  exact ⟨hsub hx, OneIncCost.isDyadicIn_of_subset hAP hd hsub ⟨_, hx⟩, hadm, hw⟩

theorem group_site (co : ChainOutcome b C₀ a₀ pstar P v Hs) (L : List Paper.Entry)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) {A : Finset ℤ}
    (hA : A ∈ co.groups) :
    Paper.SiteCondition A (groupEntries Hs co.stopped co.grp L A) := by
  intro x hx
  have hAP : A ⊆ P := (Subdivision.mem_dyadicGrid.1 (co.groups_sub A hA)).1
  refine le_trans ?_ (hsite x (hAP hx))
  have e : (groupEntries Hs co.stopped co.grp L A).filter
      (fun a => decide (a.center = x)) = L.filter fun a =>
        decide (a.center = x) &&
          decide (a.host ∈ Hs ∧ a.host ∉ co.stopped ∧ co.grp a.host = A) := by
    unfold groupEntries; rw [List.filter_filter]
  rw [e, SparseDiscard.filter_sum_eq, SparseDiscard.filter_sum_eq]
  refine Subdivision.list_sum_le _ _ _ fun a ha => ?_
  have hw := (hL a ha).2.2.2
  by_cases h1 : a.host ∈ Hs ∧ a.host ∉ co.stopped ∧ co.grp a.host = A <;>
    by_cases h2 : a.center = x <;> simp [h1, h2, hw.le]

theorem sum_good_card_le (co : ChainOutcome b C₀ a₀ pstar P v Hs) (good : Finset (Finset ℤ))
    (hgood : good ⊆ co.groups) :
    ∑ A ∈ good, (A.card : ℝ) ≤ (oiTstar m C₀ a₀ + 1) * P.card := by
  classical
  have h1 : ∀ A ∈ good, (A.card : ℝ) = ∑ y ∈ P, if y ∈ A then (1 : ℝ) else 0 := by
    intro A hA
    have hAP : A ⊆ P := (Subdivision.mem_dyadicGrid.1 (co.groups_sub A (hgood hA))).1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hAP]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have : ∀ y ∈ P, (∑ A ∈ good, if y ∈ A then (1 : ℝ) else 0) ≤ oiTstar m C₀ a₀ + 1 := by
    intro y _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    refine le_trans ?_ (co.mass y)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hgood)
  calc _ ≤ ∑ y ∈ P, (oiTstar m C₀ a₀ + 1 : ℝ) := Finset.sum_le_sum this
    _ = _ := by simp [mul_comm]; ring

end OneIncPlan

set_option linter.unusedVariables false in
/-- (C8) apply `transfer` in every kept group, with `ξ = a₀/(T_*+1)`: the sum of the bounds is at
most `a₀|P|`, by (mass).  `R` is the `transfer` constant for `(q, K, ξ)`. -/
theorem apply_transfer (b : Fin m → ℤ) (C₀ : ℝ) (hT : TransferStatement b C₀) (hm : 2 ≤ m)
    (hinj : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) (h8 : 8 * (Paper.bStar b : ℝ) ≤ C₀) :
    ∃ Ct : ℕ, ∀ (q K ξ : ℝ), 2 ≤ q → 1 ≤ K → 0 < ξ → ξ < 1 →
      ∃ R : ℝ, 1 ≤ R ∧ R ≤ (2 + q + K + ξ⁻¹) ^ Ct ∧
      ∀ {a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {Hs : Finset (Finset ℤ)}
        (co : ChainOutcome b C₀ a₀ pstar P v Hs) (hξ : ξ * (oiTstar m C₀ a₀ + 1) ≤ a₀)
        (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L)
        (mo : ModelOutcome b C₀ a₀ pstar P v Hs co q K L)
        (hdens : ∀ A ∈ mo.good, ∀ I ∈ Paper.occupiedHosts (groupEntries Hs co.stopped co.grp L A),
          max (density (groupEntries Hs co.stopped co.grp L A) I) ((I.card : ℝ)⁻¹) ≤ 1 / R),
      ∃ Mf : Finset ℤ → ℕ, (∀ A ∈ mo.good, 1 ≤ Mf A ∧ (Mf A : ℝ) ≤ R) ∧
        ∀ lens : Fin L.length → ℕ,
          (∀ a, (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧ co.grp L[a].host ∈ mo.good) →
            L[a].len ≤ lens a ∧
            lens a ≤ (subdivisionHost (co.grp L[a].host)
              (groupEntries Hs co.stopped co.grp L (co.grp L[a].host))
              (Mf (co.grp L[a].host)) L[a]).card ∧
            ∀ i, L[a].center + b i * lens a ∈ co.grp L[a].host) →
          ∑ a : Fin L.length, (if L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧
              co.grp L[a].host ∈ mo.good then L[a].weight *
              |Paper.intAverage b (mo.W (co.grp L[a].host)).W L[a].len L[a].center -
                Paper.intAverage b (mo.W (co.grp L[a].host)).W (lens a) L[a].center| else 0) ≤
            a₀ * P.card := by
  classical
  obtain ⟨Ct, hCt⟩ := hT hm hinj hb0 h8
  refine ⟨Ct, fun q K ξ hq hK hξ0 hξ1 => ?_⟩
  obtain ⟨R, hR1, hRle, hR⟩ := hCt q K ξ hq hK hξ0 hξ1
  refine ⟨R, hR1, hRle, ?_⟩
  intro a₀ pstar P v Hs co hξ L hL hsite mo hdens
  -- the transfer in each kept group
  have key : ∀ A : Finset ℤ, ∃ M : ℕ, A ∈ mo.good → (1 ≤ M ∧ (M : ℝ) ≤ R ∧
      ∀ Lsel : Fin (groupEntries Hs co.stopped co.grp L A).length → ℕ,
      (∀ a : Fin (groupEntries Hs co.stopped co.grp L A).length,
        (groupEntries Hs co.stopped co.grp L A)[a].len ≤ Lsel a ∧
        Lsel a ≤ (subdivisionHost A (groupEntries Hs co.stopped co.grp L A) M
          (groupEntries Hs co.stopped co.grp L A)[a]).card ∧
        ∀ i, (groupEntries Hs co.stopped co.grp L A)[a].center + b i * Lsel a ∈ A) →
      ∑ a : Fin (groupEntries Hs co.stopped co.grp L A).length,
        (groupEntries Hs co.stopped co.grp L A)[a].weight *
        |Paper.intAverage b (mo.W A).W (groupEntries Hs co.stopped co.grp L A)[a].len
            (groupEntries Hs co.stopped co.grp L A)[a].center -
          Paper.intAverage b (mo.W A).W (Lsel a)
            (groupEntries Hs co.stopped co.grp L A)[a].center| ≤ ξ * A.card) := by
    intro A
    by_cases hA : A ∈ mo.good
    · have hAg : A ∈ co.groups := mo.good_sub hA
      obtain ⟨l, t, hAeq⟩ := OneIncDyadic.exists_Icc_of_mem_dyadicGrid (co.groups_sub A hAg)
      have hval := OneIncPlan.group_valid co L hL hAg
      have hsit := OneIncPlan.group_site co L hL hsite hAg
      have hdA := hdens A hA
      have hHb := mo.Hbound A hA
      subst hAeq
      obtain ⟨M, hM1, hMR, hM⟩ := hR (mo.W (Finset.Icc l (l + 2 ^ t - 1))) l t hHb
        (groupEntries Hs co.stopped co.grp L (Finset.Icc l (l + 2 ^ t - 1))) hval hsit hdA
      exact ⟨M, fun _ => ⟨hM1, hMR, hM⟩⟩
    · exact ⟨1, fun h => absurd h hA⟩
  choose Mf hMf using key
  refine ⟨Mf, fun A hA => ⟨(hMf A hA).1, (hMf A hA).2.1⟩, ?_⟩
  intro lens hlens
  -- split the sum by groups
  set F : Fin L.length → ℝ := fun a => L[a].weight *
    |Paper.intAverage b (mo.W (co.grp L[a].host)).W L[a].len L[a].center -
      Paper.intAverage b (mo.W (co.grp L[a].host)).W (lens a) L[a].center| with hF
  have hsplit : ∀ a : Fin L.length, (if L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧
      co.grp L[a].host ∈ mo.good then F a else 0) =
      ∑ A ∈ mo.good, if (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧ co.grp L[a].host = A)
        then F a else 0 := by
    intro a
    by_cases h1 : L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped
    · simp only [h1.1, h1.2, true_and, not_false_eq_true]
      rw [Finset.sum_ite_eq]
    · have : ¬ (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧ co.grp L[a].host ∈ mo.good) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp only [this, ite_false]
      refine (Finset.sum_eq_zero fun A _ => ?_).symm
      have : ¬ (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧ co.grp L[a].host = A) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp only [this, ite_false]
  have hgrp : ∀ A ∈ mo.good, ∑ a : Fin L.length, (if (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧
      co.grp L[a].host = A) then F a else 0) ≤ ξ * A.card := by
    intro A hA
    obtain ⟨hM1, hMR, hM⟩ := hMf A hA
    obtain ⟨e, he1, he2⟩ := OneIncPlan.filter_reindex L
      (fun a : Paper.Entry => a.host ∈ Hs ∧ a.host ∉ co.stopped ∧ co.grp a.host = A)
      (groupEntries Hs co.stopped co.grp L A) (by unfold groupEntries; congr)
    have hmem : ∀ k, L[e k] ∈ L ∧ L[e k].host ∈ Hs ∧ L[e k].host ∉ co.stopped ∧
        co.grp L[e k].host = A := by
      intro k
      rw [he1 k]
      exact OneIncCost.mem_groupEntries.1 (List.getElem_mem _)
    rw [he2 F]
    have := hM (fun k => lens (e k)) (by
      intro k
      obtain ⟨-, h1, h2, h3⟩ := hmem k
      have := hlens (e k) ⟨h1, h2, h3 ▸ hA⟩
      rw [h3, he1 k] at this
      simpa only [he1 k] using this)
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF]
    have hg : co.grp (groupEntries Hs co.stopped co.grp L A)[k].host = A := by
      have := (hmem k).2.2.2
      rwa [he1 k] at this
    rw [he1 k, hg]
  calc ∑ a : Fin L.length, (if L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧
          co.grp L[a].host ∈ mo.good then F a else 0)
      = ∑ a : Fin L.length, ∑ A ∈ mo.good, if (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧
          co.grp L[a].host = A) then F a else 0 := Finset.sum_congr rfl fun a _ => hsplit a
    _ = ∑ A ∈ mo.good, ∑ a : Fin L.length, if (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧
          co.grp L[a].host = A) then F a else 0 := Finset.sum_comm
    _ ≤ ∑ A ∈ mo.good, ξ * A.card := Finset.sum_le_sum hgrp
    _ = ξ * ∑ A ∈ mo.good, (A.card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ ξ * ((oiTstar m C₀ a₀ + 1) * P.card) :=
        mul_le_mul_of_nonneg_left (OneIncPlan.sum_good_card_le co mo.good mo.good_sub) hξ0.le
    _ = (ξ * (oiTstar m C₀ a₀ + 1)) * P.card := by ring
    _ ≤ a₀ * P.card := mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg _)

end MultilinearJumps

end
