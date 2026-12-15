module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import MultipleRecurrence.Paper.OneIncreaseDefs
public import MultipleRecurrence.Paper.OneIncDyadic

/-! # Lemma 4.1: validity of the grouped entries
The entries grouped at `A` are valid entries of the dyadic root `A`, and satisfy the site
condition there; sums over `Fin L.length` are sums over lists. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncCost

theorem isDyadicIn_of_subset {P A I : Finset ℤ} (hA : Paper.IsDyadicIn P A)
    (hI : Paper.IsDyadicIn P I) (hsub : I ⊆ A) (hne : I.Nonempty) : Paper.IsDyadicIn A I := by
  obtain ⟨s, K, kA, jA, hP, hkA, hjA, rfl⟩ := hA
  obtain ⟨s', K', k, j, hP', hk, hj, rfl⟩ := hI
  have hss := Subdivision.dyadic_root_eq hP hP'
  subst hss
  have h1 : (s + (j : ℤ) * 2 ^ k) ≤ s + ((j : ℤ) + 1) * 2 ^ k - 1 := by
    have : (0 : ℤ) < 2 ^ k := by positivity
    nlinarith
  have hsub' := (Finset.Icc_subset_Icc_iff h1).1 hsub
  obtain ⟨hl, hr⟩ := hsub'
  have hlN : jA * 2 ^ kA ≤ j * 2 ^ k := by
    have : (jA : ℤ) * 2 ^ kA ≤ j * 2 ^ k := by linarith
    exact_mod_cast this
  have hrN : (j + 1) * 2 ^ k ≤ (jA + 1) * 2 ^ kA := by
    have : ((j : ℤ) + 1) * 2 ^ k ≤ (jA + 1) * 2 ^ kA := by linarith
    exact_mod_cast this
  have hkk : k ≤ kA := by
    by_contra hcon
    have hlt : kA < k := not_le.1 hcon
    have h2 : 2 ^ kA < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ kA = 2 ^ k * c := pow_dvd_pow 2 hkk
  have hc2 : c = 2 ^ (kA - k) := by
    have : 2 ^ kA = 2 ^ k * 2 ^ (kA - k) := by rw [← pow_add]; congr 1; omega
    have hp : 0 < 2 ^ k := by positivity
    exact Nat.eq_of_mul_eq_mul_left hp (hc.symm.trans this)
  have hj1 : jA * c ≤ j := by
    have : jA * c * 2 ^ k ≤ j * 2 ^ k := by rw [hc] at hlN; nlinarith
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have hj2 : j + 1 ≤ (jA + 1) * c := by
    have : (j + 1) * 2 ^ k ≤ (jA + 1) * c * 2 ^ k := by rw [hc] at hrN; nlinarith
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  refine ⟨s + jA * 2 ^ kA, kA, k, j - jA * c, by congr 1; ring, hkk, ?_, ?_⟩
  · rw [← hc2]; have := hj2; rw [add_mul, one_mul] at this; omega
  · have e : ((j - jA * c : ℕ) : ℤ) = (j : ℤ) - jA * c := by push_cast [Nat.cast_sub hj1]; ring
    have hc' : ((2 : ℤ) ^ kA) = 2 ^ k * c := by exact_mod_cast hc
    rw [e, hc']
    congr 1 <;> ring

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

theorem mem_groupEntries {Hs stopped : Finset (Finset ℤ)} {grp : Finset ℤ → Finset ℤ}
    {A : Finset ℤ} {a : Paper.Entry} :
    a ∈ groupEntries Hs stopped grp L A ↔
      a ∈ L ∧ a.host ∈ Hs ∧ a.host ∉ stopped ∧ grp a.host = A := by
  classical
  simp [groupEntries]

theorem group_isDyadicRoot (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) {A : Finset ℤ}
    (hA : A ∈ S3.co.groups) : Paper.IsDyadicRoot A := by
  obtain ⟨l, t, h⟩ := OneIncDyadic.exists_Icc_of_mem_dyadicGrid (S3.co.groups_sub A hA)
  exact ⟨l, t, h⟩

theorem group_subset (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) {A : Finset ℤ}
    (hA : A ∈ S3.co.groups) : A ⊆ P :=
  (Subdivision.mem_dyadicGrid.1 (S3.co.groups_sub A hA)).1

theorem group_valid (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    {A : Finset ℤ} (hA : A ∈ S3.co.groups) :
    ∀ a ∈ groupEntries S3.Hs S3.co.stopped S3.co.grp L A, a.IsValid b C₀ A := by
  intro a ha
  obtain ⟨haL, hHs, hst, hgrp⟩ := mem_groupEntries.1 ha
  obtain ⟨hc, hd, hadm, hw⟩ := hL a haL
  obtain ⟨-, hsub⟩ := S3.co.grp_mem a.host hHs hst
  rw [hgrp] at hsub
  have hAP := (Subdivision.mem_dyadicGrid.1 (S3.co.groups_sub A hA)).2
  have hx : a.center ∈ a.host := hadm.2.1
  exact ⟨hsub hx, isDyadicIn_of_subset hAP hd hsub ⟨_, hx⟩, hadm, hw⟩

theorem group_site (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    (hsite : Paper.SiteCondition P L) {A : Finset ℤ} (hA : A ∈ S3.co.groups) :
    Paper.SiteCondition A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A) := by
  intro x hx
  refine le_trans ?_ (hsite x (group_subset S3 hA hx))
  have e : (groupEntries S3.Hs S3.co.stopped S3.co.grp L A).filter
      (fun a => decide (a.center = x)) = L.filter fun a =>
        decide (a.center = x) &&
          decide (a.host ∈ S3.Hs ∧ a.host ∉ S3.co.stopped ∧ S3.co.grp a.host = A) := by
    unfold groupEntries; rw [List.filter_filter]
  rw [e, SparseDiscard.filter_sum_eq, SparseDiscard.filter_sum_eq]
  refine Subdivision.list_sum_le _ _ _ fun a ha => ?_
  have hw := (hL a ha).2.2.2
  by_cases h1 : a.host ∈ S3.Hs ∧ a.host ∉ S3.co.stopped ∧ S3.co.grp a.host = A <;>
    by_cases h2 : a.center = x <;> simp [h1, h2, hw.le]

/-- Sums over `Fin L.length` of a function of the entries are list sums. -/
theorem fin_sum_eq_list_sum (L : List Paper.Entry) (f : Paper.Entry → ℝ) :
    ∑ a : Fin L.length, f L[a] = (L.map f).sum := by
  have h : L.map f = List.ofFn fun a : Fin L.length => f L[a] :=
    List.ext_getElem (by simp) fun n h1 h2 => by simp
  rw [h, List.sum_ofFn]

end OneIncCost

end MultilinearJumps

end
