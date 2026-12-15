module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Floor.Semiring
public import MultipleRecurrence.Paper.Basic
public import MultipleRecurrence.Paper.Subdivision

/-! # Discarding small sparse hosts

Lemma 4.1, Step 1 of `sources/Multilinear_Jumps_Standalone.tex` (lines 403–406): the total weight
of the entries hosted at sparse intervals (density below `e^{-p'}`) of size below `exp Q₀` is at
most `e^{-p'} (1 + Q₀ / log 2) |A|`, since dyadic intervals of one size are pairwise disjoint. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

variable {m : ℕ}

namespace SparseDiscard

theorem filter_sum_eq (L : List Paper.Entry) (p : Paper.Entry → Bool) :
    ((L.filter p).map Paper.Entry.weight).sum =
      (L.map fun a ↦ if p a = true then a.weight else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a = true
    · simp [h, ih]
    · simp [h, ih]

theorem card_eq_pow {A I : Finset ℤ} (hI : I ∈ dyadicGrid A) :
    I.card = 2 ^ Nat.log 2 I.card := by
  obtain ⟨k, hk⟩ := Subdivision.card_of_isDyadicIn (Subdivision.mem_dyadicGrid.1 hI).2
  rw [hk, Nat.log_pow (by norm_num)]

theorem fiber_card_le (A : Finset ℤ) (hA : Paper.IsDyadicRoot A) (T : Finset (Finset ℤ))
    (hT : T ⊆ dyadicGrid A) (k : ℕ) :
    ∑ I ∈ T.filter (fun I ↦ Nat.log 2 I.card = k), (I.card : ℝ) ≤ A.card := by
  set F := T.filter (fun I ↦ Nat.log 2 I.card = k) with hF
  have hFG : ∀ I ∈ F, I ∈ dyadicGrid A := fun I hI => hT (Finset.mem_filter.1 hI).1
  have hcard : ∀ I ∈ F, I.card = 2 ^ k := fun I hI => by
    rw [card_eq_pow (hFG I hI), (Finset.mem_filter.1 hI).2]
  have hdisj : ∀ I ∈ F, ∀ J ∈ F, I ≠ J → Disjoint I J := by
    intro I hI J hJ hne
    rcases dyadic_nested_or_disjoint A hA (hFG I hI) (hFG J hJ) with h | h | h
    · exact absurd (Finset.eq_of_subset_of_card_le h (by rw [hcard I hI, hcard J hJ])) hne
    · exact absurd (Finset.eq_of_subset_of_card_le h (by rw [hcard I hI, hcard J hJ])).symm hne
    · exact h
  have h1 : (F.biUnion id).card = ∑ I ∈ F, I.card := Finset.card_biUnion hdisj
  have h2 : (F.biUnion id).card ≤ A.card := by
    refine Finset.card_le_card ?_
    intro x hx
    obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.1 hx
    exact Subdivision.subset_of_isDyadicIn (Subdivision.mem_dyadicGrid.1 (hFG I hI)).2 hxI
  have : ((∑ I ∈ F, I.card : ℕ) : ℝ) ≤ A.card := by exact_mod_cast h1 ▸ h2
  simpa using this

theorem sum_card_le (A : Finset ℤ) (hA : Paper.IsDyadicRoot A) (S : Finset (Finset ℤ))
    (hS : S ⊆ dyadicGrid A) (N : ℕ) (hN : ∀ I ∈ S, Nat.log 2 I.card < N) :
    ∑ I ∈ S, (I.card : ℝ) ≤ N * A.card := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range N)
    (g := fun I ↦ Nat.log 2 I.card) (fun I hI => Finset.mem_range.2 (hN I hI))]
  calc _ ≤ ∑ _k ∈ Finset.range N, (A.card : ℝ) :=
        Finset.sum_le_sum fun k _ => fiber_card_le A hA S hS k
    _ = _ := by simp

end SparseDiscard

theorem discard_small_sparse (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ) (hA : Paper.IsDyadicRoot A)
    (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A) (hsite : Paper.SiteCondition A L)
    (p' Q₀ : ℝ) (hQ₀ : 0 ≤ Q₀) :
    ((L.filter fun a ↦ decide (density L a.host < Real.exp (-p') ∧
        (a.host.card : ℝ) < Real.exp Q₀)).map Paper.Entry.weight).sum ≤
      Real.exp (-p') * (1 + Q₀ / Real.log 2) * A.card := by
  have _ := hsite
  classical
  set P : Finset ℤ → Prop := fun I ↦ density L I < Real.exp (-p') ∧
    (I.card : ℝ) < Real.exp Q₀ with hP
  set S := (dyadicGrid A).filter P with hS
  have hhost : ∀ a ∈ L, a.host ∈ dyadicGrid A := fun a ha =>
    Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn (hL a ha).2.1, (hL a ha).2.1⟩
  have e1 : ((L.filter fun a ↦ decide (P a.host)).map Paper.Entry.weight).sum =
      ∑ I ∈ S, ((L.filter fun a ↦ decide (a.host = I)).map Paper.Entry.weight).sum := by
    rw [Subdivision.sum_filter_eq S Paper.Entry.host Paper.Entry.weight L,
      SparseDiscard.filter_sum_eq]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    have : a.host ∈ S ↔ P a.host := by
      rw [hS, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hhost a ha, h⟩⟩
    simp only [decide_eq_true_eq, this]
  have hexp : 0 ≤ Real.exp (-p') := (Real.exp_pos _).le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e2 : ∑ I ∈ S, ((L.filter fun a ↦ decide (a.host = I)).map Paper.Entry.weight).sum ≤
      Real.exp (-p') * ∑ I ∈ S, (I.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI => ?_
    obtain ⟨hIG, hIP⟩ := Finset.mem_filter.1 hI
    rw [← Subdivision.density_mul_card hIG]
    exact mul_le_mul_of_nonneg_right hIP.1.le (Nat.cast_nonneg _)
  set N := ⌊Q₀ / Real.log 2⌋₊ + 1 with hN
  have e3 : ∑ I ∈ S, (I.card : ℝ) ≤ N * A.card := by
    refine SparseDiscard.sum_card_le A hA S (Finset.filter_subset _ _) N fun I hI => ?_
    obtain ⟨hIG, hIP⟩ := Finset.mem_filter.1 hI
    have hc : (I.card : ℝ) = 2 ^ Nat.log 2 I.card := by
      exact_mod_cast SparseDiscard.card_eq_pow hIG
    have h1 : ((2 : ℝ) ^ Nat.log 2 I.card) < Real.exp Q₀ := hc ▸ hIP.2
    have h2 : (Nat.log 2 I.card : ℝ) * Real.log 2 < Q₀ := by
      have := Real.log_lt_log (by positivity) h1
      rwa [Real.log_pow, Real.log_exp] at this
    have h3 : (Nat.log 2 I.card : ℝ) ≤ Q₀ / Real.log 2 := by
      rw [le_div_iff₀ hlog]; exact h2.le
    have := Nat.le_floor h3
    omega
  have e4 : (N : ℝ) ≤ 1 + Q₀ / Real.log 2 := by
    have := Nat.floor_le (div_nonneg hQ₀ hlog.le)
    rw [hN]; push_cast; linarith
  have hAc : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  calc _ = ((L.filter fun a ↦ decide (P a.host)).map Paper.Entry.weight).sum := rfl
    _ ≤ Real.exp (-p') * ∑ I ∈ S, (I.card : ℝ) := e1 ▸ e2
    _ ≤ Real.exp (-p') * (N * A.card) := mul_le_mul_of_nonneg_left e3 hexp
    _ ≤ Real.exp (-p') * ((1 + Q₀ / Real.log 2) * A.card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e4 hAc) hexp
    _ = _ := by ring

end MultilinearJumps

end
