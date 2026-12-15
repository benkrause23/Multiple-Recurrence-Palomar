module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildFate

/-! # Lemma 4.1, Steps 4-5: ordering, destinations and collections of the plan

The fields `ordered`, `moved_between`, `moved_collection` and `dense_kept` of the plan with
fates `planFate`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

theorem result_kept {e e' : Paper.Entry} (h : e' ∈ Paper.Fate.kept.result b e) : e' = e := by
  simp only [Paper.Fate.result, Option.mem_def, Option.some.injEq] at h
  exact h.symm

theorem result_moved {e e' : Paper.Entry} {J : Finset ℤ}
    (h : e' ∈ (Paper.Fate.moved J).result b e) : e'.host = J := by
  simp only [Paper.Fate.result, Option.mem_def, Option.some.injEq] at h
  rw [← h]

theorem result_deleted {e e' : Paper.Entry} (h : e' ∈ Paper.Fate.deleted.result b e) : False := by
  simp [Paper.Fate.result] at h

theorem planFate_order (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hord : Paper.HostsOrdered L) (p p' : ℝ) (R₀ : ℕ)
    (j k : ℕ) (hj : j < k) (hk : k < L.length) (hc : L[j].center = L[k].center) :
    ∀ ej ∈ (planFate S3 p p' R₀ ⟨j, hj.trans hk⟩).result b L[j],
      ∀ ek ∈ (planFate S3 p p' R₀ ⟨k, hk⟩).result b L[k], ej.host ⊆ ek.host := by
  intro ej hej ek hek
  have hjk : L[j].host ⊆ L[k].host := hord j k hj hk hc
  have hmj : L[j] ∈ L := List.getElem_mem _
  have hmk : L[k] ∈ L := List.getElem_mem _
  rcases planFate_cases S3 p p' R₀ ⟨j, hj.trans hk⟩ with ⟨hdj, hfj⟩ | ⟨hdj, hmvj, -, hfj⟩ |
    ⟨-, -, hfj⟩
  · rw [hfj] at hej
    rw [result_kept hej]
    rcases planFate_cases S3 p p' R₀ ⟨k, hk⟩ with ⟨hdk, hfk⟩ | ⟨hdk, hmvk, -, hfk⟩ | ⟨-, -, hfk⟩
    · rw [hfk] at hek
      rw [result_kept hek]
      exact hjk
    · rw [hfk] at hek
      rw [result_moved hek]
      exact hjk.trans (host_sub_dest S3 hL p' hmk hmvk)
    · rw [hfk] at hek
      exact (result_deleted hek).elim
  · rw [hfj] at hej
    rw [result_moved hej]
    rcases planFate_cases S3 p p' R₀ ⟨k, hk⟩ with ⟨hdk, hfk⟩ | ⟨hdk, hmvk, -, hfk⟩ | ⟨-, -, hfk⟩
    · rw [hfk] at hek
      rw [result_kept hek]
      exact dest_sub_of_dense S3 hP hL p' hmj hmvj hjk ⟨L[k], hmk, hc.symm, hdk, rfl⟩
    · rw [hfk] at hek
      rw [result_moved hek]
      exact dest_sub_dest S3 hP hL p' hmj hmk hmvj hmvk hc hjk
    · rw [hfk] at hek
      exact (result_deleted hek).elim
  · rw [hfj] at hej
    exact (result_deleted hej).elim

theorem planFate_ordered (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hord : Paper.HostsOrdered L) (p p' : ℝ) (R₀ : ℕ) :
    Paper.HostsOrdered (Paper.applyFates b L (List.ofFn (planFate S3 p p' R₀))) := by
  refine hostsOrdered_applyFates b L _ (by simp) ?_
  intro j k hj hk hc ej hej ek hek
  simp only [List.getElem_ofFn] at hej hek
  exact planFate_order S3 hP hL hord p p' R₀ j k hj hk hc ej hej ek hek

theorem planFate_moved_between (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p p' : ℝ) (R₀ : ℕ) (a : Fin L.length) (J : Finset ℤ)
    (h : planFate S3 p p' R₀ a = Paper.Fate.moved J) :
    S3.Grouped L[a] ∧ L[a].host ⊆ J ∧ J ⊆ S3.Bof L[a] := by
  have hmem : L[a] ∈ L := List.getElem_mem a.2
  rcases planFate_cases S3 p p' R₀ a with ⟨-, h'⟩ | ⟨-, hmv, -, h'⟩ | ⟨-, -, h'⟩
  · rw [h] at h'; cases h'
  · rw [h] at h'
    cases h'
    exact ⟨hmv.1, host_sub_dest S3 hL p' hmem hmv, dest_sub_Bof S3 hL p' hmem hmv⟩
  · rw [h] at h'; cases h'

theorem planFate_dense_kept (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p p' : ℝ) (R₀ : ℕ)
    (a : Fin L.length) (h : Real.exp (-p') ≤ density L L[a].host) :
    planFate S3 p p' R₀ a = Paper.Fate.kept := by
  rcases planFate_cases S3 p p' R₀ a with ⟨-, h'⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h'
  · exact absurd h h1
  · exact absurd h h1

theorem keyW_congr (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p' : ℝ) (R₀ : ℕ)
    (a a' : Fin L.length) (hg : S3.co.grp L[a'].host = S3.co.grp L[a].host)
    (hd : dest S3 p' L[a'] = dest S3 p' L[a]) :
    keyW S3 p' R₀ a' = keyW S3 p' R₀ a := by
  unfold keyW
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hg, hd]

open Classical in
theorem planFate_thr_le (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p p' : ℝ)
    (hHs : ∀ I ∈ S3.Hs, density L I < Real.exp (-p')) (R₀ : ℕ) (a : Fin L.length)
    (J : Finset ℤ) (h : planFate S3 p p' R₀ a = Paper.Fate.moved J) :
    thr p p' L J ≤ ∑ a', (if planFate S3 p p' R₀ a' = Paper.Fate.moved J ∧
      S3.co.grp L[a'].host = S3.co.grp L[a].host then L[a'].weight else 0) := by
  rcases planFate_cases S3 p p' R₀ a with ⟨-, h'⟩ | ⟨-, hmv, hthr, h'⟩ | ⟨-, -, h'⟩
  · rw [h] at h'; cases h'
  swap
  · rw [h] at h'; cases h'
  rw [h] at h'
  cases h'
  refine hthr.trans ?_
  unfold keyW
  refine Finset.sum_le_sum fun a' _ => ?_
  refine OneIncCost.pointwise_moved ?_ (hL _ (List.getElem_mem a'.2)).2.2.2.le
  rintro ⟨hmv', hg, hd⟩
  refine ⟨?_, hg⟩
  rcases planFate_cases S3 p p' R₀ a' with ⟨hd', -⟩ | ⟨-, -, -, h''⟩ | ⟨-, hn, -⟩
  · exact absurd hd' (not_le.2 (hHs _ hmv'.1.1))
  · rw [h'', hd]
  · exfalso
    apply hn
    refine ⟨hmv', ?_⟩
    rw [keyW_congr S3 p' R₀ a a' hg hd, hd]
    exact hthr

open Classical in
theorem planFate_collection (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p p' : ℝ) (hp' : p' ≤ p)
    (hHs : ∀ I ∈ S3.Hs, density L I < Real.exp (-p')) (R₀ : ℕ) (a : Fin L.length)
    (J : Finset ℤ) (h : planFate S3 p p' R₀ a = Paper.Fate.moved J) :
    Real.exp (-p) * J.card ≤ ∑ a', (if planFate S3 p p' R₀ a' = Paper.Fate.moved J ∧
      S3.co.grp L[a'].host = S3.co.grp L[a].host then L[a'].weight else 0) := by
  refine le_trans ?_ (planFate_thr_le S3 hL p p' hHs R₀ a J h)
  unfold thr
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hp')) (Nat.cast_nonneg _)

end OneIncPlanBuild

end MultilinearJumps

end

