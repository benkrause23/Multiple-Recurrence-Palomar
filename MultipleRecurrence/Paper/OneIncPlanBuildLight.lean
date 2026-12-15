module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildClasses

/-! # Lemma 4.1, Steps 4-5: boundary chains and light collections

The discard of entries whose host lies on a chain of its subdivision host, and of collections whose
weight is below the threshold. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

theorem thr_le (p p' : ℝ) (hp' : p' ≤ p) (L : List Paper.Entry) (J : Finset ℤ) :
    thr p p' L J ≤ Real.exp (-p') * J.card := by
  unfold thr
  split_ifs
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hp')) (Nat.cast_nonneg _)
  · exact le_rfl

open Classical in
theorem class_chain (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) {R₀ : ℕ} (hR₀ : 0 < R₀)
    (p' : ℝ) (ha₀ : 0 < a₀)
    (hHs : ∀ I ∈ S3.Hs, I ∈ Paper.occupiedHosts L ∧ density L I < Real.exp (-p'))
    (h5 : 8 * Real.exp (-p') * (R₀ : ℝ) * R * ((oiTstar m C₀ a₀ : ℝ) + 1) ≤ a₀) :
    ∑ a : Fin L.length, (if (S3.Grouped L[a] ∧ ¬ (R₀ : ℝ) ≤ S3.tOf L[a] ∧
      OnChain (S3.Bof L[a]) L[a].host) then L[a].weight else 0) ≤ a₀ * P.card / 2 := by
  refine (fiber_sum_le (fun a => L[a].weight) _ (fun a => S3.co.grp L[a].host) S3.mo.good
    (fun A => Real.exp (-p') * ∑ J ∈ Uset S3 R₀ A, (J.card : ℝ)) (fun a h => h.1.2.2) ?_).trans ?_
  · intro A hA
    refine (fiber_sum_le (fun a => L[a].weight) _ (fun a => L[a].host) (Uset S3 R₀ A)
      (fun J => Real.exp (-p') * J.card) ?_ ?_).trans (le_of_eq (by rw [Finset.mul_sum]))
    · rintro a ⟨⟨hG, ht, hc⟩, hg⟩
      exact host_mem_Uset S3 hL (List.getElem_mem a.2) hG ht hc hg
    · intro J _
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) (sparse_weight_le S3 hL p' hHs J)
      refine OneIncCost.pointwise_moved ?_ (hL _ (List.getElem_mem a.2)).2.2.2.le
      rintro ⟨⟨⟨hG, -, -⟩, -⟩, hh⟩
      exact ⟨hh, hh ▸ hG.1⟩
  · rw [← Finset.mul_sum]
    exact chains_final S3 hP hL hsite hR₀ p' ha₀ h5

open Classical in
theorem class_light_sparse (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) {R₀ : ℕ} (hR₀ : 0 < R₀)
    (p p' : ℝ) (hp' : p' ≤ p) (ha₀ : 0 < a₀)
    (h5 : 8 * Real.exp (-p') * (R₀ : ℝ) * R * ((oiTstar m C₀ a₀ : ℝ) + 1) ≤ a₀) :
    ∑ a : Fin L.length, (if (Movable S3 R₀ L[a] ∧ ¬ Real.exp (-p') ≤ density L (dest S3 p' L[a]) ∧
      keyW S3 p' R₀ a < thr p p' L (dest S3 p' L[a])) then L[a].weight else 0) ≤
        a₀ * P.card / 2 := by
  refine (fiber_sum_le (fun a => L[a].weight) _ (fun a => S3.co.grp L[a].host) S3.mo.good
    (fun A => Real.exp (-p') * ∑ J ∈ Uset S3 R₀ A, (J.card : ℝ)) (fun a h => h.1.1.2.2) ?_).trans ?_
  · intro A hA
    refine (fiber_sum_le (fun a => L[a].weight) _ (fun a => dest S3 p' L[a]) (Uset S3 R₀ A)
      (fun J => Real.exp (-p') * J.card) ?_ ?_).trans (le_of_eq (by rw [Finset.mul_sum]))
    · rintro a ⟨⟨hmv, hnd, -⟩, hg⟩
      have he := List.getElem_mem a.2
      change dest S3 p' L[a] ∈ Uset S3 R₀ A
      rw [dest_eq_propJ S3 p' _ hnd]
      exact propJ_mem_Uset S3 hL he hmv hg
    · intro J _
      refine le_trans ?_ (thr_le p p' hp' L J)
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) (key_le S3 hL p p' R₀ A J
        (fun J' => ¬ Real.exp (-p') ≤ density L J'))
      refine OneIncCost.pointwise_moved ?_ (hL _ (List.getElem_mem a.2)).2.2.2.le
      rintro ⟨⟨⟨hmv, hnd, hk⟩, hg⟩, hd⟩
      exact ⟨⟨hmv, hg, hk, hnd⟩, hd⟩
  · rw [← Finset.mul_sum]
    exact chains_final S3 hP hL hsite hR₀ p' ha₀ h5

open Classical in
theorem class_light_dense (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) {R₀ : ℕ}
    (p p' : ℝ)
    (h6 : Real.exp (p' - p) * ((oiTstar m C₀ a₀ : ℝ) + 1) ≤ a₀) :
    ∑ a : Fin L.length, (if (Movable S3 R₀ L[a] ∧ Real.exp (-p') ≤ density L (dest S3 p' L[a]) ∧
      keyW S3 p' R₀ a < thr p p' L (dest S3 p' L[a])) then L[a].weight else 0) ≤
        a₀ * P.card := by
  set D := (Paper.occupiedHosts L).filter (fun K => Real.exp (-p') ≤ density L K) with hD
  refine (fiber_sum_le (fun a => L[a].weight) _ (fun a => S3.co.grp L[a].host) S3.mo.good
    (fun A => ∑ J ∈ D.filter (fun J => J ⊆ A), Real.exp (-p) * J.card)
    (fun a h => h.1.1.2.2) ?_).trans ?_
  · intro A hA
    refine fiber_sum_le (fun a => L[a].weight) _ (fun a => dest S3 p' L[a])
      (D.filter (fun J => J ⊆ A)) (fun J => Real.exp (-p) * J.card) ?_ ?_
    · rintro a ⟨⟨hmv, hd, -⟩, hg⟩
      have he := List.getElem_mem a.2
      change dest S3 p' L[a] ∈ D.filter (fun J => J ⊆ A)
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨dense_occupied hd, hd⟩, ?_⟩
      rw [← hg]
      exact dest_sub_grp S3 hL p' he hmv
    · intro J hJ
      have hJd := (Finset.mem_filter.1 (Finset.mem_filter.1 hJ).1).2
      have hthr : thr p p' L J = Real.exp (-p) * J.card := by
        unfold thr
        simp only [hJd, ↓reduceIte]
      rw [← hthr]
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) (key_le S3 hL p p' R₀ A J
        (fun J' => Real.exp (-p') ≤ density L J'))
      refine OneIncCost.pointwise_moved ?_ (hL _ (List.getElem_mem a.2)).2.2.2.le
      rintro ⟨⟨⟨hmv, hd, hk⟩, hg⟩, hdJ⟩
      exact ⟨⟨hmv, hg, hk, hd⟩, hdJ⟩
  · have hc : ∀ J ∈ D, ((S3.mo.good.filter fun A => J ⊆ A).card : ℝ) ≤
        (oiTstar m C₀ a₀ : ℝ) + 1 := by
      intro J hJ
      obtain ⟨hocc, -⟩ := Finset.mem_filter.1 hJ
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hocc)
      exact count_good_le S3 (host_nonempty hL he)
    calc ∑ A ∈ S3.mo.good, ∑ J ∈ D.filter (fun J => J ⊆ A), Real.exp (-p) * (J.card : ℝ)
        = ∑ A ∈ S3.mo.good, ∑ J ∈ D, (if J ⊆ A then Real.exp (-p) * (J.card : ℝ) else 0) := by
          simp only [Finset.sum_filter]
      _ = ∑ J ∈ D, ∑ A ∈ S3.mo.good, (if J ⊆ A then Real.exp (-p) * (J.card : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ J ∈ D, ((S3.mo.good.filter fun A => J ⊆ A).card : ℝ) * (Real.exp (-p) * J.card) := by
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ J ∈ D, (((oiTstar m C₀ a₀ : ℝ) + 1) * (Real.exp (-p) * J.card)) :=
          Finset.sum_le_sum fun J hJ =>
            mul_le_mul_of_nonneg_right (hc J hJ) (by positivity)
      _ = ((oiTstar m C₀ a₀ : ℝ) + 1) * Real.exp (-p) * ∑ J ∈ D, (J.card : ℝ) := by
          rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ((oiTstar m C₀ a₀ : ℝ) + 1) * Real.exp (-p) * (Real.exp p' * P.card) :=
          mul_le_mul_of_nonneg_left (dense_hosts_card hL hsite p') (by positivity)
      _ = (Real.exp (p' - p) * ((oiTstar m C₀ a₀ : ℝ) + 1)) * P.card := by
          have : Real.exp (p' - p) = Real.exp p' * Real.exp (-p) := by
            rw [← Real.exp_add]; ring_nf
          rw [this]; ring
      _ ≤ a₀ * P.card := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg _)

end OneIncPlanBuild

end MultilinearJumps

end

