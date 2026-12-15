module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildGroups

/-! # Lemma 4.1, Steps 4-5: size bounds for the discard accounting

The weight at a sparse host, the total size of the dense hosts, the number of kept groups
containing a given interval, and the total size of the chains of all groups. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

theorem weight_eq_density (hL : ∀ a ∈ L, a.IsValid b C₀ P) {e : Paper.Entry} (he : e ∈ L) :
    ∑ a : Fin L.length, (if L[a].host = e.host then L[a].weight else 0) =
      density L e.host * e.host.card := by
  have hc : (0 : ℝ) < e.host.card := by exact_mod_cast Finset.card_pos.2 (host_nonempty hL he)
  have h1 : density L e.host * e.host.card = ((L.filter fun a => decide (a.host = e.host)).map
      Paper.Entry.weight).sum := by
    unfold density
    field_simp
  rw [h1]
  exact fin_sum_pred L (fun x => x.host = e.host)

theorem sparse_weight_le (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p' : ℝ)
    (hHs : ∀ I ∈ S3.Hs, I ∈ Paper.occupiedHosts L ∧ density L I < Real.exp (-p')) (I : Finset ℤ) :
    ∑ a : Fin L.length, (if (L[a].host = I ∧ I ∈ S3.Hs) then L[a].weight else 0) ≤
      Real.exp (-p') * I.card := by
  by_cases hI : I ∈ S3.Hs
  · obtain ⟨hocc, hden⟩ := hHs I hI
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hocc)
    have hc : (0 : ℝ) < e.host.card := by exact_mod_cast Finset.card_pos.2 (host_nonempty hL he)
    have h1 : ∑ a : Fin L.length, (if (L[a].host = e.host ∧ e.host ∈ S3.Hs) then L[a].weight
        else 0) = density L e.host * e.host.card := by
      rw [← weight_eq_density hL he]
      simp only [hI, and_true]
    rw [h1]
    exact mul_le_mul_of_nonneg_right hden.le hc.le
  · have : ∀ a : Fin L.length, ¬ (L[a].host = I ∧ I ∈ S3.Hs) := fun a h => hI h.2
    rw [Finset.sum_eq_zero (fun a _ => by simp only [this a, ↓reduceIte])]
    positivity

theorem dense_occupied {p' : ℝ} {J : Finset ℤ} (h : Real.exp (-p') ≤ density L J) :
    J ∈ Paper.occupiedHosts L := by
  by_contra hJ
  have hnil : (L.filter fun a => decide (a.host = J)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha hh
    apply hJ
    simp only [decide_eq_true_eq] at hh
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, hh⟩)
  have : density L J = 0 := by
    unfold density
    rw [hnil]
    simp
  have := Real.exp_pos (-p')
  linarith

open Classical in
theorem dense_hosts_card (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L)
    (p' : ℝ) :
    ∑ K ∈ (Paper.occupiedHosts L).filter (fun K => Real.exp (-p') ≤ density L K),
      (K.card : ℝ) ≤ Real.exp p' * P.card := by
  set D := (Paper.occupiedHosts L).filter (fun K => Real.exp (-p') ≤ density L K) with hD
  have h1 : ∀ K ∈ D, (K.card : ℝ) ≤ Real.exp p' *
      ((L.filter fun a => decide (a.host = K)).map Paper.Entry.weight).sum := by
    intro K hK
    obtain ⟨hocc, hden⟩ := Finset.mem_filter.1 hK
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hocc)
    have hc : (0 : ℝ) < e.host.card := by exact_mod_cast Finset.card_pos.2 (host_nonempty hL he)
    have h2 : density L e.host * e.host.card = ((L.filter fun a => decide (a.host = e.host)).map
        Paper.Entry.weight).sum := by
      unfold density
      field_simp
    rw [← h2]
    have h3 : Real.exp (-p') * e.host.card ≤ density L e.host * e.host.card :=
      mul_le_mul_of_nonneg_right hden hc.le
    have h4 : (e.host.card : ℝ) = Real.exp p' * (Real.exp (-p') * e.host.card) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc (e.host.card : ℝ) = Real.exp p' * (Real.exp (-p') * e.host.card) := h4
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  have h5 : ∑ K ∈ D, ((L.filter fun a => decide (a.host = K)).map Paper.Entry.weight).sum ≤
      ∑ a : Fin L.length, L[a].weight := by
    rw [Subdivision.sum_filter_eq D Paper.Entry.host Paper.Entry.weight L,
      OneIncCost.fin_sum_eq_list_sum L Paper.Entry.weight]
    refine Subdivision.list_sum_le _ _ _ fun a ha => ?_
    split_ifs
    · exact le_rfl
    · exact (hL a ha).2.2.2.le
  calc ∑ K ∈ D, (K.card : ℝ) ≤ ∑ K ∈ D, Real.exp p' *
        ((L.filter fun a => decide (a.host = K)).map Paper.Entry.weight).sum :=
        Finset.sum_le_sum h1
    _ = Real.exp p' * ∑ K ∈ D, ((L.filter fun a => decide (a.host = K)).map
        Paper.Entry.weight).sum := by rw [Finset.mul_sum]
    _ ≤ Real.exp p' * P.card :=
        mul_le_mul_of_nonneg_left (h5.trans (OneIncCost.total_weight_le hL hsite))
          (Real.exp_pos _).le

theorem count_good_le (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) {J : Finset ℤ} (hJ : J.Nonempty) :
    (((S3.mo.good.filter fun A => J ⊆ A).card : ℕ) : ℝ) ≤ (oiTstar m C₀ a₀ : ℝ) + 1 := by
  classical
  obtain ⟨y, hy⟩ := hJ
  refine le_trans ?_ (S3.co.mass y)
  exact_mod_cast Finset.card_le_card (fun A hA => by
    obtain ⟨hAg, hJA⟩ := Finset.mem_filter.1 hA
    exact Finset.mem_filter.2 ⟨S3.mo.good_sub hAg, hJA hy⟩)

theorem sum_good_card (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) :
    ∑ A ∈ S3.mo.good, (A.card : ℝ) ≤ ((oiTstar m C₀ a₀ : ℝ) + 1) * P.card :=
  (Finset.sum_le_sum_of_subset_of_nonneg S3.mo.good_sub fun _ _ _ => Nat.cast_nonneg _).trans
    (OneIncCost.mass_sum_le S3)

theorem chains_total (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) {R₀ : ℕ} (hR₀ : 0 < R₀)
    (hR : 0 ≤ R) :
    ∑ A ∈ S3.mo.good, ∑ J ∈ Uset S3 R₀ A, (J.card : ℝ) ≤
      4 * ((R₀ : ℝ) * R * (((oiTstar m C₀ a₀ : ℝ) + 1) * P.card)) := by
  have hR0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  calc ∑ A ∈ S3.mo.good, ∑ J ∈ Uset S3 R₀ A, (J.card : ℝ)
      ≤ ∑ A ∈ S3.mo.good, 4 * ((R₀ : ℝ) * R * A.card) := by
        refine Finset.sum_le_sum fun A hA => ?_
        refine (Uset_card_le S3 hP hL hsite hR₀ hA).trans ?_
        have hM := (S3.Mf_le A hA).2
        have : (R₀ : ℝ) * S3.Mf A * A.card ≤ (R₀ : ℝ) * R * A.card := by
          gcongr
        linarith
    _ = 4 * ((R₀ : ℝ) * R) * ∑ A ∈ S3.mo.good, (A.card : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 4 * ((R₀ : ℝ) * R) * (((oiTstar m C₀ a₀ : ℝ) + 1) * P.card) :=
        mul_le_mul_of_nonneg_left (sum_good_card S3) (by positivity)
    _ = _ := by ring

theorem chains_final (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) {R₀ : ℕ} (hR₀ : 0 < R₀)
    (p' : ℝ) (ha₀ : 0 < a₀)
    (h5 : 8 * Real.exp (-p') * (R₀ : ℝ) * R * ((oiTstar m C₀ a₀ : ℝ) + 1) ≤ a₀) :
    Real.exp (-p') * ∑ A ∈ S3.mo.good, ∑ J ∈ Uset S3 R₀ A, (J.card : ℝ) ≤ a₀ * P.card / 2 := by
  by_cases hne : S3.mo.good.Nonempty
  · obtain ⟨A, hA⟩ := hne
    have hM := S3.Mf_le A hA
    have hR : 0 ≤ R := by
      have : (1 : ℝ) ≤ S3.Mf A := by exact_mod_cast hM.1
      linarith [hM.2]
    have h1 := chains_total S3 hP hL hsite hR₀ hR
    have he : 0 < Real.exp (-p') := Real.exp_pos _
    calc Real.exp (-p') * ∑ A ∈ S3.mo.good, ∑ J ∈ Uset S3 R₀ A, (J.card : ℝ)
        ≤ Real.exp (-p') * (4 * ((R₀ : ℝ) * R * (((oiTstar m C₀ a₀ : ℝ) + 1) * P.card))) :=
          mul_le_mul_of_nonneg_left h1 he.le
      _ = (4 * Real.exp (-p') * (R₀ : ℝ) * R * ((oiTstar m C₀ a₀ : ℝ) + 1)) * P.card := by ring
      _ ≤ (a₀ / 2) * P.card := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          linarith
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.sum_empty, mul_zero]
    positivity

end OneIncPlanBuild

end MultilinearJumps

end

