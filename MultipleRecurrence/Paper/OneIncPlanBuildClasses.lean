module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildTotals
public import MultipleRecurrence.Paper.OneIncNumStopped

/-! # Lemma 4.1, Steps 4-5: the four easy discards

Small sparse hosts, stopped hosts, groups with large majorants, large values of `t_I`: each costs at
most `a₀ |P|`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

theorem class_small (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) (p' Q₀ : ℝ)
    (ha₀ : 0 < a₀)
    (hHs : ∀ I, I ∈ S3.Hs ↔ I ∈ Paper.occupiedHosts L ∧ density L I < Real.exp (-p') ∧
      Real.exp Q₀ ≤ I.card)
    (h1 : Real.exp (-p') * (1 + Q₀ / Real.log 2) ≤ a₀) :
    ∑ a : Fin L.length, (if (L[a].host ∉ S3.Hs ∧ ¬ Real.exp (-p') ≤ density L L[a].host)
      then L[a].weight else 0) ≤ a₀ * P.card := by
  have hpt : ∀ a : Fin L.length, (if (L[a].host ∉ S3.Hs ∧ ¬ Real.exp (-p') ≤ density L L[a].host)
      then L[a].weight else 0) ≤ (if (density L L[a].host < Real.exp (-p') ∧
        (L[a].host.card : ℝ) < Real.exp Q₀) then L[a].weight else 0) := by
    intro a
    refine OneIncCost.pointwise_moved ?_ (hL _ (List.getElem_mem a.2)).2.2.2.le
    rintro ⟨hnH, hnd⟩
    refine ⟨not_le.1 hnd, ?_⟩
    by_contra hcard
    apply hnH
    exact (hHs _).2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨L[a], List.getElem_mem a.2, rfl⟩),
      not_le.1 hnd, not_lt.1 hcard⟩
  refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
  by_cases hQ : 0 ≤ Q₀
  · rw [fin_sum_pred L (fun e => density L e.host < Real.exp (-p') ∧
      (e.host.card : ℝ) < Real.exp Q₀)]
    refine (discard_small_sparse b C₀ P hP L hL hsite p' Q₀ hQ).trans ?_
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  · have hexp : Real.exp Q₀ < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (not_le.1 hQ)
    have hz : ∀ a : Fin L.length, ¬ (density L L[a].host < Real.exp (-p') ∧
        (L[a].host.card : ℝ) < Real.exp Q₀) := by
      intro a h
      have hc : (1 : ℝ) ≤ L[a].host.card := by
        exact_mod_cast Finset.card_pos.2 (host_nonempty hL (List.getElem_mem a.2))
      linarith [h.2]
    rw [Finset.sum_eq_zero (fun a _ => by simp only [hz a, ↓reduceIte])]
    exact mul_nonneg ha₀.le (Nat.cast_nonneg _)

theorem class_stopped (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) (ha₀ : 0 < a₀)
    (ha₀1 : a₀ ≤ 1) :
    ∑ a : Fin L.length, (if (L[a].host ∈ S3.Hs ∧ L[a].host ∈ S3.co.stopped)
      then L[a].weight else 0) ≤ a₀ * P.card := by
  classical
  have hpt : ∀ a : Fin L.length, (if (L[a].host ∈ S3.Hs ∧ L[a].host ∈ S3.co.stopped)
      then L[a].weight else 0) ≤ (if L[a].host ∈ S3.co.stopped then L[a].weight else 0) := fun a =>
    OneIncCost.pointwise_moved (fun h => h.2) (hL _ (List.getElem_mem a.2)).2.2.2.le
  refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
  rw [fin_sum_pred L (fun e => e.host ∈ S3.co.stopped)]
  exact stopped_weight_le hm b hC₀ ha₀ ha₀1 S3.co L hsite (fun a ha => (hL a ha).1)
    (fun a ha => (hL a ha).2.2.1.2.1) (fun a ha => (hL a ha).2.2.2.le)

theorem class_bad (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) :
    ∑ a : Fin L.length, (if (L[a].host ∈ S3.Hs ∧ L[a].host ∉ S3.co.stopped ∧
      S3.co.grp L[a].host ∉ S3.mo.good) then L[a].weight else 0) ≤ a₀ * P.card := by
  classical
  rw [fin_sum_pred L (fun e => e.host ∈ S3.Hs ∧ e.host ∉ S3.co.stopped ∧
    S3.co.grp e.host ∉ S3.mo.good)]
  exact S3.mo.bad_weight

open Classical in
theorem class_bigt (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) (ha₀ : 0 < a₀)
    (hR₀ : ((oiTstar m C₀ a₀ : ℝ) + 1) / ⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊ ≤ a₀) :
    ∑ a : Fin L.length, (if (S3.Grouped L[a] ∧
      ((⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊ : ℕ) : ℝ) ≤ S3.tOf L[a]) then L[a].weight else 0) ≤
      a₀ * P.card := by
  classical
  set R₀ : ℕ := ⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊ with hR₀def
  have hR₀pos : 0 < R₀ := by
    rw [hR₀def]
    refine Nat.ceil_pos.2 ?_
    have : (0 : ℝ) < (oiTstar m C₀ a₀ : ℝ) + 1 := by positivity
    positivity
  rw [fin_sum_pred L (fun e => S3.Grouped e ∧ (R₀ : ℝ) ≤ S3.tOf e)]
  refine (destination_bound S3 hP hL hsite R₀ hR₀pos).1.trans ?_
  have hR : (0 : ℝ) < R₀ := by exact_mod_cast hR₀pos
  calc (((oiTstar m C₀ a₀ : ℝ) + 1) * P.card / R₀) =
      (((oiTstar m C₀ a₀ : ℝ) + 1) / R₀) * P.card := by ring
    _ ≤ a₀ * P.card := mul_le_mul_of_nonneg_right hR₀ (Nat.cast_nonneg _)

end OneIncPlanBuild

end MultilinearJumps

end

