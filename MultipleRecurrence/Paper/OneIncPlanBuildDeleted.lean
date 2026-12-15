module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildLight

/-! # Lemma 4.1, Steps 4-5: the weight of the deleted entries

An entry is deleted only for one of the seven reasons treated in `OneIncPlanBuildClasses` and
`OneIncPlanBuildLight`; the total is at most `6 a₀ |P|`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

theorem one_le_of_bStar (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0) (h8 : 8 * (Paper.bStar b : ℝ) ≤ C₀) :
    1 ≤ C₀ := by
  have hi0 : Fin m := ⟨0, hm⟩
  have h1 : (b hi0).natAbs ≤ Paper.bStar b :=
    Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ hi0)
  have h2 : 0 < (b hi0).natAbs := Int.natAbs_pos.2 (hb0 hi0)
  have h3 : (1 : ℝ) ≤ Paper.bStar b := by exact_mod_cast (by omega : 1 ≤ Paper.bStar b)
  linarith

open Classical in
/-- The seven reasons for deletion. -/
abbrev Q1 (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p' : ℝ) (a : Fin L.length) : Prop :=
  L[a].host ∉ S3.Hs ∧ ¬ Real.exp (-p') ≤ density L L[a].host

abbrev Q2 (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (a : Fin L.length) : Prop :=
  L[a].host ∈ S3.Hs ∧ L[a].host ∈ S3.co.stopped

abbrev Q3 (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (a : Fin L.length) : Prop :=
  L[a].host ∈ S3.Hs ∧ L[a].host ∉ S3.co.stopped ∧ S3.co.grp L[a].host ∉ S3.mo.good

abbrev Q4 (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (R₀ : ℕ) (a : Fin L.length) : Prop :=
  S3.Grouped L[a] ∧ (R₀ : ℝ) ≤ S3.tOf L[a]

abbrev Q5 (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (R₀ : ℕ) (a : Fin L.length) : Prop :=
  S3.Grouped L[a] ∧ ¬ (R₀ : ℝ) ≤ S3.tOf L[a] ∧ OnChain (S3.Bof L[a]) L[a].host

abbrev Q6 (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p p' : ℝ) (R₀ : ℕ) (a : Fin L.length) :
    Prop :=
  Movable S3 R₀ L[a] ∧ ¬ Real.exp (-p') ≤ density L (dest S3 p' L[a]) ∧
    keyW S3 p' R₀ a < thr p p' L (dest S3 p' L[a])

abbrev Q7 (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p p' : ℝ) (R₀ : ℕ) (a : Fin L.length) :
    Prop :=
  Movable S3 R₀ L[a] ∧ Real.exp (-p') ≤ density L (dest S3 p' L[a]) ∧
    keyW S3 p' R₀ a < thr p p' L (dest S3 p' L[a])

theorem classify (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p p' : ℝ) (R₀ : ℕ)
    (a : Fin L.length) (hdel : planFate S3 p p' R₀ a = Paper.Fate.deleted) :
    Q1 S3 p' a ∨ Q2 S3 a ∨ Q3 S3 a ∨ Q4 S3 R₀ a ∨ Q5 S3 R₀ a ∨ Q6 S3 p p' R₀ a ∨
      Q7 S3 p p' R₀ a := by
  rcases planFate_cases S3 p p' R₀ a with ⟨-, h⟩ | ⟨-, -, -, h⟩ | ⟨hnd, hn, -⟩
  · rw [h] at hdel; cases hdel
  · rw [h] at hdel; cases hdel
  by_cases hmv : Movable S3 R₀ L[a]
  · have hk : keyW S3 p' R₀ a < thr p p' L (dest S3 p' L[a]) :=
      not_le.1 fun h => hn ⟨hmv, h⟩
    by_cases hdd : Real.exp (-p') ≤ density L (dest S3 p' L[a])
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hmv, hdd, hk⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmv, hdd, hk⟩)))))
  · by_cases hG : S3.Grouped L[a]
    · by_cases ht : (R₀ : ℝ) ≤ S3.tOf L[a]
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hG, ht⟩)))
      · by_cases hc : OnChain (S3.Bof L[a]) L[a].host
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hG, ht, hc⟩))))
        · exact absurd ⟨hG, ht, hc⟩ hmv
    · by_cases hH : L[a].host ∈ S3.Hs
      · by_cases hst : L[a].host ∈ S3.co.stopped
        · exact Or.inr (Or.inl ⟨hH, hst⟩)
        · by_cases hg : S3.co.grp L[a].host ∈ S3.mo.good
          · exact absurd ⟨hH, hst, hg⟩ hG
          · exact Or.inr (Or.inr (Or.inl ⟨hH, hst, hg⟩))
      · exact Or.inl ⟨hH, hnd⟩

open Classical in
theorem deleted_pointwise (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (p p' : ℝ) (R₀ : ℕ) (a : Fin L.length) :
    (if planFate S3 p p' R₀ a = Paper.Fate.deleted then L[a].weight else 0) ≤
      (if Q1 S3 p' a then L[a].weight else 0) + (if Q2 S3 a then L[a].weight else 0) +
      (if Q3 S3 a then L[a].weight else 0) + (if Q4 S3 R₀ a then L[a].weight else 0) +
      (if Q5 S3 R₀ a then L[a].weight else 0) + (if Q6 S3 p p' R₀ a then L[a].weight else 0) +
      (if Q7 S3 p p' R₀ a then L[a].weight else 0) := by
  have hw : 0 ≤ L[a].weight := (hL _ (List.getElem_mem a.2)).2.2.2.le
  by_cases hdel : planFate S3 p p' R₀ a = Paper.Fate.deleted
  · have := ite_le_sum7 hw (classify S3 p p' R₀ a hdel)
    simpa only [hdel, ↓reduceIte] using this
  · simp only [hdel, ↓reduceIte]
    have n1 : ∀ (q : Prop) [Decidable q], 0 ≤ (if q then L[a].weight else 0) :=
      fun q _ => ite_nonneg hw le_rfl
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (n1 _) (n1 _))
      (n1 _)) (n1 _)) (n1 _)) (n1 _)) (n1 _)

open Classical in
theorem deleted_weight_le (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0) (h8 : 8 * (Paper.bStar b : ℝ) ≤ C₀)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L)
    (p p' Q₀ : ℝ) (hp' : p' ≤ p) (ha₀ : 0 < a₀)
    (hHs : ∀ I, I ∈ S3.Hs ↔ I ∈ Paper.occupiedHosts L ∧ density L I < Real.exp (-p') ∧
      Real.exp Q₀ ≤ I.card)
    (h1 : Real.exp (-p') * (1 + Q₀ / Real.log 2) ≤ a₀)
    (h5 : 8 * Real.exp (-p') * (⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊ : ℝ) * R *
      ((oiTstar m C₀ a₀ : ℝ) + 1) ≤ a₀)
    (h6 : Real.exp (p' - p) * ((oiTstar m C₀ a₀ : ℝ) + 1) ≤ a₀)
    (hR₀ : ((oiTstar m C₀ a₀ : ℝ) + 1) / ⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊ ≤ a₀) :
    ∑ a : Fin L.length, (if planFate S3 p p' ⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊ a =
      Paper.Fate.deleted then L[a].weight else 0) ≤ 6 * a₀ * P.card := by
  set R₀ : ℕ := ⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊ with hR₀def
  have hw : ∀ a : Fin L.length, 0 ≤ L[a].weight := fun a =>
    (hL _ (List.getElem_mem a.2)).2.2.2.le
  by_cases hsmall : 1 ≤ 6 * a₀
  · calc ∑ a : Fin L.length, (if planFate S3 p p' R₀ a = Paper.Fate.deleted then L[a].weight
          else 0) ≤ ∑ a : Fin L.length, L[a].weight := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs
          · exact le_rfl
          · exact hw a
      _ ≤ P.card := OneIncCost.total_weight_le hL hsite
      _ ≤ 6 * a₀ * P.card := by
          have : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
          nlinarith
  · have ha₀1 : a₀ ≤ 1 := by linarith [not_le.1 hsmall]
    have hC₀ := one_le_of_bStar hm hb0 h8
    have hR₀pos : 0 < R₀ := by
      rw [hR₀def]
      refine Nat.ceil_pos.2 ?_
      have : (0 : ℝ) < (oiTstar m C₀ a₀ : ℝ) + 1 := by positivity
      positivity
    have hHs1 : ∀ I ∈ S3.Hs, I ∈ Paper.occupiedHosts L ∧ density L I < Real.exp (-p') :=
      fun I hI => ⟨((hHs I).1 hI).1, ((hHs I).1 hI).2.1⟩
    have c1 : ∑ a : Fin L.length, (if Q1 S3 p' a then L[a].weight else 0) ≤ a₀ * P.card :=
      class_small S3 hP hL hsite p' Q₀ ha₀ hHs h1
    have c2 : ∑ a : Fin L.length, (if Q2 S3 a then L[a].weight else 0) ≤ a₀ * P.card :=
      class_stopped S3 hm hC₀ hL hsite ha₀ ha₀1
    have c3 : ∑ a : Fin L.length, (if Q3 S3 a then L[a].weight else 0) ≤ a₀ * P.card :=
      class_bad S3
    have c4 : ∑ a : Fin L.length, (if Q4 S3 R₀ a then L[a].weight else 0) ≤ a₀ * P.card :=
      class_bigt S3 hP hL hsite ha₀ hR₀
    have c5 : ∑ a : Fin L.length, (if Q5 S3 R₀ a then L[a].weight else 0) ≤ a₀ * P.card / 2 :=
      class_chain S3 hP hL hsite hR₀pos p' ha₀ hHs1 h5
    have c6 : ∑ a : Fin L.length, (if Q6 S3 p p' R₀ a then L[a].weight else 0) ≤
        a₀ * P.card / 2 := class_light_sparse S3 hP hL hsite hR₀pos p p' hp' ha₀ h5
    have c7 : ∑ a : Fin L.length, (if Q7 S3 p p' R₀ a then L[a].weight else 0) ≤
        a₀ * P.card := class_light_dense S3 hL hsite (R₀ := R₀) p p' h6
    refine (Finset.sum_le_sum fun a _ => deleted_pointwise S3 hL p p' R₀ a).trans ?_
    simp only [Finset.sum_add_distrib]
    linarith

end OneIncPlanBuild

end MultilinearJumps

end

