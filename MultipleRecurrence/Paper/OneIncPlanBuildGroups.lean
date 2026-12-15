module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildSums

/-! # Lemma 4.1, Steps 4-5: the destination sets of a group and the collections

`Tset`: subdivision hosts `B(a)` of a group (entries with `t < R₀`); `Uset`: their chains.
Each collection `(A, J)` that is deleted weighs less than its threshold. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncPlanBuild

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

open Classical in
/-- The distinct subdivision hosts of the entries of the group `A` with `t_I < R₀`. -/
noncomputable def Tset (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (R₀ : ℕ) (A : Finset ℤ) :
    Finset (Finset ℤ) :=
  (((groupEntries S3.Hs S3.co.stopped S3.co.grp L A).filter fun a =>
    pathSum A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A) a.host < R₀).map
      (subdivisionHost A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A) (S3.Mf A))).toFinset

open Classical in
/-- The boundary chains of the subdivision hosts of the group `A`. -/
noncomputable def Uset (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (R₀ : ℕ) (A : Finset ℤ) :
    Finset (Finset ℤ) :=
  (Tset S3 R₀ A).biUnion fun B => (dyadicGrid A).filter fun J => J ⊆ B ∧ OnChain B J

theorem Tset_mem_grid (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) {R₀ : ℕ} {A : Finset ℤ} (hA : A ∈ S3.co.groups)
    {B : Finset ℤ} (hB : B ∈ Tset S3 R₀ A) : B ∈ dyadicGrid A := by
  classical
  unfold Tset at hB
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hB)
  exact (subdivisionHost_spec b C₀ A (OneIncCost.group_isDyadicRoot S3 hA) _
    (OneIncCost.group_valid S3 hL hA) _ a (List.mem_of_mem_filter ha)).1

theorem Bof_mem_Tset (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) {R₀ : ℕ} {e : Paper.Entry}
    (he : e ∈ L) (hG : S3.Grouped e) (ht : ¬ (R₀ : ℝ) ≤ S3.tOf e) {A : Finset ℤ}
    (hA : S3.co.grp e.host = A) : S3.Bof e ∈ Tset S3 R₀ A := by
  classical
  subst hA
  unfold Tset
  refine List.mem_toFinset.2 (List.mem_map.2 ⟨e, ?_, rfl⟩)
  refine List.mem_filter.2 ⟨OneIncCost.mem_groupEntries.2 ⟨he, hG.1, hG.2.1, rfl⟩, ?_⟩
  exact decide_eq_true (not_le.1 ht)

theorem host_mem_Uset (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L)
    (hG : S3.Grouped e) (ht : ¬ (R₀ : ℝ) ≤ S3.tOf e) (hc : OnChain (S3.Bof e) e.host)
    {A : Finset ℤ} (hA : S3.co.grp e.host = A) : e.host ∈ Uset S3 R₀ A := by
  classical
  have hgrid := host_mem_grid_grp S3 hL he hG
  have hbof := OneIncCost.bof_facts S3 hL he hG
  subst hA
  unfold Uset
  exact Finset.mem_biUnion.2 ⟨S3.Bof e, Bof_mem_Tset S3 he hG ht rfl,
    Finset.mem_filter.2 ⟨hgrid, hbof.2, hc⟩⟩

theorem propJ_mem_Uset (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) {R₀ : ℕ} {e : Paper.Entry} (he : e ∈ L)
    (hmv : Movable S3 R₀ e) {A : Finset ℤ} (hA : S3.co.grp e.host = A) :
    propJ S3 e ∈ Uset S3 R₀ A := by
  classical
  have hf := propJ_facts S3 hL he hmv
  subst hA
  unfold Uset
  exact Finset.mem_biUnion.2 ⟨S3.Bof e, Bof_mem_Tset S3 he hmv.1 hmv.2.1 rfl,
    Finset.mem_filter.2 ⟨hf.1, hf.2.2.1, hf.2.2.2.1⟩⟩

theorem Uset_card_le (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) {R₀ : ℕ} (hR₀ : 0 < R₀)
    {A : Finset ℤ} (hA : A ∈ S3.mo.good) :
    ∑ J ∈ Uset S3 R₀ A, (J.card : ℝ) ≤ 4 * ((R₀ : ℝ) * S3.Mf A * A.card) := by
  classical
  have hAg := S3.mo.good_sub hA
  have h1 : ∑ J ∈ Uset S3 R₀ A, (J.card : ℝ) ≤ ∑ B ∈ Tset S3 R₀ A,
      ∑ J ∈ (dyadicGrid A).filter (fun J => J ⊆ B ∧ OnChain B J), (J.card : ℝ) :=
    sum_biUnion_le_sum _ _ _ fun _ => Nat.cast_nonneg _
  have h2 : ∑ B ∈ Tset S3 R₀ A,
      ∑ J ∈ (dyadicGrid A).filter (fun J => J ⊆ B ∧ OnChain B J), (J.card : ℝ) ≤
      ∑ B ∈ Tset S3 R₀ A, 4 * (B.card : ℝ) :=
    Finset.sum_le_sum fun B hB => chains_card A B (Tset_mem_grid S3 hL hAg hB)
  have h3 : ∑ B ∈ Tset S3 R₀ A, (B.card : ℝ) ≤ (R₀ : ℝ) * S3.Mf A * A.card := by
    have := (destination_bound S3 hP hL hsite R₀ hR₀).2 A hA
    exact_mod_cast this
  rw [← Finset.mul_sum] at h2
  linarith

theorem dest_eq_propJ (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p' : ℝ) (e : Paper.Entry)
    (hnd : ¬ Real.exp (-p') ≤ density L (dest S3 p' e)) : dest S3 p' e = propJ S3 e := by
  unfold dest at hnd ⊢
  rcases destK_cases p' L e.center e.host (propJ S3 e) with h | ⟨e'', -, -, hd, hh⟩
  · exact h
  · exfalso
    apply hnd
    rw [← hh]
    exact hd

theorem thr_nonneg (p p' : ℝ) (L : List Paper.Entry) (J : Finset ℤ) : 0 ≤ thr p p' L J := by
  unfold thr
  split_ifs <;> positivity

open Classical in
theorem key_le (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hL : ∀ a ∈ L, a.IsValid b C₀ P)
    (p p' : ℝ) (R₀ : ℕ) (A J : Finset ℤ) (ρ : Finset ℤ → Prop) [DecidablePred ρ] :
    ∑ a : Fin L.length, (if ((Movable S3 R₀ L[a] ∧ S3.co.grp L[a].host = A ∧
        keyW S3 p' R₀ a < thr p p' L (dest S3 p' L[a]) ∧ ρ (dest S3 p' L[a])) ∧
        dest S3 p' L[a] = J) then L[a].weight else 0) ≤ thr p p' L J := by
  by_cases hex : ∃ a0 : Fin L.length, (Movable S3 R₀ L[a0] ∧ S3.co.grp L[a0].host = A ∧
        keyW S3 p' R₀ a0 < thr p p' L (dest S3 p' L[a0]) ∧ ρ (dest S3 p' L[a0])) ∧
        dest S3 p' L[a0] = J
  · obtain ⟨a0, ⟨hm0, hg0, hk0, -⟩, hd0⟩ := hex
    calc _ ≤ keyW S3 p' R₀ a0 := by
          unfold keyW
          refine Finset.sum_le_sum fun a _ => ?_
          refine OneIncCost.pointwise_moved ?_ (hL _ (List.getElem_mem a.2)).2.2.2.le
          rintro ⟨⟨hm, hg, -, -⟩, hd⟩
          exact ⟨hm, hg.trans hg0.symm, hd.trans hd0.symm⟩
      _ ≤ thr p p' L J := by rw [← hd0]; exact hk0.le
  · have hno : ∀ a : Fin L.length, ¬ ((Movable S3 R₀ L[a] ∧ S3.co.grp L[a].host = A ∧
        keyW S3 p' R₀ a < thr p p' L (dest S3 p' L[a]) ∧ ρ (dest S3 p' L[a])) ∧
        dest S3 p' L[a] = J) := fun a h => hex ⟨a, h⟩
    rw [Finset.sum_eq_zero (fun a _ => by simp only [hno a, ↓reduceIte])]
    exact thr_nonneg p p' L J

end OneIncPlanBuild

end MultilinearJumps

end

