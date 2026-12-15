module

public import MultipleRecurrence.Analysis.DescentTree
public import MultipleRecurrence.Analysis.DescentCounts
public import MultipleRecurrence.Analysis.DescentFactors
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Path determination of the primary vector

For "Sharing shifts across the starts" (source lines 808–828): from one start the primary vector
at any descendant is determined by the path of slots, and there are at most `(m+1)^L` such
primary vectors. -/

@[expose] public section

namespace MultilinearJumps.Descent

namespace Paths

variable {t m : ℕ}

private lemma primOwner_eq {A : ℕ} (c : FormalVec t A) (i : Fin m) (l : Fin t) :
    primOwner c i l = primOwner (A := 0) ⟨c.prim, Fin.elim0⟩ i l := rfl

private lemma child_prim {A : ℕ} (b : Fin m → ℤ) (c : FormalVec t A) (i a : Fin m)
    (z₁ z₂ : Fin A) (v : ℕ) :
    (child b c i a z₁ z₂ v).prim = childPrim b c.prim i a := by
  funext l
  simp only [child, childPrim, primOwner_eq]

private lemma fold_eq {b : Fin m → ℤ} {L J R : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m}
    {p : List (Fin m)} {i : Fin m} {c : FormalVec t (L * J * 2)}
    (hc : IsDesc b L J R c₀ i₀ p i c) :
    p.foldl (fun st a ↦ (childPrim b st.1 st.2 a, a)) ((start (A := 0) c₀).prim, i₀) =
      (c.prim, i) := by
  induction hc with
  | start => rfl
  | step hc _ _ a _ k v _ _ ih =>
    rw [List.foldl_append, ih]
    simp [child_prim]

private lemma length_le {b : Fin m → ℤ} {L J R : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m}
    {p : List (Fin m)} {i : Fin m} {c : FormalVec t (L * J * 2)}
    (hc : IsDesc b L J R c₀ i₀ p i c) : p.length ≤ L := by
  induction hc with
  | start => simp
  | step hc _ hℓ a _ k v _ _ ih => simp; omega

private lemma geom_le (m L : ℕ) : ∑ j ∈ Finset.range (L + 1), m ^ j ≤ (m + 1) ^ L := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_succ]
    have h1 : ∑ j ∈ Finset.range (n + 1), m ^ (j + 1) = m * ∑ j ∈ Finset.range (n + 1), m ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_succ' m j
    have h2 : 1 ≤ (m + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos m)
    have h3 := Nat.mul_le_mul_left m ih
    rw [h1]; simp only [pow_zero]; nlinarith

end Paths

variable {t m : ℕ}

theorem desc_prim_eq_primAlong (b : Fin m → ℤ) {L J R : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m}
    {p : List (Fin m)} {i : Fin m} {c : FormalVec t (L * J * 2)}
    (hc : IsDesc b L J R c₀ i₀ p i c) : c.prim = primAlong b c₀ i₀ p := by
  unfold primAlong
  rw [Paths.fold_eq hc]

theorem card_desc_prim_le (b : Fin m → ℤ) (L : ℕ) (c₀ : Fin t → Fin 2) (i₀ : Fin m) :
    ∃ P : Finset (Fin t → ℚ), P.card ≤ (m + 1) ^ L ∧
      ∀ (J R : ℕ) (p : List (Fin m)) (i : Fin m) (c : FormalVec t (L * J * 2)),
        IsDesc b L J R c₀ i₀ p i c → c.prim ∈ P := by
  classical
  refine ⟨(Finset.range (L + 1)).biUnion fun j ↦
    (Finset.univ : Finset (Fin j → Fin m)).image
      (fun f ↦ primAlong b c₀ i₀ (List.ofFn f)), ?_, ?_⟩
  · refine (Finset.card_biUnion_le).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ Finset.card_image_le.trans ?_).trans (Paths.geom_le m L)
    simp
  · intro J R p i c hc
    rw [desc_prim_eq_primAlong b hc]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨p.length, Nat.lt_succ_of_le (Paths.length_le hc), fun f => p.get f, ?_⟩
    simp

end MultilinearJumps.Descent

end
