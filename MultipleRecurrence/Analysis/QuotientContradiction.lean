module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import MultipleRecurrence.Analysis.QuotientCount

/-! # The quotient contradiction (proof of Theorem 8.1)

Choosing `r + 1` records in descending ranks, the dimension count of `QuotientCount` gives a
record whose span lies in the span of at most `r + (r + 1) P₁` strictly later records,
contradicting the separation property. -/

@[expose] public section

universe u v

namespace MultilinearJumps

namespace QuotientContradiction

theorem K_le_of_lt {R : Type v} (K : R → ℕ) (r G₀ : ℕ) (e : Fin (r + 1) → R)
    (hdesc : ∀ j : Fin r, K (e j.succ) + G₀ ≤ K (e j.castSucc))
    (j k : Fin (r + 1)) (h : j < k) : K (e k) + G₀ ≤ K (e j) := by
  have key : ∀ d (a : ℕ) (ha : a < r + 1) (hb : a + d + 1 < r + 1),
      K (e ⟨a + d + 1, hb⟩) + G₀ ≤ K (e ⟨a, ha⟩) := by
    intro d
    induction d with
    | zero =>
      intro a ha hb
      exact hdesc ⟨a, by omega⟩
    | succ d ih =>
      intro a ha hb
      have h1 : K (e ⟨a + (d + 1) + 1, hb⟩) + G₀ ≤ K (e ⟨a + d + 1, by omega⟩) :=
        hdesc ⟨a + d + 1, by omega⟩
      have h2 := ih a ha (by omega)
      omega
  obtain ⟨a, ha⟩ := j
  obtain ⟨b, hb⟩ := k
  have hab : a < b := h
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  exact key d a ha hb

end QuotientContradiction

theorem quotient_rank_contradiction {V : Type u} [AddCommGroup V] [Module ℝ V] {R : Type v}
    (L : R → Submodule ℝ V) (K : R → ℕ) (S : Submodule ℝ V) [FiniteDimensional ℝ S]
    (G₀ P₁ : ℕ)
    (e : Fin (Module.finrank ℝ S + 1) → R)
    (hdesc : ∀ j : Fin (Module.finrank ℝ S), K (e j.succ) + G₀ ≤ K (e j.castSucc))
    (hG₀ : ∀ k, G₀ ≤ K (e k))
    (A : Fin (Module.finrank ℝ S + 1) → Finset R) (hAcard : ∀ k, (A k).card ≤ P₁)
    (hlater : ∀ k k', ∀ x ∈ A k', K (e k) + G₀ ≤ K x)
    (hspan : ∀ k, L (e k) ≤ S ⊔ ⨆ x ∈ A k, L x)
    (hsep : ∀ (x : R) (M : ℕ) (es : Fin M → R),
      M ≤ Module.finrank ℝ S + (Module.finrank ℝ S + 1) * P₁ →
      G₀ ≤ K x → (∀ i, K x + G₀ ≤ K (es i)) → ¬ L x ≤ ⨆ i, L (es i)) :
    False := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ V, W = ⨆ k', ⨆ x ∈ A k', L x := ⟨_, rfl⟩
  have hL : ∀ k, (L ∘ e) k ≤ S ⊔ W := fun k =>
    (hspan k).trans (sup_le_sup_left
      (hW ▸ le_iSup (fun k' => ⨆ x ∈ A k', L x) k) _)
  obtain ⟨k, hk⟩ := exists_le_sup_prev_of_finrank S W (L ∘ e) hL
  let F : Finset R := (Finset.univ.filter (fun j : Fin (Module.finrank ℝ S + 1) => j < k)).image e ∪
    Finset.univ.biUnion A
  have hFcard : F.card ≤ Module.finrank ℝ S + (Module.finrank ℝ S + 1) * P₁ := by
    have h1 : ((Finset.univ.filter (fun j : Fin (Module.finrank ℝ S + 1) => j < k)).image e).card
        ≤ Module.finrank ℝ S := by
      refine Finset.card_image_le.trans ?_
      have : (Finset.univ.filter (fun j : Fin (Module.finrank ℝ S + 1) => j < k)).card ≤ k.val := by
        refine le_trans (Finset.card_le_card (t := Finset.Iio k) ?_) (by simp)
        intro x hx
        simpa using hx
      omega
    have h2 : (Finset.univ.biUnion A).card ≤ (Module.finrank ℝ S + 1) * P₁ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ k, (A k).card ≤ ∑ _k : Fin (Module.finrank ℝ S + 1), P₁ :=
            Finset.sum_le_sum fun k _ => hAcard k
        _ = (Module.finrank ℝ S + 1) * P₁ := by simp
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  let es : Fin F.card → R := fun i => ((Finset.equivFin F).symm i).1
  have hmem : ∀ i, es i ∈ F := fun i => ((Finset.equivFin F).symm i).2
  have hle : ∀ x ∈ F, L x ≤ ⨆ i, L (es i) := by
    intro x hx
    refine le_iSup_of_le (Finset.equivFin F ⟨x, hx⟩) ?_
    simp [es]
  refine hsep (e k) F.card es hFcard (hG₀ k) ?_ ?_
  · intro i
    have := hmem i
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion] at this
    rcases this with ⟨j, hj, hje⟩ | ⟨k', hk'⟩
    · rw [← hje]
      exact QuotientContradiction.K_le_of_lt K (Module.finrank ℝ S) G₀ e hdesc j k hj
    · exact hlater k k' _ hk'
  · refine hk.trans (sup_le (iSup_le fun j => iSup_le fun hj => ?_) ?_)
    · refine hle _ ?_
      simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inl ⟨j, hj, rfl⟩
    · rw [hW]
      refine iSup_le fun k' => iSup_le fun x => iSup_le fun hx => hle x ?_
      simp only [F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inr ⟨k', hx⟩

end MultilinearJumps

end
