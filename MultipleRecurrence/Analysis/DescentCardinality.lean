module

public import MultipleRecurrence.Analysis.SparseCount
public import MultipleRecurrence.Analysis.DescentValues
public import MultipleRecurrence.Analysis.DescentTermination
public import MultipleRecurrence.Analysis.DescentPaths

/-! # The number of descendants and of terminal formal sites
Proof of Theorem 8.1 (source lines 823–826): all descendants of one start lie in a finite set of
size at most `(m+1)^L (1 + 2LJ P₀)^{3(m-1)}`, and all terminal descendants of all starts lie in a
finite set of size at most `(1 + t P₀)^{2(m-1)} (1 + 2LJ P₀)^{3(m-1)}`. -/

@[expose] public section

namespace MultilinearJumps.Descent

variable {t m : ℕ}

namespace Cardinality

theorem desc_length_le {b : Fin m → ℤ} {L J R : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m}
    {p : List (Fin m)} {i : Fin m} {c : FormalVec t (L * J * 2)}
    (hc : IsDesc b L J R c₀ i₀ p i c) : p.length ≤ L := by
  induction hc with
  | start => simp
  | @step p i c hc hnt hℓ a hai k v hv1 hvR ih => simpa using hℓ

theorem factorProds_mono (b : Fin m → ℤ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    factorProds b ℓ ⊆ factorProds b ℓ' := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (by simp only [factorProds]; exact Finset.subset_union_left)

theorem valSet_mono (b : Fin m → ℤ) (R : ℕ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    valSet b R ℓ ⊆ valSet b R ℓ' :=
  Finset.mul_subset_mul_left (factorProds_mono b h)

theorem wCount_eq {A : ℕ} (c : FormalVec t A) :
    wCount c = (Finset.univ.filter fun l ↦ c.aux l ≠ 0).card := by
  simp [wCount, auxSupp]

theorem kCount_eq {A : ℕ} (c : FormalVec t A) :
    kCount c = (Finset.univ.filter fun l ↦ c.prim l ≠ 0).card := by
  simp [kCount, primSupp]

end Cardinality

open Classical in
theorem card_desc_le (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m) (L J R : ℕ)
    (c₀ : Fin t → Fin 2) (i₀ : Fin m) :
    ∃ D : Finset (FormalVec t (L * J * 2)),
      D.card ≤ (m + 1) ^ L * (1 + L * J * 2 * (valSet b R L).card) ^ (3 * (m - 1)) ∧
      ∀ (p : List (Fin m)) (i : Fin m) (c : FormalVec t (L * J * 2)),
        IsDesc b L J R c₀ i₀ p i c → c ∈ D := by
  obtain ⟨P, hP, hPm⟩ := card_desc_prim_le b L c₀ i₀ (t := t)
  obtain ⟨F, hF, hFm⟩ := card_sparse_vectors_le (L * J * 2) (3 * (m - 1)) (valSet b R L)
  refine ⟨(P ×ˢ F).image fun pa ↦ (⟨pa.1, pa.2⟩ : FormalVec t (L * J * 2)), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul hP hF
  · intro p i c hc
    rw [Finset.mem_image]
    refine ⟨(c.prim, c.aux), Finset.mem_product.2 ⟨hPm J R p i c hc, hFm _ ?_ ?_⟩, rfl⟩
    · rw [← Cardinality.wCount_eq]
      exact desc_wCount_le b hb hm hc
    · intro l
      exact Cardinality.valSet_mono b R (Cardinality.desc_length_le hc) ((desc_coeff_mem b hc).2 l)

open Classical in
theorem card_terminal_le (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m) (L J R : ℕ) :
    ∃ T : Finset (FormalVec t (L * J * 2)),
      T.card ≤ (1 + t * (valSet b R L).card) ^ (2 * (m - 1)) *
        (1 + L * J * 2 * (valSet b R L).card) ^ (3 * (m - 1)) ∧
      ∀ (c₀ : Fin t → Fin 2) (i₀ : Fin m) (p : List (Fin m)) (i : Fin m)
        (c : FormalVec t (L * J * 2)),
        IsDesc b L J R c₀ i₀ p i c → IsTerminal (m := m) c → c ∈ T := by
  obtain ⟨P, hP, hPm⟩ := card_sparse_vectors_le t (2 * (m - 1)) (valSet b R L)
  obtain ⟨F, hF, hFm⟩ := card_sparse_vectors_le (L * J * 2) (3 * (m - 1)) (valSet b R L)
  refine ⟨(P ×ˢ F).image fun pa ↦ (⟨pa.1, pa.2⟩ : FormalVec t (L * J * 2)), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul hP hF
  · intro c₀ i₀ p i c hc hT
    rw [Finset.mem_image]
    have hlen := Cardinality.desc_length_le hc
    refine ⟨(c.prim, c.aux), Finset.mem_product.2 ⟨hPm _ ?_ ?_, hFm _ ?_ ?_⟩, rfl⟩
    · rw [← Cardinality.kCount_eq]
      exact hT.le
    · intro l
      exact Cardinality.valSet_mono b R hlen ((desc_coeff_mem b hc).1 l)
    · rw [← Cardinality.wCount_eq]
      exact desc_wCount_le b hb hm hc
    · intro l
      exact Cardinality.valSet_mono b R hlen ((desc_coeff_mem b hc).2 l)

end MultilinearJumps.Descent

end
