module

public import MultipleRecurrence.Analysis.SparseCount
public import MultipleRecurrence.Analysis.DescentValues
public import MultipleRecurrence.Analysis.DescentTermination
public import MultipleRecurrence.Analysis.DescentCardinality

/-! # Counting all descendants, and the evaluated site of a start
All descendants of all starts lie in a finite set of size at most
`P₀^t (1 + 2LJ P₀)^{3(m-1)}`, and the evaluated site of a start is `Y + ∑ c₀(l) Z_l`. -/

@[expose] public section

namespace MultilinearJumps.Descent

variable {t m : ℕ}

open Classical in
theorem card_all_desc_le (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m) (Lv J Rt : ℕ) :
    ∃ Dset : Finset (FormalVec t (Lv * J * 2)),
      Dset.card ≤ (valSet b Rt Lv).card ^ t *
        (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1)) ∧
      ∀ (c₀ : Fin t → Fin 2) (i₀ : Fin m) (p : List (Fin m)) (i : Fin m)
        (c : FormalVec t (Lv * J * 2)), IsDesc b Lv J Rt c₀ i₀ p i c → c ∈ Dset := by
  obtain ⟨F, hF, hFm⟩ := card_sparse_vectors_le (Lv * J * 2) (3 * (m - 1)) (valSet b Rt Lv)
  refine ⟨((Fintype.piFinset fun _ : Fin t ↦ valSet b Rt Lv) ×ˢ F).image
    fun pa ↦ (⟨pa.1, pa.2⟩ : FormalVec t (Lv * J * 2)), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul le_rfl hF
  · intro c₀ i₀ p i c hc
    rw [Finset.mem_image]
    refine ⟨(c.prim, c.aux), Finset.mem_product.2 ⟨?_, hFm _ ?_ ?_⟩, rfl⟩
    · rw [Fintype.mem_piFinset]
      intro l
      exact Cardinality.valSet_mono b Rt (Cardinality.desc_length_le hc)
        ((desc_coeff_mem b hc).1 l)
    · rw [← Cardinality.wCount_eq]
      exact desc_wCount_le b hb hm hc
    · intro l
      exact Cardinality.valSet_mono b Rt (Cardinality.desc_length_le hc) ((desc_coeff_mem b hc).2 l)

theorem site_start {A : ℕ} (q : ℕ) [Fact q.Prime] (c₀ : Fin t → Fin 2) (Y : ZMod q)
    (Z : Fin t → ZMod q) (Zaux : Fin A → ZMod q) :
    site q (start (A := A) c₀) Y Z Zaux = Y + ∑ l, ((c₀ l : ℕ) • Z l) := by
  simp [site, start, nsmul_eq_mul]

end MultilinearJumps.Descent

end
