module

public import Mathlib.Data.Fintype.Prod
public import MultipleRecurrence.Analysis.DescentTree
public import MultipleRecurrence.Analysis.DescentLevels
public import MultipleRecurrence.Analysis.DescentValues

/-! # Levels of formal vectors and site invariance

A formal descendant's level is determined by the formal vector (one more than the largest level at
which it has a nonzero auxiliary coefficient), and an evaluated site depends only on the auxiliary
shifts at which the vector has nonzero coefficients (source lines 811–816). -/

@[expose] public section

namespace MultilinearJumps

namespace Descent

variable {m t : ℕ}

/-- The level of a formal vector: one more than the largest level at which it has a nonzero
auxiliary coefficient, and `0` if its auxiliary part vanishes. -/
noncomputable def auxLevel {L J : ℕ} (c : FormalVec t (L * J * 2)) : ℕ := by
  classical
  exact (Finset.univ.filter fun z ↦ c.aux z ≠ 0).sup fun z ↦ (decodeAux z).1.val + 1

theorem decodeAux_auxIdx {L J : ℕ} (ℓ : Fin L) (k : Fin J) (e : Fin 2) :
    decodeAux (auxIdx ℓ k e) = (ℓ, k, e) := by
  unfold decodeAux auxIdx
  simp only [Equiv.symm_apply_apply]

theorem auxIdx_decodeAux {L J : ℕ} (z : Fin (L * J * 2)) :
    auxIdx (decodeAux z).1 (decodeAux z).2.1 (decodeAux z).2.2 = z := by
  unfold decodeAux auxIdx
  simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem updateLevel_of_ne {q L J : ℕ} (Zold : Fin (L * J * 2) → ZMod q) (ℓ : Fin L)
    (Zℓ : Fin J → ZMod q × ZMod q) (z : Fin (L * J * 2)) (hz : (decodeAux z).1 ≠ ℓ) :
    updateLevel Zold ℓ Zℓ z = Zold z := by
  simp [updateLevel, hz]

theorem updateLevel_auxIdx {q L J : ℕ} (Zold : Fin (L * J * 2) → ZMod q) (ℓ : Fin L)
    (Zℓ : Fin J → ZMod q × ZMod q) (k : Fin J) :
    updateLevel Zold ℓ Zℓ (auxIdx ℓ k 0) = (Zℓ k).1 ∧
      updateLevel Zold ℓ Zℓ (auxIdx ℓ k 1) = (Zℓ k).2 := by
  simp [updateLevel, decodeAux_auxIdx]

theorem site_congr_aux {A : ℕ} (q : ℕ) [Fact q.Prime] (c : FormalVec t A) (Y : ZMod q)
    (Z : Fin t → ZMod q) (Z₁ Z₂ : Fin A → ZMod q) (h : ∀ z, c.aux z ≠ 0 → Z₁ z = Z₂ z) :
    site q c Y Z Z₁ = site q c Y Z Z₂ := by
  unfold site
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : c.aux z = 0
  · simp [hz]
  · rw [h z hz]

theorem auxLevel_start {L J : ℕ} (c₀ : Fin t → Fin 2) :
    auxLevel (start (A := L * J * 2) c₀) = 0 := by
  classical
  unfold auxLevel
  simp [start]

theorem aux_eq_zero_of_auxLevel_le {L J : ℕ} (c : FormalVec t (L * J * 2))
    (z : Fin (L * J * 2)) (hz : auxLevel c ≤ (decodeAux z).1.val) : c.aux z = 0 := by
  classical
  by_contra h
  have : (decodeAux z).1.val + 1 ≤ auxLevel c := by
    unfold auxLevel
    exact Finset.le_sup (f := fun z ↦ (decodeAux z).1.val + 1) (by simpa using h)
  omega

namespace LevelFacts

theorem auxIdx_ne {L J : ℕ} {ℓ ℓ' : Fin L} {k k' : Fin J} {e e' : Fin 2} (h : ℓ ≠ ℓ') :
    auxIdx ℓ k e ≠ auxIdx ℓ' k' e' := fun H ↦ h (Values.auxIdx_inj H).1

end LevelFacts

theorem desc_auxLevel (b : Fin m → ℤ) (hb : Function.Injective b) {L J R : ℕ}
    {c₀ : Fin t → Fin 2} {i₀ : Fin m} {p : List (Fin m)} {i : Fin m}
    {c : FormalVec t (L * J * 2)} (hc : IsDesc b L J R c₀ i₀ p i c) :
    auxLevel c = p.length := by
  classical
  induction hc with
  | start => simpa using auxLevel_start (L := L) (J := J) c₀
  | @step p i c hc hnt hℓ a hai k v hv1 hvR ih =>
    rw [List.length_append, List.length_singleton]
    apply le_antisymm
    · unfold auxLevel
      refine Finset.sup_le fun z hz ↦ ?_
      have hz' : (child b c i a (auxIdx ⟨p.length, hℓ⟩ k 0) (auxIdx ⟨p.length, hℓ⟩ k 1) v).aux z
          ≠ 0 := by simpa using hz
      by_contra hlt
      have hlt' : p.length < (decodeAux z).1.val := by omega
      apply hz'
      have hf := desc_aux_fresh b hc (decodeAux z).1.val (decodeAux z).1.isLt hlt'.le
        (decodeAux z).2.1 (decodeAux z).2.2
      rw [Fin.eta, auxIdx_decodeAux] at hf
      have n1 : z ≠ auxIdx ⟨p.length, hℓ⟩ k 0 := by
        intro H
        rw [H, decodeAux_auxIdx] at hlt'
        simp at hlt'
      have n2 : z ≠ auxIdx ⟨p.length, hℓ⟩ k 1 := by
        intro H
        rw [H, decodeAux_auxIdx] at hlt'
        simp at hlt'
      simp [child, hf, n1, n2]
    · have hf0 := desc_aux_fresh b hc p.length hℓ le_rfl k 0
      have hne : auxIdx ⟨p.length, hℓ⟩ k 0 ≠ auxIdx ⟨p.length, hℓ⟩ k 1 := fun H ↦
        absurd (Values.auxIdx_inj H).2.2 (by decide)
      have hba : ((b a - b i : ℤ) : ℚ) ≠ 0 := by
        have : b a - b i ≠ 0 := sub_ne_zero.mpr fun H ↦ hai (hb H)
        exact_mod_cast this
      have hmem : auxIdx ⟨p.length, hℓ⟩ k 0 ∈ Finset.univ.filter fun z ↦
          (child b c i a (auxIdx ⟨p.length, hℓ⟩ k 0) (auxIdx ⟨p.length, hℓ⟩ k 1) v).aux z ≠ 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [child, hf0, hne, zero_mul, zero_add, ite_true, ite_false, add_zero]
        exact hba
      have := Finset.le_sup (f := fun z : Fin (L * J * 2) ↦ (decodeAux z).1.val + 1) hmem
      simpa [auxLevel, decodeAux_auxIdx] using this

end Descent

end MultilinearJumps

end
