module

public import MultipleRecurrence.Nilseq.LiftHeight

/-! # Property N4 layer: the rational section of `H₁ → H₁ / 𝔥_s`

Given an adapted basis `b'` of `H₁` (weights `w'`) and the quotient basis `bbar` of `H₁/𝔥_s`
consisting of the images of the `b' i` with `w' i ≤ s` (`bbar k = redQ (b' (e k))`), the section
`σ (bbar k) = b' (e k)` is a rational linear section of `redQ`; it maps layers into layers, and its
coordinates in `b` are the entries `b.repr (b' k)` (source line 301, "rational linear sections").
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W66D

/-- the hypotheses relating the adapted basis `b'` of `H₁` and the quotient basis `bbar` -/
structure SecData {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
    {ιb : Type*} [Fintype ιb] (bbar : Module.Basis ιb ℚ (Hq F W)) {d₁ : ℕ}
    (b' : Module.Basis (Fin d₁) ℚ (H1 F W)) (w' : Fin d₁ → ℕ) (e : ιb → Fin d₁) : Prop where
  hl : ∀ j, (FH F W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i})
  hbar : ∀ k, bbar k = redQ F W (b' (e k))
  hrange : ∀ i, w' i ≤ s → ∃ k, e k = i

section Sec
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L (s + 1)} {W : LieSubalgebra ℚ F.AssociatedGraded}
  {ιb : Type*} [Fintype ιb] {bbar : Module.Basis ιb ℚ (Hq F W)} {d₁ : ℕ}
  {b' : Module.Basis (Fin d₁) ℚ (H1 F W)} {w' : Fin d₁ → ℕ} {e : ιb → Fin d₁}

theorem SecData.redQ_eq_zero (h : SecData F W bbar b' w' e) {i : Fin d₁} (hi : ¬ w' i ≤ s) :
    redQ F W (b' i) = 0 := by
  rw [redQ_eq_zero_iff]
  have h1 : b' i ∈ (FH F W).layer (w' i) := by
    rw [h.hl]; exact Submodule.subset_span ⟨i, by simp, rfl⟩
  exact (FH F W).antitone (by omega) h1

theorem SecData.e_injective (h : SecData F W bbar b' w' e) : Function.Injective e := by
  intro k k' hkk
  apply bbar.injective
  rw [h.hbar, h.hbar, hkk]

theorem SecData.w_le (h : SecData F W bbar b' w' e) (k : ιb) : w' (e k) ≤ s := by
  by_contra hk
  have h0 := h.redQ_eq_zero hk
  rw [← h.hbar] at h0
  exact bbar.ne_zero k h0

/-- the rational linear section `σ (bbar k) = b' (e k)` -/
noncomputable def sect (b' : Module.Basis (Fin d₁) ℚ (H1 F W)) (bbar : Module.Basis ιb ℚ (Hq F W))
    (e : ιb → Fin d₁) : Hq F W →ₗ[ℚ] H1 F W :=
  bbar.constr ℚ (fun k => b' (e k))

theorem sect_basis (k : ιb) : sect b' bbar e (bbar k) = b' (e k) := by
  rw [sect, Module.Basis.constr_basis]

theorem SecData.redQ_sect (h : SecData F W bbar b' w' e) (x : Hq F W) :
    redQ F W (sect b' bbar e x) = x := by
  have : (redQ F W).comp (sect b' bbar e) = LinearMap.id := by
    apply bbar.ext
    intro k
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [sect_basis, ← h.hbar]
  exact LinearMap.congr_fun this x

theorem SecData.sect_layer (h : SecData F W bbar b' w' e) {j : ℕ} {x : Hq F W}
    (hx : x ∈ (FHq F W).layer j) : sect b' bbar e x ∈ (FH F W).layer j := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' := hy
  clear hy
  rw [h.hl] at hy'
  induction hy' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := hz
    by_cases hws : w' i ≤ s
    · obtain ⟨k, rfl⟩ := h.hrange i hws
      change sect b' bbar e (redQ F W (b' (e k))) ∈ _
      rw [← h.hbar, sect_basis]
      rw [h.hl]; exact Submodule.subset_span ⟨e k, hi, rfl⟩
    · change sect b' bbar e (redQ F W (b' i)) ∈ _
      rw [h.redQ_eq_zero hws, map_zero]; exact Submodule.zero_mem _
  | zero => 
    change sect b' bbar e (redQ F W 0) ∈ _
    rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    change sect b' bbar e (redQ F W (u + v)) ∈ _
    rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    change sect b' bbar e (redQ F W (c • u)) ∈ _
    rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hu

/-- coordinates of `redQ`: `(redQ h)_j = h_{e j}` -/
theorem SecData.repr_redQ (h : SecData F W bbar b' w' e) (x : H1 F W) (j : ιb) :
    bbar.repr (redQ F W x) j = b'.repr x (e j) := by
  classical
  conv_lhs => rw [← b'.sum_repr x]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (e j)]
  · have : redQ F W (b' (e j)) = bbar j := (h.hbar j).symm
    rw [this]; simp [mul_comm]
  · intro k _ hk
    by_cases hws : w' k ≤ s
    · obtain ⟨k', rfl⟩ := h.hrange k hws
      rw [← h.hbar]
      have : k' ≠ j := fun hh => hk (by rw [hh])
      simp [this]
    · rw [h.redQ_eq_zero hws]; simp
  · intro hh; exact absurd (Finset.mem_univ _) hh

end Sec

end W66D
end MultilinearJumps.Nilseq

end
