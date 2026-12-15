module

public import MultipleRecurrence.Analysis.SiteChild
public import MultipleRecurrence.Analysis.DescentLevels
public import MultipleRecurrence.Analysis.DescentSites

/-! # Sites of the children of one level (descent of Theorem 8.1)

For a parent whose auxiliary coefficients of level `ℓ` vanish, the evaluated site and the parent
part `npar` of the common difference do not depend on the level-`ℓ` shifts, the children of batch
`k` carry the fresh pair `(k, 0)`, `(k, 1)` with the coefficients `β` and `β (w + 1)`, and the
evaluated site of the child is `y + β (npar + Z'_k + (w+1) Z''_k)` (source lines 811–821). -/

@[expose] public section

namespace MultilinearJumps.Descent

variable {t m : ℕ} {Lv J : ℕ}

theorem auxIdx_injective {ℓ ℓ' : Fin Lv} {k k' : Fin J} {e e' : Fin 2}
    (h : auxIdx ℓ k e = auxIdx ℓ' k' e') : ℓ = ℓ' ∧ k = k' ∧ e = e' := by
  have h1 := finProdFinEquiv.injective h
  simp only [Prod.mk.injEq] at h1
  obtain ⟨h2, h3⟩ := h1
  have h4 := finProdFinEquiv.injective h2
  simp only [Prod.mk.injEq] at h4
  exact ⟨h4.1, h4.2, h3⟩

theorem lvl_decodeAux_auxIdx (ℓ : Fin Lv) (k : Fin J) (e : Fin 2) :
    decodeAux (auxIdx ℓ k e) = (ℓ, k, e) := by
  simp [decodeAux, auxIdx]

theorem lvl_auxIdx_decodeAux (z : Fin (Lv * J * 2)) :
    auxIdx (decodeAux z).1 (decodeAux z).2.1 (decodeAux z).2.2 = z := by
  simp only [decodeAux, auxIdx, Prod.mk.eta, Equiv.apply_symm_apply]

theorem lvl_updateLevel_auxIdx {q : ℕ} (Zold : Fin (Lv * J * 2) → ZMod q) (ℓ : Fin Lv)
    (Zℓ : Fin J → ZMod q × ZMod q) (k : Fin J) :
    updateLevel Zold ℓ Zℓ (auxIdx ℓ k 0) = (Zℓ k).1 ∧
      updateLevel Zold ℓ Zℓ (auxIdx ℓ k 1) = (Zℓ k).2 := by
  simp [updateLevel, lvl_decodeAux_auxIdx]

theorem lvl_updateLevel_of_ne {q : ℕ} (Zold : Fin (Lv * J * 2) → ZMod q) (ℓ : Fin Lv)
    (Zℓ : Fin J → ZMod q × ZMod q) (z : Fin (Lv * J * 2)) (hz : ∀ k e, z ≠ auxIdx ℓ k e) :
    updateLevel Zold ℓ Zℓ z = Zold z := by
  unfold updateLevel
  by_cases h : (decodeAux z).1 = ℓ
  · exfalso
    apply hz (decodeAux z).2.1 (decodeAux z).2.2
    rw [← h, lvl_auxIdx_decodeAux]
  · simp [h]

/-- The auxiliary coefficient of a parent at level `ℓ` vanishes (the parent is fresh at `ℓ`). -/
def FreshAt (c : FormalVec t (Lv * J * 2)) (ℓ : Fin Lv) : Prop :=
  ∀ k e, c.aux (auxIdx ℓ k e) = 0

theorem updateLevel_eq_of_aux {q : ℕ} [Fact q.Prime] (Zold : Fin (Lv * J * 2) → ZMod q) (ℓ : Fin Lv)
    (Zℓ : Fin J → ZMod q × ZMod q) (c : FormalVec t (Lv * J * 2)) (hc : FreshAt c ℓ)
    (l : Fin (Lv * J * 2)) :
    (c.aux l : ZMod q) * updateLevel Zold ℓ Zℓ l = (c.aux l : ZMod q) * Zold l := by
  by_cases h : c.aux l = 0
  · simp [h]
  · rw [lvl_updateLevel_of_ne Zold ℓ Zℓ l]
    intro k e hl
    exact h (hl ▸ hc k e)

theorem site_updateLevel (q : ℕ) [Fact q.Prime] (Zold : Fin (Lv * J * 2) → ZMod q) (ℓ : Fin Lv)
    (Zℓ : Fin J → ZMod q × ZMod q) (c : FormalVec t (Lv * J * 2)) (hc : FreshAt c ℓ)
    (Y : ZMod q) (Z : Fin t → ZMod q) :
    site q c Y Z (updateLevel Zold ℓ Zℓ) = site q c Y Z Zold := by
  unfold site
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ updateLevel_eq_of_aux Zold ℓ Zℓ c hc l

theorem npar_updateLevel (q : ℕ) [Fact q.Prime] (b : Fin m → ℤ) (Zold : Fin (Lv * J * 2) → ZMod q)
    (ℓ : Fin Lv) (Zℓ : Fin J → ZMod q × ZMod q) (c : FormalVec t (Lv * J * 2)) (hc : FreshAt c ℓ)
    (i : Fin m) (Z : Fin t → ZMod q) :
    npar q b c i Z (updateLevel Zold ℓ Zℓ) = npar q b c i Z Zold := by
  unfold npar
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases hl : auxOwner c i l with _ | a'
  · rfl
  · simp only
    rw [updateLevel_eq_of_aux Zold ℓ Zℓ c hc l]

theorem child_aux_auxIdx (b : Fin m → ℤ) (c : FormalVec t (Lv * J * 2)) (ℓ : Fin Lv)
    (hc : FreshAt c ℓ) (i a : Fin m) (k : Fin J) (v : ℕ) (k' : Fin J) (e' : Fin 2) :
    (child b c i a (auxIdx ℓ k 0) (auxIdx ℓ k 1) v).aux (auxIdx ℓ k' e') =
      if k' = k then (if e' = 0 then ((b a - b i : ℤ) : ℚ) else ((b a - b i : ℤ) : ℚ) * v)
      else 0 := by
  simp only [child, hc k' e', zero_mul, zero_add]
  by_cases hk : k' = k
  · subst hk
    fin_cases e'
    · have : auxIdx ℓ k' 0 ≠ auxIdx ℓ k' 1 := fun h ↦ by
        have := (auxIdx_injective h).2.2
        exact absurd this (by decide)
      simp [this]
    · have : auxIdx ℓ k' 1 ≠ auxIdx ℓ k' 0 := fun h ↦ by
        have := (auxIdx_injective h).2.2
        exact absurd this (by decide)
      simp [this]
  · have h1 : auxIdx ℓ k' e' ≠ auxIdx ℓ k 0 := fun h ↦ hk (auxIdx_injective h).2.1
    have h2 : auxIdx ℓ k' e' ≠ auxIdx ℓ k 1 := fun h ↦ hk (auxIdx_injective h).2.1
    simp [h1, h2, hk]

theorem site_child_level (q : ℕ) [Fact q.Prime] (b : Fin m → ℤ)
    (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q) (ℓ : Fin Lv)
    (c : FormalVec t (Lv * J * 2)) (hc : FreshAt c ℓ)
    (hden : (∀ l, (((c.prim l).den : ℕ) : ZMod q) ≠ 0) ∧ ∀ l, (((c.aux l).den : ℕ) : ZMod q) ≠ 0)
    (i a : Fin m) (hai : a ≠ i) (k : Fin J) (w : ℕ) (Y : ZMod q) (Z : Fin t → ZMod q)
    (Zold : Fin (Lv * J * 2) → ZMod q) (Zℓ : Fin J → ZMod q × ZMod q) :
    site q (child b c i a (auxIdx ℓ k 0) (auxIdx ℓ k 1) (w + 1)) Y Z (updateLevel Zold ℓ Zℓ) =
      site q c Y Z Zold + ((b a - b i : ℤ) : ZMod q) *
        (npar q b c i Z Zold + (Zℓ k).1 + ((w + 1 : ℕ) : ZMod q) * (Zℓ k).2) := by
  have hz : auxIdx ℓ k 0 ≠ auxIdx ℓ k 1 := fun h ↦ by
    have := (auxIdx_injective h).2.2
    exact absurd this (by decide)
  rw [site_child q b hbq c i a hai (auxIdx ℓ k 0) (auxIdx ℓ k 1) hz (hc k 0) (hc k 1) (w + 1) hden
    Y Z (updateLevel Zold ℓ Zℓ), site_updateLevel q Zold ℓ Zℓ c hc, npar_updateLevel q b Zold ℓ Zℓ c
    hc, (lvl_updateLevel_auxIdx Zold ℓ Zℓ k).1, (lvl_updateLevel_auxIdx Zold ℓ Zℓ k).2]

end MultilinearJumps.Descent

end
