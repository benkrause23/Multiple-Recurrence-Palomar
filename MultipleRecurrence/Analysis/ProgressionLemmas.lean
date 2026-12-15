module

public import MultipleRecurrence.Analysis.ProgressionSetting

/-! # Basic lemmas of the Theorem 8.1 setting

Projections onto coordinate blocks, block dimensions, reference masses and membership in `meets`
(source lines 773–776 and 797). -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Progression

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] {d : ℕ}

theorem proj_apply_self (i : Fin m) (u : Ω i) (v : Amb Ω d) : proj i u v i u = v i u := by
  funext l
  simp [proj]

theorem proj_apply_of_ne (i : Fin m) (u : Ω i) (v : Amb Ω d) (j : Fin m) (w : Ω j)
    (h : (⟨j, w⟩ : Σ i, Ω i) ≠ ⟨i, u⟩) : proj i u v j w = 0 := by
  funext l
  by_cases hj : j = i
  · subst hj
    have hw : w ≠ u := fun e => h (by rw [e])
    simp [proj, hw]
  · simp [proj, hj]

namespace Lemmas

theorem proj_proj (i : Fin m) (u : Ω i) (v : Amb Ω d) : proj i u (proj i u v) = proj i u v := by
  funext j w l
  by_cases h : (⟨j, w⟩ : Σ i, Ω i) = ⟨i, u⟩
  · obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.mp h
    obtain rfl := eq_of_heq hw
    rw [proj_apply_self]
  · rw [proj_apply_of_ne i u _ j w h, proj_apply_of_ne i u _ j w h]

end Lemmas

theorem finrank_blockE [∀ i, Fintype (Ω i)] (i : Fin m) (u : Ω i) :
    Module.finrank ℝ (blockE (Ω := Ω) (d := d) i u) = d := by
  let ev : blockE (Ω := Ω) (d := d) i u →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v => v.1 i u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective ev := by
    constructor
    · rintro ⟨_, z, rfl⟩ ⟨_, z', rfl⟩ h
      have h' : z i u = z' i u := by
        have : proj i u z i u = proj i u z' i u := h
        rwa [proj_apply_self, proj_apply_self] at this
      have : proj i u z = proj i u z' := by
        funext j w l
        by_cases hj : (⟨j, w⟩ : Σ i, Ω i) = ⟨i, u⟩
        · obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.mp hj
          obtain rfl := eq_of_heq hw
          rw [proj_apply_self, proj_apply_self, h']
        · rw [proj_apply_of_ne i u _ j w hj, proj_apply_of_ne i u _ j w hj]
      exact Subtype.ext this
    · intro a
      let z : Amb Ω d := Pi.single i (Pi.single u a)
      refine ⟨⟨proj i u z, z, rfl⟩, ?_⟩
      change proj i u z i u = a
      rw [proj_apply_self]
      simp [z]
  rw [(LinearEquiv.ofBijective ev hbij).finrank_eq]
  simp

theorem dir_le_vblock {q : ℕ} {R : Type} (L : R → Submodule ℝ (Amb Ω d))
    (en : R × ZMod q × ZMod q) (x : Vertex Ω q) : dir L en x ≤ vblock x := by
  rcases x with ⟨i, u⟩ | ⟨i, y, u⟩
  · rintro _ ⟨v, -, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, -, rfl⟩
    exact ⟨v, rfl⟩

theorem refMass_nonneg {q : ℕ} [NeZero q] (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (hh0 : ∀ i u y, 0 ≤ h i u y) (x : Vertex Ω q) : 0 ≤ refMass h x := by
  rcases x with ⟨i, u⟩ | ⟨i, y, u⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => hh0 i u y)
  · exact mul_nonneg (by positivity) (hh0 i u y)

theorem sum_refMass [∀ i, Fintype (Ω i)] {q : ℕ} [NeZero q] (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (hh1 : ∀ i y, ∑ u, h i u y = 1) : ∑ x : Vertex Ω q, refMass h x = 2 * m := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hc : ∑ _y : ZMod q, (1 : ℝ) = q := by simp [ZMod.card]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  have h1 : ∀ i : Fin m, ∑ u : Ω i, refMass h (Sum.inl ⟨i, u⟩ : Vertex Ω q) = 1 := by
    intro i
    simp only [refMass]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [hh1, hc]
    field_simp
  have h2 : ∀ i : Fin m,
      ∑ p : ZMod q × Ω i, refMass h (Sum.inr ⟨i, p⟩ : Vertex Ω q) = 1 := by
    intro i
    rw [Fintype.sum_prod_type]
    simp only [refMass]
    simp only [← Finset.mul_sum, hh1, hc]
    field_simp
  simp only [h1, h2]
  simp
  ring

theorem eq_sum_proj [∀ i, Fintype (Ω i)] (τ : (i : Fin m) → Ω i) (v : Amb Ω d)
    (hv : ∀ i u, u ≠ τ i → v i u = 0) : v = ∑ i, proj i (τ i) v := by
  funext j w l
  have key : ∀ i : Fin m, (∑ i, proj i (τ i) v) j w l = _ := fun _ => rfl
  clear key
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hw : w = τ j
    · subst hw; rw [proj_apply_self]
    · rw [proj_apply_of_ne _ _ _ j w (fun e => hw (eq_of_heq (Sigma.mk.inj_iff.mp e).2)),
        hv j w hw]
  · intro i _ hij
    rw [proj_apply_of_ne _ _ _ j w (fun e => hij (Sigma.mk.inj_iff.mp e).1.symm)]
    rfl
  · simp

theorem mem_meets_inl {q : ℕ} {R : Type} (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (en : R × ZMod q × ZMod q) (i : Fin m) (u : Ω i) :
    (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en ↔ T en.1 i = u := by
  simp only [meets, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.mp (Sum.inl.inj hj)
      exact eq_of_heq hw
    · cases hj
  · rintro rfl
    exact Or.inl ⟨i, rfl⟩

theorem mem_meets_inr {q : ℕ} {R : Type} (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (en : R × ZMod q × ZMod q) (i : Fin m) (y : ZMod q) (u : Ω i) :
    (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en ↔
      T en.1 i = u ∧ en.2.1 + (b i : ZMod q) * en.2.2 = y := by
  simp only [meets, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · cases hj
    · obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hj)
      have := eq_of_heq hw
      exact ⟨(Prod.ext_iff.mp this).2, (Prod.ext_iff.mp this).1⟩
  · rintro ⟨rfl, rfl⟩
    exact Or.inr ⟨i, rfl⟩

end MultilinearJumps.Progression

end
