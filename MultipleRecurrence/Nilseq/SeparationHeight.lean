module

public import MultipleRecurrence.Nilseq.SeparationCoord
public import MultipleRecurrence.Nilseq.CompatUnique
public import OAI.Combinatorics.Progressions.Nilpotent.CyclicNiltestApproximation
public import OAI.Combinatorics.Progressions.Estimates.SquarefreePermutationFiltration
public import MultipleRecurrence.Nilseq.LabelExt

/-! # Property N4 layer: Step 3, heights of extended algebras

The extension `extendLabels` of a rational subalgebra of controlled height, and the product bases
`piModel M Λ'`, are again controlled (`extendLabels_height`, `basisControlled_pi`), with a
bound that only depends on the number of labels and the complexity `t` of the label models. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace W72A

section RatHeight
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L)

theorem rationalLogHeight_zero : rationalLogHeight 0 = 0 := by
  simp [rationalLogHeight]

theorem ratHeight_bot {p : ℝ} : MGSub.RatHeightLE b p (⊥ : Submodule ℚ L) :=
  ⟨0, fun i => i.elim0, by simp, fun i => i.elim0⟩

theorem ratHeight_of_fintype {p : ℝ} {κ : Type*} [Fintype κ] (v : κ → L)
    (hv : ∀ k j, rationalLogHeight (b.repr (v k) j) ≤ p) :
    MGSub.RatHeightLE b p (Submodule.span ℚ (Set.range v)) := by
  refine ⟨Fintype.card κ, v ∘ (Fintype.equivFin κ).symm, ?_, fun i j => hv _ j⟩
  rw [(Equiv.surjective _).range_comp]

theorem range_append' {α : Type*} {k₁ k₂ : ℕ} (u : Fin k₁ → α) (v : Fin k₂ → α) :
    Set.range (Fin.append u v) = Set.range u ∪ Set.range v := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact Or.inl ⟨a, rfl⟩
    · rw [Fin.append_right]; exact Or.inr ⟨a, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨Fin.castAdd _ a, by rw [Fin.append_left]⟩
    · exact ⟨Fin.natAdd _ a, by rw [Fin.append_right]⟩

theorem ratHeight_sup {p : ℝ} {V₁ V₂ : Submodule ℚ L} (h₁ : MGSub.RatHeightLE b p V₁)
    (h₂ : MGSub.RatHeightLE b p V₂) : MGSub.RatHeightLE b p (V₁ ⊔ V₂) := by
  obtain ⟨k₁, v₁, hv₁, hh₁⟩ := h₁
  obtain ⟨k₂, v₂, hv₂, hh₂⟩ := h₂
  refine ⟨k₁ + k₂, Fin.append v₁ v₂, ?_, ?_⟩
  · rw [range_append', Submodule.span_union, hv₁, hv₂]
  · intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hh₁ a j
    · rw [Fin.append_right]; exact hh₂ a j

end RatHeight

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {s : ℕ} (M : Λ → LabelModel s)

theorem mem_layer_pi (Λ' : Finset Λ) (n : ℕ) (x : ∀ ℓ : Λ', (M ℓ).L) :
    x ∈ (piModel M Λ').filtration.layer n ↔ ∀ ℓ : Λ', x ℓ ∈ (M ℓ).D.filtration.layer n :=
  NilpotentLieFiltration.mem_pi_layer _ n x

theorem ratHeight_map_incl {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) {p : ℝ} (hp : 0 ≤ p)
    {V : Submodule ℚ (∀ ℓ : Λ₁, (M ℓ).L)}
    (hV : MGSub.RatHeightLE (piModel M Λ₁).basis p V) :
    MGSub.RatHeightLE (piModel M Λ₂).basis p (V.map (inclLie M h).toLinearMap) := by
  obtain ⟨k, v, hv, hh⟩ := hV
  refine ⟨k, fun i => inclLie M h (v i), ?_, ?_⟩
  · rw [← hv, Submodule.map_span, ← Set.range_comp]
    rfl
  · intro i j
    obtain ⟨ℓ, a, rfl⟩ := exists_bidx M Λ₂ j
    rw [repr_rat]
    change rationalLogHeight (((M ℓ).D.basis.repr (inclLie M h (v i) ℓ)) a) ≤ p
    rw [inclLie_apply]
    by_cases hℓ : ℓ.1 ∈ Λ₁
    · simp only [hℓ, ↓reduceDIte]
      have := hh i (bidx M Λ₁ ⟨ℓ.1, hℓ⟩ a)
      rwa [repr_rat] at this
    · simp only [hℓ, ↓reduceDIte, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      rw [rationalLogHeight_zero]; exact hp

/-- the part of the layer `n` supported on the labels of `Λ₂ ∖ Λ₁` -/
def missSub {Λ₁ Λ₂ : Finset Λ} (_h : Λ₁ ⊆ Λ₂) (n : ℕ) : Submodule ℚ (∀ ℓ : Λ₂, (M ℓ).L) where
  carrier := {x | (∀ ℓ : Λ₂, ℓ.1 ∈ Λ₁ → x ℓ = 0) ∧ x ∈ (piModel M Λ₂).filtration.layer n}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨fun ℓ hℓ => by simp [hx1 ℓ hℓ, hy1 ℓ hℓ], Submodule.add_mem _ hx2 hy2⟩
  zero_mem' := ⟨fun _ _ => rfl, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    exact ⟨fun ℓ hℓ => by simp [hx1 ℓ hℓ], Submodule.smul_mem _ c hx2⟩

theorem ext_eq_sup {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) (U : MGSub (piModel M Λ₁).filtration)
    (α : MultiIndex) (hα : α ≠ 0) :
    (extendLabels M h U).U α = (U.U α).map (inclLie M h).toLinearMap ⊔ missSub M h (deg α) := by
  apply le_antisymm
  · intro x hx
    rw [extendLabels_U M h U α hα] at hx
    have hx1 := hx.1
    have hx2 := hx.2
    rw [Submodule.mem_sup]
    refine ⟨inclLie M h (projLie M h x), ⟨projLie M h x, hx2, rfl⟩,
      x - inclLie M h (projLie M h x), ⟨?_, ?_⟩, by simp⟩
    · intro ℓ hℓ
      change x ℓ - inclLie M h (projLie M h x) ℓ = 0
      rw [inclLie_apply]
      simp only [hℓ, ↓reduceDIte]
      change x ℓ - x ⟨ℓ.1, h (by exact hℓ)⟩ = 0
      simp
    · rw [mem_layer_pi] at hx1 ⊢
      intro ℓ
      change x ℓ - inclLie M h (projLie M h x) ℓ ∈ _
      rw [inclLie_apply]
      by_cases hℓ : ℓ.1 ∈ Λ₁
      · simp only [hℓ, ↓reduceDIte]
        change x ℓ - x ℓ ∈ _
        simp
      · simp only [hℓ, ↓reduceDIte, sub_zero]
        exact hx1 ℓ
  · rw [sup_le_iff]
    constructor
    · rintro _ ⟨u, hu, rfl⟩
      rw [extendLabels_U M h U α hα]
      refine ⟨?_, ?_⟩
      · have hu' := U.le_layer α hu
        rw [mem_layer_pi] at hu' ⊢
        intro ℓ
        change inclLie M h u ℓ ∈ _
        rw [inclLie_apply]
        by_cases hℓ : ℓ.1 ∈ Λ₁
        · simp only [hℓ, ↓reduceDIte]; exact hu' ⟨ℓ.1, hℓ⟩
        · simp only [hℓ, ↓reduceDIte]; exact Submodule.zero_mem _
      · change projLie M h (inclLie M h u) ∈ _
        rw [projLie_inclLie]; exact hu
    · rintro z ⟨hz1, hz2⟩
      rw [extendLabels_U M h U α hα]
      refine ⟨hz2, ?_⟩
      have : projLie M h z = 0 := by
        funext ℓ
        exact hz1 ⟨ℓ.1, h ℓ.2⟩ ℓ.2
      rw [this]
      exact Submodule.zero_mem _

theorem ratHeight_missSub {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) {t : ℝ} (ht : 0 ≤ t)
    (hgeo : ∀ ℓ, (M ℓ).D.GeometryComplexityLE t) (n : ℕ) (hn1 : 1 ≤ n) :
    MGSub.RatHeightLE (piModel M Λ₂).basis t (missSub M h n) := by
  classical
  by_cases hn : n ≤ s
  · set j : Fin (s + 1) := ⟨n - 1, by omega⟩ with hj
    have hjn : j.val + 1 = n := by simp [hj]; omega
    let w : (Σ ℓ : Λ₂, Fin (Module.finrank ℚ ((M ℓ).D.filtration.layer (j.val + 1)))) →
        (∀ ℓ : Λ₂, (M ℓ).L) := fun κ =>
      if κ.1.1 ∈ Λ₁ then 0 else Pi.single (M := fun ℓ : Λ₂ => (M ℓ).L) κ.1
        (((M κ.1).D.layerBasis j κ.2 : (M κ.1).D.filtration.layer (j.val + 1)) : (M κ.1).L)
    have hw : ∀ κ jj, rationalLogHeight ((piModel M Λ₂).basis.repr (w κ) jj) ≤ t := by
      intro κ jj
      obtain ⟨ℓ', a, rfl⟩ := exists_bidx M Λ₂ jj
      rw [repr_rat]
      by_cases hκ : κ.1.1 ∈ Λ₁
      · simp only [w, hκ, ↓reduceIte, Pi.zero_apply, map_zero, Finsupp.coe_zero]
        rw [rationalLogHeight_zero]; exact ht
      · simp only [w, hκ, ↓reduceIte]
        by_cases hℓ : ℓ' = κ.1
        · subst hℓ
          rw [Pi.single_eq_same]
          exact (hgeo _).2.2.2 j κ.2 a
        · rw [Pi.single_eq_of_ne hℓ, map_zero, Finsupp.coe_zero, Pi.zero_apply,
            rationalLogHeight_zero]
          exact ht
    have key : missSub M h n = Submodule.span ℚ (Set.range w) := by
      apply le_antisymm
      · rintro x ⟨hx1, hx2⟩
        have hxs : x = ∑ ℓ : Λ₂, Pi.single (M := fun ℓ : Λ₂ => (M ℓ).L) ℓ (x ℓ) :=
          (Finset.univ_sum_single x).symm
        rw [hxs]
        refine Submodule.sum_mem _ (fun ℓ _ => ?_)
        by_cases hℓ : ℓ.1 ∈ Λ₁
        · rw [hx1 ℓ hℓ]; simp
        · have hxl : x ℓ ∈ (M ℓ).D.filtration.layer (j.val + 1) := by
            rw [hjn]; exact (mem_layer_pi M _ _ _).mp hx2 ℓ
          have hsum := ((M ℓ).D.layerBasis j).sum_repr ⟨x ℓ, hxl⟩
          have hsum' : x ℓ = ∑ k, ((M ℓ).D.layerBasis j).repr ⟨x ℓ, hxl⟩ k •
              (((M ℓ).D.layerBasis j k : (M ℓ).D.filtration.layer (j.val + 1)) : (M ℓ).L) := by
            have := congrArg Subtype.val hsum
            simp only [Submodule.coe_sum, Submodule.coe_smul] at this
            exact this.symm
          have hsingle : ∀ (r : ℕ) (c : Fin r → ℚ) (v : Fin r → (M ℓ).L),
              Pi.single (M := fun ℓ : Λ₂ => (M ℓ).L) ℓ (∑ k, c k • v k) =
                ∑ k, c k • Pi.single (M := fun ℓ : Λ₂ => (M ℓ).L) ℓ (v k) := by
            intro r c v
            have := map_sum (LinearMap.single ℚ (fun ℓ : Λ₂ => (M ℓ).L) ℓ) (fun k => c k • v k) Finset.univ
            simp only [map_smul, LinearMap.single_apply] at this
            exact this
          have := congrArg (Pi.single (M := fun ℓ : Λ₂ => (M ℓ).L) ℓ) hsum'
          rw [this, hsingle]
          refine Submodule.sum_mem _ (fun k _ => ?_)
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨ℓ, k⟩, ?_⟩)
          simp [w, hℓ]
      · rw [Submodule.span_le]
        rintro _ ⟨κ, rfl⟩
        by_cases hκ : κ.1.1 ∈ Λ₁
        · simp only [w, hκ, ↓reduceIte]; exact Submodule.zero_mem _
        · simp only [w, hκ, ↓reduceIte]
          refine ⟨fun ℓ hℓ => ?_, ?_⟩
          · have hne : ℓ ≠ κ.1 := fun e => hκ (e ▸ hℓ)
            exact Pi.single_eq_of_ne hne _
          · rw [mem_layer_pi]
            intro ℓ
            by_cases hℓ : ℓ = κ.1
            · subst hℓ
              rw [Pi.single_eq_same, ← hjn]
              exact ((M _).D.layerBasis j κ.2).property
            · rw [Pi.single_eq_of_ne hℓ]; exact Submodule.zero_mem _
    rw [key]
    exact ratHeight_of_fintype _ w hw
  · have hbot : (piModel M Λ₂).filtration.layer n = ⊥ :=
      NilpotentLieFiltration.layer_eq_bot_above_step _ (by omega)
    have : missSub M h n = ⊥ := by
      apply bot_unique
      rintro x ⟨_, hx2⟩
      rw [hbot] at hx2
      exact hx2
    rw [this]
    exact ratHeight_bot _

theorem extendLabels_height {Λ₁ Λ₂ : Finset Λ} (h : Λ₁ ⊆ Λ₂) {t : ℝ} (ht : 0 ≤ t)
    (hgeo : ∀ ℓ, (M ℓ).D.GeometryComplexityLE t) (U : MGSub (piModel M Λ₁).filtration)
    (hU : U.HeightLE (piModel M Λ₁).basis t) :
    (extendLabels M h U).HeightLE (piModel M Λ₂).basis t := by
  intro α
  by_cases hα : α = 0
  · subst hα
    have : (extendLabels M h U).U 0 = ⊥ := (extendLabels M h U).zero_eq
    rw [this]
    exact ratHeight_bot _
  · rw [ext_eq_sup M h U α hα]
    refine ratHeight_sup _ (ratHeight_map_incl M h ht (hU α)) ?_
    refine ratHeight_missSub M h ht hgeo _ ?_
    rcases Nat.eq_zero_or_pos (deg α) with h0 | h0
    · exact absurd ((TauAux.deg_eq_zero_iff α).mp h0) hα
    · exact h0

theorem basisControlled_pi (Λ' : Finset Λ) {p : ℝ} (hp : 0 ≤ p) (hcard : (Λ'.card : ℝ) ≤ p)
    (hgeo : ∀ ℓ, (M ℓ).D.GeometryComplexityLE p) :
    BasisControlled (piModel M Λ').basis ((p + 2) ^ 2) := by
  have h := RationalFilteredNilmanifold.pi_geometry (fun ℓ : Λ' => (M ℓ).D) hp
    (by simpa using hcard) (fun ℓ => hgeo ℓ)
  exact ⟨by simpa using h.1, h.2.2.1⟩

/-- the multigraded subalgebra `0` -/
def botSub {L : Type*} [LieRing L] [LieAlgebra ℚ L] {n : ℕ} (F : NilpotentLieFiltration L n) :
    MGSub F where
  U _ := ⊥
  le_layer _ := bot_le
  zero_eq := rfl
  lie_mem := by
    intro α β x y hx hy
    simp only [Submodule.mem_bot] at hx hy
    subst hx
    simp

/-- the full subalgebra `⊕_α v^α 𝔤_{|α|}` on the labels of `Λ₂`: the extension of `0` on no labels -/
noncomputable def fullSub {Λ₂ : Finset Λ} (h : (∅ : Finset Λ) ⊆ Λ₂) :
    MGSub (piModel M Λ₂).filtration :=
  extendLabels M h (botSub (piModel M ∅).filtration)

theorem fullSub_height {Λ₂ : Finset Λ} (h : (∅ : Finset Λ) ⊆ Λ₂) {t : ℝ} (ht : 0 ≤ t)
    (hgeo : ∀ ℓ, (M ℓ).D.GeometryComplexityLE t) :
    (fullSub M h).HeightLE (piModel M Λ₂).basis t :=
  extendLabels_height M h ht hgeo _ (fun _ => ratHeight_bot _)

theorem realif_empty_eq_zero (x : ℝ ⊗[ℚ] (∀ ℓ : (∅ : Finset Λ), (M ℓ).L)) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r f =>
    rw [Subsingleton.elim f 0]; simp
  | add x y hx hy => simp [hx, hy]

theorem qpi_inExp_fullSub {Λ₂ : Finset Λ} (h : (∅ : Finset Λ) ⊆ Λ₂) :
    (qpi M Λ₂).InExp (fullSub M h) := by
  unfold fullSub
  rw [inExp_extendLabels M h _ _ (qpi_normalized M Λ₂), restrictLabels_qpi]
  intro α
  rw [realif_empty_eq_zero M (coefficients (qpi M ∅).log α)]
  exact Submodule.zero_mem _

/-- the trivial splitting for the full subalgebra -/
noncomputable def splitFull {Λ₂ : Finset Λ} (h : (∅ : Finset Λ) ⊆ Λ₂) {A : Var → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i, 0 < A i) :
    Splitting (piModel M Λ₂).basis A B 1 (fullSub M h) (qpi M Λ₂) :=
  splitTrivial M hB hA _ (qpi_inExp_fullSub M h)

end
end W72A

end MultilinearJumps.Nilseq

end
