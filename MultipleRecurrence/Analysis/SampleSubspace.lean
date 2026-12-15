module

public import MultipleRecurrence.Analysis.Sample
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Probability.Independence.Basic

/-! # Lemma `sample` inside a subspace, and the trial count
Transport of Lemma `sample` to a finite-dimensional subspace `V` of an abstract real vector space,
for a finite sample space with discrete pairwise independence, and the arithmetic of the trial
count `⌈100 d² / κ²⌉`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

universe u v

namespace MultilinearJumps

namespace SampleSubspace

section Aux

variable {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {H : Type v}

private lemma measurableSet_fin (s : Set Ω) : MeasurableSet s := (Set.toFinite s).measurableSet

private lemma measure_preimage_finset (μ : Measure Ω) (f : Ω → H) (s : Finset H) :
    μ (f ⁻¹' (↑s : Set H)) = ∑ x ∈ s, μ (f ⁻¹' {x}) := by
  have : f ⁻¹' (↑s : Set H) = ⋃ x ∈ s, f ⁻¹' {x} := by
    ext ω; simp
  rw [this]
  refine measure_biUnion_finset ?_ (fun x _ => measurableSet_fin _)
  intro x _ y _ hxy
  exact Disjoint.preimage f (Set.disjoint_singleton.2 hxy)

private lemma measure_preimage_finset_inter (μ : Measure Ω) (f g : Ω → H) (s t : Finset H) :
    μ (f ⁻¹' (↑s : Set H) ∩ g ⁻¹' (↑t : Set H)) =
      ∑ x ∈ s, ∑ y ∈ t, μ (f ⁻¹' {x} ∩ g ⁻¹' {y}) := by
  have h1 : f ⁻¹' (↑s : Set H) ∩ g ⁻¹' (↑t : Set H) =
      ⋃ x ∈ s, (f ⁻¹' {x} ∩ g ⁻¹' (↑t : Set H)) := by
    ext ω; simp
  rw [h1, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : f ⁻¹' {x} ∩ g ⁻¹' (↑t : Set H) = ⋃ y ∈ t, (f ⁻¹' {x} ∩ g ⁻¹' {y}) := by
      ext ω; simp
    rw [h2, measure_biUnion_finset]
    · intro y _ z _ hyz
      exact ((Disjoint.preimage g (Set.disjoint_singleton.2 hyz)).mono
        Set.inter_subset_right Set.inter_subset_right)
    · exact fun y _ => measurableSet_fin _
  · intro x _ y _ hxy
    exact ((Disjoint.preimage f (Set.disjoint_singleton.2 hxy)).mono
      Set.inter_subset_left Set.inter_subset_left)
  · exact fun x _ => measurableSet_fin _

omit [Finite Ω] [MeasurableSingletonClass Ω] in
private lemma measure_eq_of_sandwich (μ : Measure Ω) {A B N : Set Ω} (h1 : A ⊆ B)
    (h2 : B ⊆ A ∪ N) (hN : μ N = 0) : μ B = μ A := by
  refine le_antisymm ?_ (measure_mono h1)
  calc μ B ≤ μ (A ∪ N) := measure_mono h2
    _ ≤ μ A + μ N := measure_union_le _ _
    _ = μ A := by rw [hN, add_zero]

open Classical in
private theorem aux {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup H] [Module ℝ H] (V : Submodule ℝ H) {r : ℕ} (e : V ≃ₗ[ℝ] (Fin r → ℝ))
    (hr : 1 ≤ r) (P : H →₀ ℝ) (hP : ∀ x, 0 ≤ P x)
    (hP1 : P.sum (fun _ p ↦ p) = 1) (hPV : ∀ x ∈ P.support, x ∈ V) {κ : ℝ} (hκ : 0 < κ)
    (hspan : ∀ W : Submodule ℝ H, W ≤ V → W ≠ V →
      κ ≤ ∑ x ∈ P.support, if x ∈ W then 0 else P x)
    {R : ℕ} (hR : 1 ≤ R) (a : Fin R → Ω → H)
    (hlaw : ∀ j x, μ (a j ⁻¹' {x}) = ENNReal.ofReal (P x))
    (hind : Pairwise fun j k ↦ ∀ x y,
      μ (a j ⁻¹' {x} ∩ a k ⁻¹' {y}) = μ (a j ⁻¹' {x}) * μ (a k ⁻¹' {y})) :
    μ {ω | Submodule.span ℝ (Set.range fun j ↦ a j ω) ≠ V} ≤
      ENNReal.ofReal (4 * (r : ℝ) ^ 2 / (R * κ ^ 2)) := by
  let proj : H → (Fin r → ℝ) := fun x => if h : x ∈ V then e ⟨x, h⟩ else 0
  let P' : (Fin r → ℝ) →₀ ℝ := Finsupp.mapDomain proj P
  have hP'apply : ∀ y, P' y = ∑ x ∈ P.support, if proj x = y then P x else 0 := by
    intro y
    simp only [P', Finsupp.mapDomain, Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply]
  have hP'nn : ∀ y, 0 ≤ P' y := fun y => by
    rw [hP'apply]
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hP]
  have hP'1 : P'.sum (fun _ p ↦ p) = 1 := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hP1
  -- the null set
  have hsuppμ : ∀ j, μ (a j ⁻¹' (↑P.support : Set H)) = 1 := by
    intro j
    rw [measure_preimage_finset]
    simp only [hlaw]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hP x)]
    have : ∑ x ∈ P.support, P x = 1 := hP1
    rw [this, ENNReal.ofReal_one]
  let N : Set Ω := {ω | ∃ j, a j ω ∉ P.support}
  have hN : μ N = 0 := by
    have : N = ⋃ j, (a j ⁻¹' (↑P.support : Set H))ᶜ := by
      ext ω; simp [N]
    rw [this]
    refine measure_iUnion_null fun j => ?_
    exact (prob_compl_eq_zero_iff (measurableSet_fin _)).2 (hsuppμ j)
  let b : Fin R → Ω → (Fin r → ℝ) := fun j ω => proj (a j ω)
  -- preimages of b
  let F : Set (Fin r → ℝ) → Finset H := fun s => P.support.filter (fun x => proj x ∈ s)
  have hsand : ∀ j (s : Set (Fin r → ℝ)),
      a j ⁻¹' (↑(F s) : Set H) ⊆ b j ⁻¹' s ∧ b j ⁻¹' s ⊆ a j ⁻¹' (↑(F s) : Set H) ∪ N := by
    intro j s
    refine ⟨fun ω hω => ?_, fun ω hω => ?_⟩
    · simp only [Set.mem_preimage, Finset.coe_filter, Set.mem_ofPred_eq, F] at hω
      exact hω.2
    · by_cases h : a j ω ∈ P.support
      · left
        simp only [Set.mem_preimage, Finset.mem_coe, F, Finset.mem_filter]
        exact ⟨h, hω⟩
      · right; exact ⟨j, h⟩
  have hlawb : ∀ j y, μ (b j ⁻¹' {y}) = ENNReal.ofReal (P' y) := by
    intro j y
    rw [measure_eq_of_sandwich μ (hsand j {y}).1 (hsand j {y}).2 hN, measure_preimage_finset]
    simp only [hlaw]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hP x), hP'apply, Finset.sum_filter]
    simp
  have hindb : Pairwise fun j k ↦ ProbabilityTheory.IndepFun (b j) (b k) μ := by
    intro j k hjk
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have hsj := hsand j s
    have hsk := hsand k t
    have hi : μ (b j ⁻¹' s ∩ b k ⁻¹' t) =
        μ (a j ⁻¹' (↑(F s) : Set H) ∩ a k ⁻¹' (↑(F t) : Set H)) := by
      refine measure_eq_of_sandwich μ (Set.inter_subset_inter hsj.1 hsk.1) ?_ hN
      intro ω ⟨h1, h2⟩
      rcases hsj.2 h1 with h1 | h1
      · rcases hsk.2 h2 with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h2
      · exact Or.inr h1
    rw [hi, measure_eq_of_sandwich μ hsj.1 hsj.2 hN, measure_eq_of_sandwich μ hsk.1 hsk.2 hN,
      measure_preimage_finset_inter, measure_preimage_finset, measure_preimage_finset,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hind hjk x y
  have hmeasb : ∀ j, Measurable (b j) := fun j s _ => measurableSet_fin _
  -- the escape hypothesis
  have hspan' : ∀ W : Submodule ℝ (Fin r → ℝ), W ≠ ⊤ →
      κ ≤ ∑ v ∈ P'.support, if v ∈ W then 0 else P' v := by
    intro W' hW'
    let W : Submodule ℝ H := (W'.comap (e : V →ₗ[ℝ] (Fin r → ℝ))).map V.subtype
    have hWV : W ≤ V := Submodule.map_subtype_le V _
    have hWne : W ≠ V := by
      intro h
      apply hW'
      rw [eq_top_iff]
      intro y _
      have hv : ((e.symm y : V) : H) ∈ W := by rw [h]; exact (e.symm y).2
      obtain ⟨u, hu, hu2⟩ := hv
      have : u = e.symm y := Subtype.ext hu2
      subst this
      simpa using hu
    have hmem : ∀ x ∈ P.support, x ∈ W ↔ proj x ∈ W' := by
      intro x hx
      have hxV := hPV x hx
      have hpx : proj x = e ⟨x, hxV⟩ := by simp [proj, hxV]
      rw [hpx]
      constructor
      · rintro ⟨u, hu, hu2⟩
        have : u = ⟨x, hxV⟩ := Subtype.ext hu2
        subst this
        simpa using hu
      · intro h
        exact ⟨⟨x, hxV⟩, by simpa using h, rfl⟩
    have h := hspan W hWV hWne
    refine h.trans (le_of_eq ?_)
    rw [Finsupp.sum] at *
    have key := Finsupp.sum_mapDomain_index (f := proj) (s := P)
      (h := fun (y : Fin r → ℝ) (p : ℝ) => if y ∈ W' then (0 : ℝ) else p)
      (fun _ => by simp) (fun y p q => by split_ifs <;> simp)
    rw [Finsupp.sum] at key
    refine Eq.trans ?_ key.symm
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hmem x hx]
  -- apply sample
  have hmain := sample_spanning μ hr P' hP'nn hP'1 hκ hspan' hR b hmeasb hlawb hindb
  have hsub : {ω | Submodule.span ℝ (Set.range fun j ↦ a j ω) ≠ V} ⊆
      {ω | Submodule.span ℝ (Set.range fun j ↦ b j ω) ≠ ⊤} ∪ N := by
    intro ω hω
    by_cases hωN : ω ∈ N
    · exact Or.inr hωN
    · left
      intro htop
      apply hω
      have hall : ∀ j, a j ω ∈ P.support := by
        intro j; by_contra h; exact hωN ⟨j, h⟩
      let g : (Fin r → ℝ) →ₗ[ℝ] H := V.subtype.comp (e.symm : (Fin r → ℝ) →ₗ[ℝ] V)
      have hg : ∀ j, g (b j ω) = a j ω := by
        intro j
        have hV := hPV _ (hall j)
        simp [g, b, proj, hV]
      have : Set.range (fun j ↦ a j ω) = g '' Set.range fun j ↦ b j ω := by
        rw [← Set.range_comp]
        exact congrArg Set.range (funext fun j => (hg j).symm)
      rw [this, ← Submodule.map_span, htop, Submodule.map_top]
      simp [g, LinearMap.range_comp]
  calc μ {ω | Submodule.span ℝ (Set.range fun j ↦ a j ω) ≠ V}
      ≤ μ ({ω | Submodule.span ℝ (Set.range fun j ↦ b j ω) ≠ ⊤} ∪ N) := measure_mono hsub
    _ ≤ μ {ω | Submodule.span ℝ (Set.range fun j ↦ b j ω) ≠ ⊤} + μ N := measure_union_le _ _
    _ = _ := by rw [hN, add_zero]
    _ ≤ _ := hmain

end Aux

end SampleSubspace

set_option linter.unusedFintypeInType false in
open Classical in
theorem sample_spanning_in_subspace {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type v} [AddCommGroup H] [Module ℝ H] (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (hV : 1 ≤ Module.finrank ℝ V) (P : H →₀ ℝ) (hP : ∀ x, 0 ≤ P x)
    (hP1 : P.sum (fun _ p ↦ p) = 1) (hPV : ∀ x ∈ P.support, x ∈ V) {κ : ℝ} (hκ : 0 < κ)
    (hspan : ∀ W : Submodule ℝ H, W ≤ V → W ≠ V →
      κ ≤ ∑ x ∈ P.support, if x ∈ W then 0 else P x)
    {R : ℕ} (hR : 1 ≤ R) (a : Fin R → Ω → H)
    (hlaw : ∀ j x, μ (a j ⁻¹' {x}) = ENNReal.ofReal (P x))
    (hind : Pairwise fun j k ↦ ∀ x y,
      μ (a j ⁻¹' {x} ∩ a k ⁻¹' {y}) = μ (a j ⁻¹' {x}) * μ (a k ⁻¹' {y})) :
    μ {ω | Submodule.span ℝ (Set.range fun j ↦ a j ω) ≠ V} ≤
      ENNReal.ofReal (4 * (Module.finrank ℝ V : ℝ) ^ 2 / (R * κ ^ 2)) :=
  SampleSubspace.aux V (Module.finBasis ℝ V).equivFun hV P hP hP1 hPV hκ hspan hR a hlaw hind

theorem trial_count_bound {d r : ℕ} (hr : r ≤ d) {κ : ℝ} (hκ : 0 < κ) (hd : 1 ≤ d) :
    4 * (r : ℝ) ^ 2 / ((⌈100 * (d : ℝ) ^ 2 / κ ^ 2⌉₊ : ℕ) * κ ^ 2) ≤ 1 / 25 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hk2 : 0 < κ ^ 2 := by positivity
  have hceil : 100 * (d : ℝ) ^ 2 / κ ^ 2 ≤ ⌈100 * (d : ℝ) ^ 2 / κ ^ 2⌉₊ := Nat.le_ceil _
  have hpos : 0 < 100 * (d : ℝ) ^ 2 / κ ^ 2 := by positivity
  have hRpos : (0 : ℝ) < (⌈100 * (d : ℝ) ^ 2 / κ ^ 2⌉₊ : ℕ) := lt_of_lt_of_le hpos hceil
  have hrd : (r : ℝ) ≤ d := by exact_mod_cast hr
  have hr2 : (r : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : 100 * (d : ℝ) ^ 2 ≤ (⌈100 * (d : ℝ) ^ 2 / κ ^ 2⌉₊ : ℕ) * κ ^ 2 := by
    rwa [div_le_iff₀ hk2] at hceil
  linarith

end MultilinearJumps

end
