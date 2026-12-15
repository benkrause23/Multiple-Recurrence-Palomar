module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Topology.Instances.ENat
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Measure-theoretic core of the transference argument

Two abstract lemmas used in the proof of Theorem 1.1 from Proposition 2.2: a measurable choice
of witnessing lists on a countable family of measurable sets, and the change of variables
`z = T^x y` (display (retain) of the source) with the pointwise upper bound. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps.FromMoveMeasure

universe u

/-- A measurable choice of an index from a countable family of measurable sets. -/
lemma exists_index_selection {X : Type u} [MeasurableSpace X] (S : ℕ → Set X)
    (hS : ∀ n, MeasurableSet (S n)) :
    ∃ s : X → ℕ, Measurable s ∧ ∀ z, (∃ n, z ∈ S n) → z ∈ S (s z) := by
  classical
  let p : X → ℕ → Prop := fun z n ↦ z ∈ S n ∨ ∀ n', z ∉ S n'
  have hp : ∀ z, ∃ n, p z n := by
    intro z
    by_cases h : ∃ n, z ∈ S n
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr (fun n' hn' ↦ h ⟨n', hn'⟩)⟩
  have hm : ∀ n, MeasurableSet {z | p z n} := by
    intro n
    have : {z | p z n} = S n ∪ (⋃ n', S n')ᶜ := by
      ext z
      simp [p]
    rw [this]
    exact (hS n).union (MeasurableSet.iUnion hS).compl
  refine ⟨fun z ↦ Nat.find (hp z), measurable_find hp hm, ?_⟩
  intro z hz
  rcases Nat.find_spec (hp z) with h | h
  · exact h
  · obtain ⟨n, hn⟩ := hz
    exact absurd hn (h n)

/-- The selection for a countable family indexed by a type. -/
lemma exists_selection {X : Type u} [MeasurableSpace X] {W : Type*} [Countable W] [Nonempty W]
    (good : W → Set X) (hg : ∀ w, MeasurableSet (good w)) :
    ∃ (s : X → W) (e : ℕ → W) (t : X → ℕ), Measurable t ∧ (∀ z, s z = e (t z)) ∧
      ∀ z, (∃ w, z ∈ good w) → z ∈ good (s z) := by
  obtain ⟨e, he⟩ := exists_surjective_nat W
  obtain ⟨t, ht, hts⟩ := exists_index_selection (fun n ↦ good (e n)) (fun n ↦ hg _)
  refine ⟨fun z ↦ e (t z), e, t, ht, fun _ ↦ rfl, ?_⟩
  rintro z ⟨w, hw⟩
  obtain ⟨n, rfl⟩ := he w
  exact hts z ⟨n, hw⟩

open Classical in
/-- The change of variables and counting step: if for every `z ∈ D` and every `j`, at least
`3h/4` sites `x ∈ P` retain `pj z j`, while for every `y` at most `B` of the pairs `(x, j)`
with `T^x y ∈ D` are retained, then `(3/4) k h μ(D) ≤ B`. -/
lemma transfer {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (φ : ℤ → X → X) (P : Finset ℤ) (h : ℝ) (hh : 0 ≤ h) (k : ℕ)
    (hφ : ∀ x ∈ P, MeasurePreserving (φ x) μ μ)
    (D : Set X) (hD : MeasurableSet D) (pj : X → Fin k → ℕ × ℕ)
    (hpj : ∀ j, Measurable fun z ↦ pj z j) (Q : ℤ → ℕ × ℕ → Prop)
    (hlow : ∀ z ∈ D, ∀ j, (3 / 4 : ℝ) * h ≤
      (((P).filter fun x ↦ Q x (pj z j)).card : ℝ))
    (B : ℝ)
    (hup : ∀ y, ((((((P).filter fun x ↦ φ x y ∈ D) ×ˢ
        (Finset.univ : Finset (Fin k))).filter
          fun xj ↦ Q xj.1 (pj (φ xj.1 y) xj.2)).card : ℕ) : ℝ) ≤ B) :
    (3 / 4 : ℝ) * k * h * (μ D).toReal ≤ B := by
  let G : ℤ → X → ℝ≥0∞ := fun x z ↦
    ∑ j : Fin k, if z ∈ D ∧ Q x (pj z j) then (1 : ℝ≥0∞) else 0
  have hG : ∀ x, Measurable (G x) := by
    intro x
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {z | z ∈ D ∧ Q x (pj z j)} = D ∩ (fun z ↦ pj z j) ⁻¹' {p | Q x p} := rfl
    rw [this]
    exact hD.inter ((hpj j) (MeasurableSet.of_discrete))
  have hmeas : ∀ x ∈ P, Measurable fun y ↦ G x (φ x y) :=
    fun x hx ↦ (hG x).comp (hφ x hx).measurable
  -- pointwise identification
  have hpt : ∀ y, ∑ x ∈ P, G x (φ x y) =
      ((((((P).filter fun x ↦ φ x y ∈ D) ×ˢ
        (Finset.univ : Finset (Fin k))).filter
          fun xj ↦ Q xj.1 (pj (φ xj.1 y) xj.2)).card : ℕ) : ℝ≥0∞) := by
    intro y
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : φ x y ∈ D
    · simp [G, hx]
    · simp [G, hx]
  -- upper bound
  have hupper : ∫⁻ y, ∑ x ∈ P, G x (φ x y) ∂μ ≤ ENNReal.ofReal B := by
    calc ∫⁻ y, ∑ x ∈ P, G x (φ x y) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal B ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [hpt y, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (hup y)
      _ = ENNReal.ofReal B := by simp
  -- change of variables
  have hcv : ∫⁻ y, ∑ x ∈ P, G x (φ x y) ∂μ =
      ∫⁻ z, ∑ x ∈ P, G x z ∂μ := by
    rw [lintegral_finsetSum _ hmeas, lintegral_finsetSum _ (fun x _ ↦ hG x)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact (hφ x hx).lintegral_comp (hG x)
  -- lower bound
  have hlowerpt : ∀ z, D.indicator (fun _ ↦ ENNReal.ofReal ((3 / 4 : ℝ) * k * h)) z ≤
      ∑ x ∈ P, G x z := by
    intro z
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz]
      have : ∑ x ∈ P, G x z =
          ∑ j : Fin k, ((((P).filter fun x ↦ Q x (pj z j)).card : ℕ) :
            ℝ≥0∞) := by
        simp only [G, hz, true_and]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [this]
      have h2 : ∀ j : Fin k, ENNReal.ofReal ((3 / 4 : ℝ) * h) ≤
          ((((P).filter fun x ↦ Q x (pj z j)).card : ℕ) : ℝ≥0∞) := by
        intro j
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hlow z hz j)
      calc ENNReal.ofReal ((3 / 4 : ℝ) * k * h)
          = ∑ _j : Fin k, ENNReal.ofReal ((3 / 4 : ℝ) * h) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ h2 j
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  have hlower : ENNReal.ofReal ((3 / 4 : ℝ) * k * h) * μ D ≤
      ∫⁻ z, ∑ x ∈ P, G x z ∂μ := by
    calc ENNReal.ofReal ((3 / 4 : ℝ) * k * h) * μ D
        = ∫⁻ z, D.indicator (fun _ ↦ ENNReal.ofReal ((3 / 4 : ℝ) * k * h)) z ∂μ := by
          rw [lintegral_indicator_const hD]
      _ ≤ _ := lintegral_mono hlowerpt
  have hfin : ENNReal.ofReal ((3 / 4 : ℝ) * k * h) * μ D ≤ ENNReal.ofReal B :=
    hlower.trans (hcv ▸ hupper)
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hB : 0 ≤ B := le_trans (by positivity) (hup (Classical.arbitrary X))
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hB] at this

end MultilinearJumps.FromMoveMeasure

end
