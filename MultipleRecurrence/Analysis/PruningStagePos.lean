module

public import MultipleRecurrence.Analysis.PruningStage
public import MultipleRecurrence.Analysis.ProgressionSetting
public import MultipleRecurrence.Analysis.ProgressionStage
public import MultipleRecurrence.Analysis.ProgressionLemmas
public import MultipleRecurrence.Analysis.PruningIntervals
public import MultipleRecurrence.Analysis.PruningProcess
public import MultipleRecurrence.Analysis.EdgeMasses
public import MultipleRecurrence.Analysis.RetentionTests
public import Mathlib.Tactic

/-! # The pruning stage on positive-mass edges (Theorem 8.1, part 1, variant)

The pruning stage of `PruningStage.lean` run on the edges of positive mass only. -/

@[expose] public section

namespace MultilinearJumps.Progression

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] {d : ℕ}

open Classical in
theorem pruning_stage_pos [∀ i, Fintype (Ω i)] (b : Fin m → ℤ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    {q : ℕ} [NeZero q] (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y)
    (hh1 : ∀ i y, ∑ u, h i u y = 1) {R : Type} [Fintype R] (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e)
    (T : R → (i : Fin m) → Ω i) (K : R → ℕ) (L : R → Submodule ℝ (Amb Ω d))
    {B D p δ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (μ : (i : Fin m) → Ω i → ℝ) (hμ0 : ∀ i u, 0 ≤ μ i u)
    (hμ1 : ∀ i, ∑ u, μ i u = 1) (η : ℕ → ℝ) (hη0 : ∀ k, 0 ≤ η k)
    (hη1 : ∀ s : Finset ℕ, ∑ k ∈ s, η k ≤ 1)
    (hcard : ∀ i, (Fintype.card (Ω i) : ℝ) ≤ Real.exp p)
    (hb1 : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (hb2 : ∀ (k : ℕ) (i : Fin m) (u : Ω i),
      ∑ e ∈ Finset.univ.filter (fun e ↦ K e = k ∧ T e i = u), π e ≤ B * η k * μ i u)
    (hδ0 : 0 < δ) (hδπ : δ ≤ ∑ e, π e) (A : ℕ) (hA1 : 1 ≤ A) (hA : 100 * m * d * B / δ ≤ A)
    (hηA : ∀ k, η k ≤ 1 / A) (Kmax : ℕ) (hK : ∀ e, K e ≤ Kmax) :
    ∃ (Jn : ℕ) (ends : ℕ → ℕ) (Q : ℕ → Finset (R × ZMod q × ZMod q)),
      Jn ≤ A + 1 ∧ ends 0 = 0 ∧ Kmax < ends Jn ∧ StrictMono ends ∧
      (∀ j < Jn, ∑ k ∈ Finset.Ico (ends j) (ends (j + 1)), η k ≤ 2 / A) ∧
      (∀ j < Jn, Q (j + 1) ⊆ Q j \
        Finset.univ.filter (fun en ↦ ends j ≤ K en.1 ∧ K en.1 < ends (j + 1))) ∧
      (∀ j ≤ Jn, ∀ en ∈ Q j, 0 < edgeMass b h π T en) ∧
      (∀ j ≤ Jn, ∀ x : Vertex Ω q, ∀ W : Submodule ℝ (Amb Ω d),
        W < (⨆ en ∈ (Q j).filter (fun en ↦ x ∈ meets b T en), dir L en x) →
        δ / (100 * m * d) * refMass h x ≤
          ∑ en ∈ (Q j).filter (fun en ↦ x ∈ meets b T en ∧ ¬ dir L en x ≤ W),
            edgeMass b h π T en) ∧
      δ / 2 ≤ ∑ j ∈ Finset.range Jn,
        ∑ en ∈ (Q j).filter (fun en ↦ ends j ≤ K en.1 ∧ K en.1 < ends (j + 1) ∧
            (∀ i, labelSpan b T L (Q j) i (T en.1 i) = labelSpan b T L (Q (j + 1)) i (T en.1 i)) ∧
            (∀ i, δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i (T en.1 i) y)),
          edgeMass b h π T en := by
  obtain ⟨Jn, ends, hJn, he0, hKe, hmono, hmass⟩ :=
    MultilinearJumps.exists_rank_intervals η hη0 hη1 hA1 hηA Kmax
  obtain ⟨jdx, hjdx1, hjdx2⟩ := Stage.exists_idx ends Jn he0
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hE : ∀ e, ∑ x : ZMod q, ∑ n : ZMod q, edgeMass b h π T (e, x, n) = π e := by
    have key := MultilinearJumps.edge_mass_properties b Ω q h hh0 hh1 R π hπ0 T hD hb1
    exact key.1
  have hf0 : ∀ en, 0 ≤ edgeMass b h π T en := Stage.edgeMass_nonneg b h hh0 π hπ0 T
  have hγ : 0 ≤ δ / (100 * m * d) := by positivity
  obtain ⟨Q, hQ0, hQs, hQex, hQloss⟩ := MultilinearJumps.exists_pruning_stages
    (edgeMass b h π T) hf0 (meets b T) (dir L) (refMass h) (refMass_nonneg h hh0) hγ (d := d)
    vblock
    (fun x => by
      rcases x with ⟨i, u⟩ | ⟨i, y, u⟩
      · exact (finrank_blockE (d := d) i u).le
      · exact (finrank_blockE (d := d) i u).le)
    (dir_le_vblock L)
    (Finset.univ.filter (fun en : R × ZMod q × ZMod q => 0 < edgeMass b h π T en)) Jn
    (fun j => Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
      ends j ≤ K en.1 ∧ K en.1 < ends (j + 1)))
  have hKlt : ∀ en : R × ZMod q × ZMod q, K en.1 < ends Jn :=
    fun en => lt_of_le_of_lt (hK en.1) hKe
  have hrk_lt : ∀ en : R × ZMod q × ZMod q, jdx (K en.1) < Jn :=
    fun en => (hjdx1 _ (hKlt en)).1
  have hrk_iff : ∀ (en : R × ZMod q × ZMod q) (j : ℕ),
      (ends j ≤ K en.1 ∧ K en.1 < ends (j + 1)) ↔ jdx (K en.1) = j := by
    intro en j
    constructor
    · intro hj
      exact Stage.idx_unique ends hmono hj (hjdx1 _ (hKlt en)).2
    · rintro rfl
      exact (hjdx1 _ (hKlt en)).2
  have hQsub : ∀ j < Jn, Q (j + 1) ⊆ Q j := fun j hj => (hQs j hj).trans Finset.sdiff_subset
  -- pruning loss
  have hN1 : ∑ en ∈ Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
      ¬ (en ∈ Q (jdx (K en.1)))), edgeMass b h π T en ≤ δ / 50 := by
    have h1 := Stage.lost_sum_le (edgeMass b h π T) hf0 Q Jn (fun en => jdx (K en.1)) hrk_lt
      (fun j => Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
        ends j ≤ K en.1 ∧ K en.1 < ends (j + 1)))
      (fun en j hj => (hrk_iff en j).1 (Finset.mem_filter.1 hj).2)
    have h2 : (δ / (100 * m * d)) * d * ∑ x, refMass h x = δ / 50 := by
      rw [sum_refMass h hh1]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have h3 : ∑ en ∈ Finset.univ \ Q 0, edgeMass b h π T en =
        ∑ en ∈ Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
          0 < edgeMass b h π T en) \ Q 0, edgeMass b h π T en := by
      symm
      refine Finset.sum_subset ?_ ?_
      · exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      · intro en hen hn
        have hnp : ¬ 0 < edgeMass b h π T en := by
          intro hp
          exact hn (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩,
            (Finset.mem_sdiff.1 hen).2⟩)
        exact le_antisymm (not_lt.1 hnp) (hf0 en)
    rw [h3] at h1
    calc _ ≤ _ := h1
      _ ≤ _ := hQloss
      _ = δ / 50 := h2
  -- test 1
  let drop : (i : Fin m) → Ω i → Finset ℕ := fun i u => (Finset.range Jn).filter
    (fun j => labelSpan b T L (Q j) i u ≠ labelSpan b T L (Q (j + 1)) i u)
  have hdrop : ∀ i u, (drop i u).card ≤ d := fun i u => Stage.card_drop_le b T L Q Jn hQsub i u
  have hmassjdx : ∀ (j : ℕ) (s : Finset ℕ), (∀ k ∈ s, jdx k = j) → ∑ k ∈ s, η k ≤ 2 / A := by
    intro j s hs
    by_cases hj : j < Jn
    · have hsub : s ⊆ Finset.Ico (ends j) (ends (j + 1)) := by
        intro k hk
        have hkj := hs k hk
        have hk' : k < ends Jn := by
          by_contra hcon
          have := hjdx2 k (by omega)
          omega
        rw [Finset.mem_Ico]
        have := (hjdx1 k hk').2
        rw [hkj] at this
        exact this
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hη0 k)).trans (hmass j hj)
    · have hsub : s ⊆ {j - Jn} := by
        intro k hk
        have hkj := hs k hk
        have hk' : ¬ k < ends Jn := by
          intro hcon
          have := (hjdx1 k hcon).1
          omega
        have := hjdx2 k (by omega)
        rw [Finset.mem_singleton]
        omega
      calc ∑ k ∈ s, η k ≤ ∑ k ∈ ({j - Jn} : Finset ℕ), η k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hη0 k)
        _ = η (j - Jn) := Finset.sum_singleton _ _
        _ ≤ 1 / A := hηA _
        _ ≤ 2 / A := by gcongr; norm_num
  have hB1 := MultilinearJumps.span_drop_loss Ω R π hπ0 T K hB η hη0 μ hμ0 hμ1 hb2 jdx hApos
    hmassjdx d drop hdrop
  have hAB : 100 * m * d * B ≤ (A : ℝ) * δ := (div_le_iff₀ hδ0).1 hA
  have h2mdB : 2 * m * d * B / A ≤ δ / 50 := by
    rw [div_le_iff₀ hApos]
    linarith
  have hN2 : ∑ en ∈ Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
      ¬ (∀ i, labelSpan b T L (Q (jdx (K en.1))) i (T en.1 i) =
        labelSpan b T L (Q (jdx (K en.1) + 1)) i (T en.1 i))), edgeMass b h π T en ≤ δ / 50 := by
    have hset : Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
        ¬ (∀ i, labelSpan b T L (Q (jdx (K en.1))) i (T en.1 i) =
          labelSpan b T L (Q (jdx (K en.1) + 1)) i (T en.1 i))) =
        Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
          ∃ i, jdx (K en.1) ∈ drop i (T en.1 i)) := by
      refine Finset.filter_congr fun en _ => ?_
      simp only [drop, Finset.mem_filter, Finset.mem_range, not_forall]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, hrk_lt en, hi⟩
      · rintro ⟨i, _, hi⟩
        exact ⟨i, hi⟩
    rw [hset]
    exact (le_of_eq (Stage.sum_edgeMass_filter b h π T hE
      (fun e => ∃ i, jdx (K e) ∈ drop i (T e i)))).trans (hB1.trans h2mdB)
  -- test 2
  have hmarg : ∀ i u, ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u), π e ≤
      D * ((q : ℝ)⁻¹ * ∑ y, h i u y) := by
    intro i u
    rw [← MultilinearJumps.label_marginal_eq b Ω q h hh1 i u, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun e => T e i = u))
      (t := Finset.univ.filter (fun τ : (a : Fin m) → Ω a => τ i = u)) (g := T) (f := π)
      (fun e he => by simpa using he)]
    refine Finset.sum_le_sum fun τ hτ => ?_
    have hτ' : τ i = u := (Finset.mem_filter.1 hτ).2
    refine le_trans (le_of_eq ?_) (hb1 τ)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; exact hτ', h⟩
  have hτ0 : 0 ≤ δ * Real.exp (-p) / (100 * m * D) :=
    div_nonneg (mul_nonneg hδ0.le (Real.exp_pos _).le) (mul_nonneg (by positivity) hD)
  have hB2 := MultilinearJumps.small_label_loss Ω R π hπ0 T
    (fun i u => (q : ℝ)⁻¹ * ∑ y, h i u y) hD hτ0 hcard hmarg
  have hN3 : ∑ en ∈ Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
      ¬ (∀ i, δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i (T en.1 i) y)),
        edgeMass b h π T en ≤ δ / 100 := by
    have hset : Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
        ¬ (∀ i, δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i (T en.1 i) y)) =
        Finset.univ.filter (fun en : R × ZMod q × ZMod q =>
          ∃ i, (q : ℝ)⁻¹ * ∑ y, h i (T en.1 i) y < δ * Real.exp (-p) / (100 * m * D)) := by
      refine Finset.filter_congr fun en _ => ?_
      simp only [not_forall, not_le]
    rw [hset]
    exact (le_of_eq (Stage.sum_edgeMass_filter b h π T hE
      (fun e => ∃ i, (q : ℝ)⁻¹ * ∑ y, h i (T e i) y < δ * Real.exp (-p) / (100 * m * D)))).trans
      (hB2.trans (Stage.small_bound hm hδ0 hD))
  have htot : δ ≤ ∑ en : R × ZMod q × ZMod q, edgeMass b h π T en :=
    hδπ.trans_eq (Stage.sum_edgeMass_univ b h π T hE).symm
  have hacc := Stage.accounting (edgeMass b h π T) hf0
    (fun en : R × ZMod q × ZMod q => en ∈ Q (jdx (K en.1)))
    (fun en : R × ZMod q × ZMod q => ∀ i, labelSpan b T L (Q (jdx (K en.1))) i (T en.1 i) =
        labelSpan b T L (Q (jdx (K en.1) + 1)) i (T en.1 i))
    (fun en : R × ZMod q × ZMod q =>
      ∀ i, δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i (T en.1 i) y)
    htot hN1 hN2 hN3
  have hQpos : ∀ j ≤ Jn, ∀ en ∈ Q j, 0 < edgeMass b h π T en := by
    have hsub : ∀ j ≤ Jn, Q j ⊆ Q 0 := by
      intro j
      induction j with
      | zero => intro _; exact le_rfl
      | succ j ih => exact fun hj => (hQsub j (by omega)).trans (ih (by omega))
    intro j hj en hen
    exact (Finset.mem_filter.1 (hQ0 (hsub j hj hen))).2
  refine ⟨Jn, ends, Q, hJn, he0, hKe, hmono, hmass, hQs, hQpos, ?_, ?_⟩
  · intro j hj x W hW
    have := hQex j hj x W (by convert hW)
    convert this
  · have hfib := Stage.sum_fiber_eq (edgeMass b h π T) Q Jn (fun en => jdx (K en.1)) hrk_lt
      (fun j en => ends j ≤ K en.1 ∧ K en.1 < ends (j + 1) ∧
        (∀ i, labelSpan b T L (Q j) i (T en.1 i) = labelSpan b T L (Q (j + 1)) i (T en.1 i)) ∧
        (∀ i, δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i (T en.1 i) y))
      (fun en => en ∈ Q (jdx (K en.1)) ∧
        (∀ i, labelSpan b T L (Q (jdx (K en.1))) i (T en.1 i) =
          labelSpan b T L (Q (jdx (K en.1) + 1)) i (T en.1 i)) ∧
        (∀ i, δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i (T en.1 i) y))
      (by
        intro en j _
        constructor
        · rintro ⟨hq, hi, hj, hp1, hp2⟩
          have hjj : jdx (K en.1) = j := (hrk_iff en j).1 ⟨hi, hj⟩
          subst hjj
          exact ⟨rfl, hq, hp1, hp2⟩
        · rintro ⟨hjj, hq, hp1, hp2⟩
          subst hjj
          exact ⟨hq, ((hrk_iff en _).2 rfl).1, ((hrk_iff en _).2 rfl).2, hp1, hp2⟩)
    refine le_of_le_of_eq ?_ hfib.symm
    linarith

end MultilinearJumps.Progression

end
