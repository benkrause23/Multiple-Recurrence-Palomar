module

public import MultipleRecurrence.Analysis.ProgressionSetting
public import MultipleRecurrence.Analysis.ProgressionStage
public import MultipleRecurrence.Analysis.ProgressionLemmas
public import MultipleRecurrence.Analysis.PruningIntervals
public import MultipleRecurrence.Analysis.PruningProcess
public import MultipleRecurrence.Analysis.EdgeMasses
public import MultipleRecurrence.Analysis.RetentionTests
public import Mathlib.Tactic

/-! # The pruning stage and the retained mass (Theorem 8.1, part 1)

The paragraph "Removing directions of small mass" of the proof of Theorem 8.1: rank intervals,
the pruned collections `Q j`, and the retained edges of each interval, whose total mass is at
least `δ / 2` (source lines 771-785). -/

@[expose] public section

namespace MultilinearJumps.Progression

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] {d : ℕ}

namespace Stage

theorem edgeMass_nonneg [∀ i, Fintype (Ω i)] {q : ℕ} [NeZero q] {R : Type} (b : Fin m → ℤ)
    (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y) (π : R → ℝ)
    (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i) (en : R × ZMod q × ZMod q) :
    0 ≤ edgeMass b h π T en := by
  unfold edgeMass
  refine div_nonneg (mul_nonneg (hπ0 _) (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ => hh0 _ _ _))) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun n _ => mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ => hh0 _ _ _))

theorem sum_edgeMass_filter [∀ i, Fintype (Ω i)] {q : ℕ} [NeZero q] {R : Type} [Fintype R]
    (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ)
    (T : R → (i : Fin m) → Ω i)
    (hE : ∀ e, ∑ x : ZMod q, ∑ n : ZMod q, edgeMass b h π T (e, x, n) = π e)
    (p : R → Prop) [DecidablePred p] :
    ∑ en ∈ Finset.univ.filter (fun en : R × ZMod q × ZMod q => p en.1), edgeMass b h π T en =
      ∑ e ∈ Finset.univ.filter p, π e := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hp : p e
  · simp only [hp, ite_true]
    exact hE e
  · simp [hp]

theorem sum_edgeMass_univ [∀ i, Fintype (Ω i)] {q : ℕ} [NeZero q] {R : Type} [Fintype R]
    (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ)
    (T : R → (i : Fin m) → Ω i)
    (hE : ∀ e, ∑ x : ZMod q, ∑ n : ZMod q, edgeMass b h π T (e, x, n) = π e) :
    ∑ en : R × ZMod q × ZMod q, edgeMass b h π T en = ∑ e, π e := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  exact hE e

theorem exists_idx (ends : ℕ → ℕ) (Jn : ℕ) (h0 : ends 0 = 0) :
    ∃ jdx : ℕ → ℕ, (∀ k, k < ends Jn → jdx k < Jn ∧ ends (jdx k) ≤ k ∧ k < ends (jdx k + 1)) ∧
      (∀ k, ends Jn ≤ k → jdx k = Jn + k) := by
  classical
  have hex : ∀ k, k < ends Jn → ∃ j, j < Jn ∧ ends j ≤ k ∧ k < ends (j + 1) := by
    intro k hk
    have hJ : 0 < Jn := by
      rcases Nat.eq_zero_or_pos Jn with h | h
      · subst h; rw [h0] at hk; omega
      · exact h
    have hP : ∃ j, k < ends (j + 1) := ⟨Jn - 1, by rw [Nat.sub_add_cancel hJ]; exact hk⟩
    refine ⟨Nat.find hP, ?_, ?_, Nat.find_spec hP⟩
    · have := Nat.find_min' hP (m := Jn - 1) (by rw [Nat.sub_add_cancel hJ]; exact hk)
      omega
    · rcases Nat.eq_zero_or_pos (Nat.find hP) with h | h
      · rw [h, h0]; exact Nat.zero_le _
      · have := Nat.find_min hP (m := Nat.find hP - 1) (by omega)
        rw [Nat.sub_add_cancel h] at this
        omega
  refine ⟨fun k => if hk : k < ends Jn then Classical.choose (hex k hk) else Jn + k, ?_, ?_⟩
  · intro k hk
    simp only [hk, dite_true]
    exact Classical.choose_spec (hex k hk)
  · intro k hk
    have : ¬ k < ends Jn := by omega
    simp [this]

theorem idx_unique (ends : ℕ → ℕ) (hm : StrictMono ends) {k j j' : ℕ}
    (h1 : ends j ≤ k ∧ k < ends (j + 1)) (h2 : ends j' ≤ k ∧ k < ends (j' + 1)) : j' = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hm.monotone (show j' + 1 ≤ j by omega)
    omega
  · have := hm.monotone (show j + 1 ≤ j' by omega)
    omega

theorem lost_aux {Ed : Type*} [DecidableEq Ed] (Q : ℕ → Finset Ed) (removed : ℕ → Finset Ed)
    (e : Ed) (jr : ℕ) (hrem : ∀ j < jr, e ∉ removed j) (hn : e ∉ Q jr) :
    e ∉ Q 0 ∨ ∃ j < jr, e ∈ (Q j \ removed j) \ Q (j + 1) := by
  induction jr with
  | zero => exact Or.inl hn
  | succ j ih =>
    by_cases hq : e ∈ Q j
    · have hnr : e ∉ removed j := hrem j (Nat.lt_succ_self j)
      exact Or.inr ⟨j, Nat.lt_succ_self j,
        Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hq, hnr⟩, hn⟩⟩
    · rcases ih (fun j' hj' => hrem j' (by omega)) hq with h0 | ⟨j', hj', hm⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j', by omega, hm⟩

theorem lost_sum_le {Ed : Type*} [Fintype Ed] [DecidableEq Ed] (wt : Ed → ℝ)
    (hwt : ∀ e, 0 ≤ wt e) (Q : ℕ → Finset Ed) (Jn : ℕ) (rk : Ed → ℕ) (hrk : ∀ e, rk e < Jn)
    (removed : ℕ → Finset Ed) (hrem : ∀ e j, e ∈ removed j → rk e = j) :
    ∑ e ∈ Finset.univ.filter (fun e => e ∉ Q (rk e)), wt e ≤
      ∑ e ∈ Finset.univ \ Q 0, wt e +
        ∑ j ∈ Finset.range Jn, ∑ e ∈ (Q j \ removed j) \ Q (j + 1), wt e := by
  have hsub : Finset.univ.filter (fun e => e ∉ Q (rk e)) ⊆ (Finset.univ \ Q 0) ∪
      (Finset.range Jn).biUnion (fun j => (Q j \ removed j) \ Q (j + 1)) := by
    intro e he
    have he' : e ∉ Q (rk e) := (Finset.mem_filter.1 he).2
    have := lost_aux Q removed e (rk e)
      (fun j hj hmem => by have := hrem e j hmem; omega) he'
    rcases this with h0 | ⟨j, hj, hjm⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨j, Finset.mem_range.2 (by have := hrk e; omega), hjm⟩)
  calc ∑ e ∈ Finset.univ.filter (fun e => e ∉ Q (rk e)), wt e
      ≤ ∑ e ∈ (Finset.univ \ Q 0) ∪
        (Finset.range Jn).biUnion (fun j => (Q j \ removed j) \ Q (j + 1)), wt e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hwt e)
    _ ≤ ∑ e ∈ Finset.univ \ Q 0, wt e +
        ∑ e ∈ (Finset.range Jn).biUnion (fun j => (Q j \ removed j) \ Q (j + 1)), wt e := by
        have := Finset.sum_union_inter (s₁ := Finset.univ \ Q 0)
          (s₂ := (Finset.range Jn).biUnion (fun j => (Q j \ removed j) \ Q (j + 1))) (f := wt)
        have h2 : 0 ≤ ∑ e ∈ (Finset.univ \ Q 0) ∩
          (Finset.range Jn).biUnion (fun j => (Q j \ removed j) \ Q (j + 1)), wt e :=
          Finset.sum_nonneg fun e _ => hwt e
        linarith
    _ ≤ _ := by
        have := RetentionTests.sum_biUnion_le_of_nonneg (Finset.range Jn)
          (fun j => (Q j \ removed j) \ Q (j + 1)) wt hwt
        linarith

theorem sum_fiber_eq {Ed : Type*} [Fintype Ed] [DecidableEq Ed] (f : Ed → ℝ) (Q : ℕ → Finset Ed)
    (Jn : ℕ) (rk : Ed → ℕ) (hrk : ∀ e, rk e < Jn) (F : ℕ → Ed → Prop)
    [∀ j, DecidablePred (F j)] (Gp : Ed → Prop) [DecidablePred Gp]
    (hF : ∀ e j, j < Jn → (e ∈ Q j ∧ F j e ↔ rk e = j ∧ Gp e)) :
    ∑ j ∈ Finset.range Jn, ∑ e ∈ (Q j).filter (F j), f e =
      ∑ e ∈ Finset.univ.filter Gp, f e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter Gp) (t := Finset.range Jn)
    (g := rk) (fun e _ => Finset.mem_range.2 (hrk e))]
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  have := hF e j (Finset.mem_range.1 hj)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem sum_not_and_le {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (p1 p2 p3 : α → Prop) [DecidablePred p1] [DecidablePred p2] [DecidablePred p3] :
    ∑ a ∈ Finset.univ.filter (fun a => ¬ (p1 a ∧ p2 a ∧ p3 a)), f a ≤
      ∑ a ∈ Finset.univ.filter (fun a => ¬ p1 a), f a +
      ∑ a ∈ Finset.univ.filter (fun a => ¬ p2 a), f a +
      ∑ a ∈ Finset.univ.filter (fun a => ¬ p3 a), f a := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have := hf a
  by_cases h1 : p1 a <;> by_cases h2 : p2 a <;> by_cases h3 : p3 a <;> simp [h1, h2, h3, this]

theorem accounting {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (p1 p2 p3 : α → Prop) [DecidablePred p1] [DecidablePred p2] [DecidablePred p3]
    {δ N1 N2 N3 : ℝ} (htot : δ ≤ ∑ a, f a)
    (h1 : ∑ a ∈ Finset.univ.filter (fun a => ¬ p1 a), f a ≤ N1)
    (h2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ p2 a), f a ≤ N2)
    (h3 : ∑ a ∈ Finset.univ.filter (fun a => ¬ p3 a), f a ≤ N3) :
    δ - N1 - N2 - N3 ≤ ∑ a ∈ Finset.univ.filter (fun a => p1 a ∧ p2 a ∧ p3 a), f a := by
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun a => p1 a ∧ p2 a ∧ p3 a) f
  have hle := sum_not_and_le f hf p1 p2 p3
  linarith

theorem card_drop_aux (a : ℕ → ℕ) (N : ℕ) (hmono : ∀ j < N, a (j + 1) ≤ a j) :
    ((Finset.range N).filter (fun j => a (j + 1) ≠ a j)).card + a N ≤ a 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (fun j hj => hmono j (by omega))
    have hN := hmono N (by omega)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · have : a (N + 1) = a N := not_not.1 h
      omega

theorem labelSpan_anti [∀ i, Fintype (Ω i)] {q : ℕ} {R : Type} (b : Fin m → ℤ)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d))
    {Q' Q : Finset (R × ZMod q × ZMod q)} (hQ : Q' ⊆ Q) (i : Fin m) (u : Ω i) :
    labelSpan b T L Q' i u ≤ labelSpan b T L Q i u := by
  unfold labelSpan
  refine biSup_mono fun en he => ?_
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨hQ he.1, he.2⟩

theorem labelSpan_le_block [∀ i, Fintype (Ω i)] {q : ℕ} {R : Type} (b : Fin m → ℤ)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d))
    (Q : Finset (R × ZMod q × ZMod q)) (i : Fin m) (u : Ω i) :
    labelSpan b T L Q i u ≤ blockE i u := by
  unfold labelSpan
  exact iSup₂_le fun en _ => dir_le_vblock L en (Sum.inl ⟨i, u⟩)

open Classical in
theorem card_drop_le [∀ i, Fintype (Ω i)] {q : ℕ} {R : Type} (b : Fin m → ℤ)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d))
    (Q : ℕ → Finset (R × ZMod q × ZMod q)) (Jn : ℕ) (hQ : ∀ j < Jn, Q (j + 1) ⊆ Q j)
    (i : Fin m) (u : Ω i) :
    ((Finset.range Jn).filter
      (fun j => labelSpan b T L (Q j) i u ≠ labelSpan b T L (Q (j + 1)) i u)).card ≤ d := by
  have hmono : ∀ j < Jn, Module.finrank ℝ (labelSpan b T L (Q (j + 1)) i u) ≤
      Module.finrank ℝ (labelSpan b T L (Q j) i u) :=
    fun j hj => Submodule.finrank_mono (labelSpan_anti b T L (hQ j hj) i u)
  have key := card_drop_aux (fun j => Module.finrank ℝ (labelSpan b T L (Q j) i u)) Jn hmono
  have h0 : Module.finrank ℝ (labelSpan b T L (Q 0) i u) ≤ d := by
    have := Submodule.finrank_mono (labelSpan_le_block b T L (Q 0) i u)
    rwa [finrank_blockE] at this
  have hcongr : (Finset.range Jn).filter
      (fun j => labelSpan b T L (Q j) i u ≠ labelSpan b T L (Q (j + 1)) i u) =
      (Finset.range Jn).filter (fun j => Module.finrank ℝ (labelSpan b T L (Q (j + 1)) i u) ≠
        Module.finrank ℝ (labelSpan b T L (Q j) i u)) := by
    refine Finset.filter_congr fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have hle := labelSpan_anti b T L (hQ j hj') i u
    constructor
    · intro hne hfin
      have hlt : labelSpan b T L (Q (j + 1)) i u < labelSpan b T L (Q j) i u :=
        lt_of_le_of_ne hle (fun h => hne h.symm)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    · intro hne heq
      exact hne (by rw [heq])
  rw [hcongr]
  omega

theorem small_bound (hm : 1 ≤ m) {δ D p : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D) :
    (m : ℝ) * D * Real.exp p * (δ * Real.exp (-p) / (100 * m * D)) ≤ δ / 100 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rcases hD.eq_or_lt with h | h
  · subst h
    simp only [mul_zero, zero_mul, div_zero, ge_iff_le]
    positivity
  · rw [Real.exp_neg]
    have : Real.exp p ≠ 0 := (Real.exp_pos p).ne'
    apply le_of_eq
    field_simp

end Stage

open Classical in
theorem pruning_stage [∀ i, Fintype (Ω i)] (b : Fin m → ℤ) (hm : 1 ≤ m) (hd : 1 ≤ d)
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
    (dir_le_vblock L) (Finset.univ : Finset (R × ZMod q × ZMod q)) Jn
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
  refine ⟨Jn, ends, Q, hJn, he0, hKe, hmono, hmass, hQs, ?_, ?_⟩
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
