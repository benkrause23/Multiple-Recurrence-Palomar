module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import MultipleRecurrence.Paper.Basic
public import MultipleRecurrence.Paper.Subdivision
public import MultipleRecurrence.Paper.PathBound

/-! # Lemma `avoid`: persistence under multiples and size truncation

Section 9 of `sources/Multilinear_Jumps_Standalone.tex` (lines 905–930 and 956–957): the
subdivision host at a multiple of `M₀` lies inside the host at `M₀`, the `σ`-mass of the entries
with large path sum is at most `|A| / R`, and the retained hosts have total size at most
`R M |A|`. Graph nodes `avoid#induction-scheme` and `avoid#size-truncation`. -/

@[expose] public section

namespace MultilinearJumps

variable {m : ℕ}

namespace AvoidTrunc

theorem floor_eq_of_mul {x y : ℝ} {k : ℕ} (hk : 0 < k) (h : ⌊(k : ℝ) * x⌋ = ⌊(k : ℝ) * y⌋) :
    ⌊x⌋ = ⌊y⌋ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have key : ∀ z : ℝ, (k : ℤ) * ⌊z⌋ ≤ ⌊(k : ℝ) * z⌋ ∧ ⌊(k : ℝ) * z⌋ < (k : ℤ) * ⌊z⌋ + k := by
    intro z
    constructor
    · rw [Int.le_floor]
      push_cast
      exact mul_le_mul_of_nonneg_left (Int.floor_le z) hk'.le
    · rw [Int.floor_lt]
      push_cast
      have := Int.lt_floor_add_one z
      nlinarith
  obtain ⟨a1, a2⟩ := key x
  obtain ⟨c1, c2⟩ := key y
  rw [h] at a1 a2
  have hk2 : (0 : ℤ) < k := by exact_mod_cast hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : ⌊x⌋ + 1 ≤ ⌊y⌋ := hlt
    nlinarith
  · have : ⌊y⌋ + 1 ≤ ⌊x⌋ := hlt
    nlinarith

theorem host_subset {b : Fin m → ℤ} {C₀ : ℝ} {A : Finset ℤ}
    (hA : Paper.IsDyadicRoot A) {L : List Paper.Entry} (hL : ∀ a ∈ L, a.IsValid b C₀ A)
    {M₀ M₁ : ℕ} (hM₁ : 0 < M₁) (hdvd : M₀ ∣ M₁) (a : Paper.Entry) (ha : a ∈ L) :
    subdivisionHost A L M₁ a ⊆ subdivisionHost A L M₀ a := by
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk; omega
    · exact h
  obtain ⟨g1, g2, g3, g4, -⟩ := subdivisionHost_spec b C₀ A hA L hL M₁ a ha
  obtain ⟨-, -, -, -, g5⟩ := subdivisionHost_spec b C₀ A hA L hL M₀ a ha
  refine g5 _ g1 g2 g3 ?_
  have e : ∀ t : ℝ, (M₁ : ℝ) * t = (k : ℝ) * ((M₀ : ℝ) * t) := by
    intro t; rw [hk]; push_cast; ring
  rw [e, e] at g4
  exact floor_eq_of_mul hk0 g4

theorem list_sum_filter {α : Type} (L : List α) (p : α → Bool) (f : α → ℝ) :
    ((L.filter p).map f).sum = (L.map fun a ↦ if p a = true then f a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a = true <;> simp [h, ih]

theorem pathSum_nonneg {A : Finset ℤ} {L : List Paper.Entry} (hw : ∀ a ∈ L, 0 < a.weight)
    (I : Finset ℤ) : 0 ≤ pathSum A L I := by
  classical
  exact Finset.sum_nonneg fun J _ => Subdivision.density_nonneg L hw

end AvoidTrunc

/-- T1: persistence under multiples (avoid#induction-scheme, source L928-L929). -/
theorem subdivisionHost_subset_of_dvd (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ)
    (hA : Paper.IsDyadicRoot A) (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A)
    {M₀ M₁ : ℕ} (hM₁ : 0 < M₁) (hdvd : M₀ ∣ M₁) (a : Paper.Entry) (ha : a ∈ L) :
    subdivisionHost A L M₁ a ⊆ subdivisionHost A L M₀ a :=
  AvoidTrunc.host_subset hA hL hM₁ hdvd a ha

theorem markedWindow_mono (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ)
    (hA : Paper.IsDyadicRoot A) (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A)
    {M₀ M₁ : ℕ} (hM₁ : 0 < M₁) (hdvd : M₀ ∣ M₁) (a : Paper.Entry) (ha : a ∈ L) :
    Finset.Icc (Nat.log 2 a.len) (Nat.log 2 (subdivisionHost A L M₁ a).card) ⊆
      Finset.Icc (Nat.log 2 a.len) (Nat.log 2 (subdivisionHost A L M₀ a).card) := by
  have h := Finset.card_le_card (subdivisionHost_subset_of_dvd b C₀ A hA L hL hM₁ hdvd a ha)
  exact Finset.Icc_subset_Icc le_rfl (Nat.log_mono_right h)

open Classical in
/-- T2: sigma-mass of entries with large path sum (avoid#size-truncation, L956). -/
theorem weight_pathSum_ge_le (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ)
    (hA : Paper.IsDyadicRoot A) (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A)
    (hsite : Paper.SiteCondition A L) {R : ℝ} (hR : 0 < R) :
    ((L.filter fun a ↦ R ≤ pathSum A L a.host).map Paper.Entry.weight).sum ≤ (A.card : ℝ) / R := by
  have hw : ∀ a ∈ L, 0 < a.weight := fun a ha => (hL a ha).2.2.2
  have hhost : ∀ a ∈ L, a.host ∈ dyadicGrid A := fun a ha =>
    Subdivision.mem_dyadicGrid.2
      ⟨Subdivision.subset_of_isDyadicIn (hL a ha).2.1, (hL a ha).2.1⟩
  rw [le_div_iff₀ hR]
  have s1 : ((L.filter fun a ↦ R ≤ pathSum A L a.host).map Paper.Entry.weight).sum * R =
      (L.map fun a ↦ if R ≤ pathSum A L a.host then a.weight * R else 0).sum := by
    rw [AvoidTrunc.list_sum_filter]
    rw [← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    split_ifs <;> simp_all
  have s2 : (L.map fun a ↦ if R ≤ pathSum A L a.host then a.weight * R else 0).sum ≤
      (L.map fun a ↦ pathSum A L a.host * a.weight).sum := by
    refine Subdivision.list_sum_le _ _ _ fun a ha => ?_
    have h0 := AvoidTrunc.pathSum_nonneg (A := A) hw a.host
    have h1 := hw a ha
    split_ifs with h
    · nlinarith
    · positivity
  have s3 := Subdivision.sum_filter_eq (dyadicGrid A) Paper.Entry.host
    (fun a ↦ pathSum A L a.host * a.weight) L
  have s4 : (L.map fun a ↦ if a.host ∈ dyadicGrid A then pathSum A L a.host * a.weight else 0).sum
      = (L.map fun a ↦ pathSum A L a.host * a.weight).sum := by
    congr 1
    refine List.map_congr_left fun a ha => ?_
    simp [hhost a ha]
  have s5 : ∀ I ∈ dyadicGrid A,
      ((L.filter fun a ↦ decide (a.host = I)).map fun a ↦ pathSum A L a.host * a.weight).sum =
        pathSum A L I * density L I * I.card := by
    intro I hI
    rw [mul_assoc, Subdivision.density_mul_card hI, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    have := (List.mem_filter.1 ha).2
    simp only [decide_eq_true_eq] at this
    rw [this]
  obtain ⟨e1, e2⟩ := pathmass_right b C₀ A hA L hL hsite
  calc _ ≤ _ := s1.le.trans s2
    _ = ∑ I ∈ dyadicGrid A,
        ((L.filter fun a ↦ decide (a.host = I)).map fun a ↦ pathSum A L a.host * a.weight).sum := by
        rw [s3, s4]
    _ = ∑ I ∈ dyadicGrid A, pathSum A L I * density L I * I.card :=
        Finset.sum_congr rfl s5
    _ ≤ A.card := e1.le.trans e2

open Classical in
/-- T3: total size of the retained subdivision hosts (avoid#size-truncation, L957). -/
theorem sum_card_subdivisionHost_le (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ)
    (hA : Paper.IsDyadicRoot A) (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A)
    {M : ℕ} (hM : 0 < M) (R : ℕ) :
    ∑ B ∈ ((L.filter fun a ↦ pathSum A L a.host < R).map
        (subdivisionHost A L M)).toFinset, B.card ≤ R * M * A.card := by
  have hw : ∀ a ∈ L, 0 < a.weight := fun a ha => (hL a ha).2.2.2
  set T := ((L.filter fun a ↦ pathSum A L a.host < R).map (subdivisionHost A L M)).toFinset
    with hT
  set f : Finset ℤ → ℤ := fun B ↦ ⌊(M : ℝ) * pathSum A L B⌋ with hf
  have memT : ∀ B ∈ T, ∃ a ∈ L, pathSum A L a.host < R ∧ subdivisionHost A L M a = B := by
    intro B hB
    simp only [hT, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hB
    obtain ⟨a, ⟨ha, h⟩, rfl⟩ := hB
    exact ⟨a, ha, h, rfl⟩
  have hmaps : ∀ B ∈ T, f B ∈ Finset.Ico (0 : ℤ) ((R * M : ℕ) : ℤ) := by
    intro B hB
    obtain ⟨a, ha, h, rfl⟩ := memT B hB
    obtain ⟨-, -, -, h4, -⟩ := subdivisionHost_spec b C₀ A hA L hL M a ha
    simp only [hf]
    rw [h4, Finset.mem_Ico]
    have h0 := AvoidTrunc.pathSum_nonneg (A := A) hw a.host
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    refine ⟨Int.floor_nonneg.2 (by positivity), ?_⟩
    rw [Int.floor_lt]
    push_cast
    nlinarith
  have hdisj : ∀ B ∈ T, ∀ B' ∈ T, f B = f B' → B ≠ B' → Disjoint B B' := by
    intro B hB B' hB' hfe hne
    obtain ⟨a, ha, -, rfl⟩ := memT B hB
    obtain ⟨a', ha', -, rfl⟩ := memT B' hB'
    obtain ⟨g1, g2, g3, g4, g5⟩ := subdivisionHost_spec b C₀ A hA L hL M a ha
    obtain ⟨g1', g2', g3', g4', g5'⟩ := subdivisionHost_spec b C₀ A hA L hL M a' ha'
    have hfe' : ⌊(M : ℝ) * pathSum A L (subdivisionHost A L M a)⌋ =
        ⌊(M : ℝ) * pathSum A L (subdivisionHost A L M a')⌋ := hfe
    rcases dyadic_nested_or_disjoint A hA g1 g1' with h | h | h
    · exact absurd (Finset.Subset.antisymm h
        (g5 _ g1' (g2.trans h) g3' (hfe'.symm.trans g4))) hne
    · exact absurd (Finset.Subset.antisymm
        (g5' _ g1 (g2'.trans h) g3 (hfe'.trans g4')) h) hne
    · exact h
  have step : ∀ k ∈ Finset.Ico (0 : ℤ) ((R * M : ℕ) : ℤ),
      ∑ B ∈ T.filter (fun B ↦ f B = k), B.card ≤ A.card := by
    intro k _
    have hp : ((T.filter (fun B ↦ f B = k) : Finset (Finset ℤ)) : Set (Finset ℤ)).PairwiseDisjoint
        id := by
      intro B hB B' hB' hne
      have hB1 := Finset.mem_filter.1 hB
      have hB2 := Finset.mem_filter.1 hB'
      exact hdisj B hB1.1 B' hB2.1 (hB1.2.trans hB2.2.symm) hne
    have hc := Finset.card_biUnion (t := id) hp
    simp only [id] at hc
    rw [← hc]
    refine Finset.card_le_card ?_
    intro x hx
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨a, ha, -, rfl⟩ := memT B (Finset.mem_filter.1 hB).1
    obtain ⟨g1, -⟩ := subdivisionHost_spec b C₀ A hA L hL M a ha
    exact (Subdivision.mem_dyadicGrid.1 g1).1 hxB
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ k ∈ Finset.Ico (0 : ℤ) ((R * M : ℕ) : ℤ), A.card := Finset.sum_le_sum step
    _ = R * M * A.card := by
        rw [Finset.sum_const, Int.card_Ico, Int.sub_zero, Int.toNat_natCast, smul_eq_mul]

end MultilinearJumps

end
