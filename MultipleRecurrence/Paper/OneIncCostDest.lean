module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import MultipleRecurrence.Paper.OneIncreaseDefs
public import MultipleRecurrence.Paper.OneIncCostBasic

/-! # Lemma 4.1, Step 4: large `t_I` and the total size of the destinations
(C9) By (pathmass), the entries grouped at `A` with `t_I ≥ R₀` have weight at most `|A| / R₀`; the
distinct subdivision hosts `B_M(a)` with `⌊M t_{I_a}⌋ = j` are disjoint, for each of the `R₀ M`
values of `j`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncCost

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

theorem sum_card_le_of_disjoint (A : Finset ℤ) (F : Finset (Finset ℤ)) (hF : ∀ B ∈ F, B ⊆ A)
    (hd : ∀ B ∈ F, ∀ B' ∈ F, B ≠ B' → Disjoint B B') : ∑ B ∈ F, B.card ≤ A.card := by
  have h1 : (F.biUnion id).card = ∑ B ∈ F, B.card := Finset.card_biUnion hd
  have h2 : (F.biUnion id).card ≤ A.card := by
    refine Finset.card_le_card ?_
    intro x hx
    obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.1 hx
    exact hF I hI hxI
  exact h1 ▸ h2

/-- The distinct subdivision hosts of a group have total size at most `R₀ M |A|`. -/
theorem dest_sum_le (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (R₀ : ℕ) {A : Finset ℤ} (hAg : A ∈ S3.mo.good) :
    ∑ B ∈ (((groupEntries S3.Hs S3.co.stopped S3.co.grp L A).filter
        fun a => decide (pathSum A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A) a.host <
          R₀)).map (subdivisionHost A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A)
          (S3.Mf A))).toFinset, B.card ≤ R₀ * S3.Mf A * A.card := by
  classical
  have hAgr : A ∈ S3.co.groups := S3.mo.good_sub hAg
  have hAroot := group_isDyadicRoot S3 hAgr
  have hvalid := group_valid S3 hL hAgr
  set L' := groupEntries S3.Hs S3.co.stopped S3.co.grp L A with hL'
  set M := S3.Mf A with hMdef
  have hM : 1 ≤ M := (S3.Mf_le A hAg).1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hw : ∀ a ∈ L', 0 < a.weight := fun a ha => (hvalid a ha).2.2.2
  have hspec := fun a (ha : a ∈ L') => subdivisionHost_spec b C₀ A hAroot L' hvalid M a ha
  set T := ((L'.filter fun a => decide (pathSum A L' a.host < R₀)).map
    (subdivisionHost A L' M)).toFinset with hT
  have hTmem : ∀ B ∈ T, ∃ a ∈ L', pathSum A L' a.host < R₀ ∧ subdivisionHost A L' M a = B := by
    intro B hB
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hB)
    obtain ⟨haL, hlt⟩ := List.mem_filter.1 ha
    exact ⟨a, haL, by simpa using hlt, rfl⟩
  set g : Finset ℤ → ℤ := fun B => ⌊(M : ℝ) * pathSum A L' B⌋ with hg
  have hpath_nonneg : ∀ I, 0 ≤ pathSum A L' I := fun I =>
    Finset.sum_nonneg fun J _ => Subdivision.density_nonneg L' hw
  have hmaps : ∀ B ∈ T, g B ∈ Finset.Ico (0 : ℤ) ((R₀ * M : ℕ) : ℤ) := by
    intro B hB
    obtain ⟨a, ha, hlt, rfl⟩ := hTmem B hB
    obtain ⟨-, -, -, hfl, -⟩ := hspec a ha
    simp only [hg]
    rw [hfl, Finset.mem_Ico]
    refine ⟨Int.floor_nonneg.2 (mul_nonneg hMr.le (hpath_nonneg _)), ?_⟩
    rw [Int.floor_lt]
    push_cast
    nlinarith
  have hfiber : ∀ k : ℤ, ∑ B ∈ T.filter (fun B => g B = k), B.card ≤ A.card := by
    intro k
    refine sum_card_le_of_disjoint A _ ?_ ?_
    · intro B hB
      obtain ⟨a, ha, -, rfl⟩ := hTmem B (Finset.mem_filter.1 hB).1
      exact (Subdivision.mem_dyadicGrid.1 (hspec a ha).1).1
    · intro B hB B' hB' hne
      obtain ⟨hBT, hBk⟩ := Finset.mem_filter.1 hB
      obtain ⟨hB'T, hB'k⟩ := Finset.mem_filter.1 hB'
      obtain ⟨a, ha, -, rfl⟩ := hTmem B hBT
      obtain ⟨a', ha', -, rfl⟩ := hTmem B' hB'T
      obtain ⟨hBg, hah, -, hfl, hmax⟩ := hspec a ha
      obtain ⟨hB'g, ha'h, -, hfl', hmax'⟩ := hspec a' ha'
      have hocc := (hspec a ha).2.2.1
      have hocc' := (hspec a' ha').2.2.1
      simp only [hg] at hBk hB'k
      rcases dyadic_nested_or_disjoint A hAroot hBg hB'g with h | h | h
      · exfalso
        exact hne (Finset.Subset.antisymm h
          (hmax _ hB'g (hah.trans h) hocc' (hB'k.trans (hBk.symm.trans hfl))))
      · exfalso
        exact hne (Finset.Subset.antisymm
          (hmax' _ hBg (ha'h.trans h) hocc (hBk.trans (hB'k.symm.trans hfl'))) h)
      · exact h
  calc ∑ B ∈ T, B.card
      = ∑ k ∈ Finset.Ico (0 : ℤ) ((R₀ * M : ℕ) : ℤ), ∑ B ∈ T.filter (fun B => g B = k), B.card :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _k ∈ Finset.Ico (0 : ℤ) ((R₀ * M : ℕ) : ℤ), A.card :=
        Finset.sum_le_sum fun k _ => hfiber k
    _ = R₀ * M * A.card := by
        rw [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, smul_eq_mul]

/-- Per group: the entries with `t_I ≥ R₀` have weight at most `|A| / R₀`. -/
theorem big_t_weight (S3 : Stage3 b C₀ a₀ pstar qq K R P v L)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) {R₀ : ℕ} (hR₀ : 0 < R₀)
    {A : Finset ℤ} (hAgr : A ∈ S3.co.groups) :
    (((groupEntries S3.Hs S3.co.stopped S3.co.grp L A).filter fun a =>
        decide ((R₀ : ℝ) ≤ pathSum A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A)
          a.host)).map Paper.Entry.weight).sum ≤ A.card / R₀ := by
  classical
  have hAroot := group_isDyadicRoot S3 hAgr
  have hvalid := group_valid S3 hL hAgr
  have hsiteA := group_site S3 hL hsite hAgr
  set L' := groupEntries S3.Hs S3.co.stopped S3.co.grp L A with hL'
  have hw : ∀ a ∈ L', 0 < a.weight := fun a ha => (hvalid a ha).2.2.2
  have hR : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hpath_nonneg : ∀ I, 0 ≤ pathSum A L' I := fun I =>
    Finset.sum_nonneg fun J _ => Subdivision.density_nonneg L' hw
  have hhost : ∀ a ∈ L', a.host ∈ dyadicGrid A := fun a ha =>
    Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn (hvalid a ha).2.1,
      (hvalid a ha).2.1⟩
  -- Step 1: the weight is bounded by `R₀⁻¹ ∑ t w`.
  have h1 : ((L'.filter fun a => decide ((R₀ : ℝ) ≤ pathSum A L' a.host)).map
      Paper.Entry.weight).sum ≤ (R₀ : ℝ)⁻¹ *
        (L'.map fun a => pathSum A L' a.host * a.weight).sum := by
    rw [SparseDiscard.filter_sum_eq, ← List.sum_map_mul_left]
    refine Subdivision.list_sum_le _ _ _ fun a ha => ?_
    have hwa := (hw a ha).le
    have ht := hpath_nonneg a.host
    by_cases h : (R₀ : ℝ) ≤ pathSum A L' a.host
    · simp only [decide_eq_true_eq, h, ite_true]
      have : 1 ≤ (R₀ : ℝ)⁻¹ * pathSum A L' a.host := by
        rw [← div_eq_inv_mul, le_div_iff₀ hR]; linarith
      nlinarith
    · have : (decide ((R₀ : ℝ) ≤ pathSum A L' a.host)) = false := by simpa using h
      simp only [this]
      simp only [Bool.false_eq_true, ite_false]
      positivity
  -- Step 2: regroup by host.
  have h2 : (L'.map fun a => pathSum A L' a.host * a.weight).sum =
      ∑ I ∈ dyadicGrid A, pathSum A L' I * density L' I * I.card := by
    have e := Subdivision.sum_filter_eq (dyadicGrid A) Paper.Entry.host
      (fun a => pathSum A L' a.host * a.weight) L'
    have e2 : (L'.map fun a => if a.host ∈ dyadicGrid A then pathSum A L' a.host * a.weight
        else 0).sum = (L'.map fun a => pathSum A L' a.host * a.weight).sum := by
      congr 1
      refine List.map_congr_left fun a ha => ?_
      simp [hhost a ha]
    rw [e2] at e
    rw [← e]
    refine Finset.sum_congr rfl fun I hI => ?_
    have : ((L'.filter fun a => decide (a.host = I)).map fun a => pathSum A L' a.host * a.weight)
        = (L'.filter fun a => decide (a.host = I)).map fun a => pathSum A L' I * a.weight := by
      refine List.map_congr_left fun a ha => ?_
      have := (List.mem_filter.1 ha).2
      simp only [decide_eq_true_eq] at this
      rw [this]
    rw [this, List.sum_map_mul_left, ← Subdivision.density_mul_card hI]
    ring
  have h3 := (pathmass_right b C₀ A hAroot L' hvalid hsiteA).2
  have h4 := (pathmass_right b C₀ A hAroot L' hvalid hsiteA).1
  have h5 : (L'.map fun a => pathSum A L' a.host * a.weight).sum ≤ A.card := by
    rw [h2, h4]; exact h3
  calc _ ≤ (R₀ : ℝ)⁻¹ * (A.card : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ = _ := by rw [div_eq_inv_mul]

theorem filter_map_sum (L : List Paper.Entry) (p : Paper.Entry → Bool) (f : Paper.Entry → ℝ) :
    ((L.filter p).map f).sum = (L.map fun a => if p a = true then f a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a = true
    · simp [h, ih]
    · simp [h, ih]

theorem filter_filter_sum (L : List Paper.Entry) (p q : Paper.Entry → Bool) :
    (((L.filter p).filter q).map Paper.Entry.weight).sum =
      (L.map fun a => if (p a && q a) = true then a.weight else 0).sum := by
  rw [List.filter_filter, SparseDiscard.filter_sum_eq]
  simp only [Bool.and_comm]

open Classical in
theorem grouped_weight_split (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (R₀ : ℕ) :
    ((L.filter fun a => decide (S3.Grouped a ∧ (R₀ : ℝ) ≤ S3.tOf a)).map
        Paper.Entry.weight).sum =
      ∑ A ∈ S3.mo.good, (((groupEntries S3.Hs S3.co.stopped S3.co.grp L A).filter fun a =>
        decide ((R₀ : ℝ) ≤ pathSum A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A)
          a.host)).map Paper.Entry.weight).sum := by
  set F : Paper.Entry → ℝ := fun a =>
    if decide (S3.Grouped a ∧ (R₀ : ℝ) ≤ S3.tOf a) = true then a.weight else 0 with hF
  have hterm : ∀ A ∈ S3.mo.good,
      (((groupEntries S3.Hs S3.co.stopped S3.co.grp L A).filter fun a =>
        decide ((R₀ : ℝ) ≤ pathSum A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A)
          a.host)).map Paper.Entry.weight).sum =
      ((L.filter fun a => decide (S3.co.grp a.host = A)).map F).sum := by
    intro A hA
    calc _ = (L.map fun a => if (decide (a.host ∈ S3.Hs ∧ a.host ∉ S3.co.stopped ∧
          S3.co.grp a.host = A) && decide ((R₀ : ℝ) ≤ pathSum A
          (groupEntries S3.Hs S3.co.stopped S3.co.grp L A) a.host)) = true
          then a.weight else 0).sum :=
          filter_filter_sum L (fun a => decide (a.host ∈ S3.Hs ∧ a.host ∉ S3.co.stopped ∧
            S3.co.grp a.host = A)) (fun a => decide ((R₀ : ℝ) ≤ pathSum A
            (groupEntries S3.Hs S3.co.stopped S3.co.grp L A) a.host))
      _ = _ := by
        rw [filter_map_sum]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        by_cases hg : S3.co.grp a.host = A
        · subst hg
          simp [hF, Stage3.Grouped, Stage3.tOf, hA]
        · simp [hg]
  rw [SparseDiscard.filter_sum_eq, Finset.sum_congr rfl hterm,
    Subdivision.sum_filter_eq S3.mo.good (fun a => S3.co.grp a.host) F L]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  by_cases hG : S3.Grouped a
  · simp [hF, hG, hG.2.2]
  · simp [hF, hG]

theorem mass_sum_le (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) :
    ∑ A ∈ S3.co.groups, (A.card : ℝ) ≤ ((oiTstar m C₀ a₀ : ℝ) + 1) * P.card := by
  classical
  have hcard : ∀ A ∈ S3.co.groups, (A.card : ℝ) = ∑ y ∈ P, if y ∈ A then (1 : ℝ) else 0 := by
    intro A hA
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (group_subset S3 hA)]
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  calc ∑ y ∈ P, ∑ A ∈ S3.co.groups, (if y ∈ A then (1 : ℝ) else 0)
      ≤ ∑ _y ∈ P, ((oiTstar m C₀ a₀ : ℝ) + 1) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.sum_boole]
        exact S3.co.mass y
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end OneIncCost

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

open Classical in
/-- (C9, display (pathmass), Step 4) large `t_I` and the total size of the destinations. -/
theorem destination_bound (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L) (R₀ : ℕ) (hR₀ : 0 < R₀) :
    (((L.filter fun a => decide (S3.Grouped a ∧ (R₀ : ℝ) ≤ S3.tOf a)).map
        Paper.Entry.weight).sum ≤ ((oiTstar m C₀ a₀ : ℝ) + 1) * P.card / R₀) ∧
    ∀ A ∈ S3.mo.good, ∑ B ∈ (((groupEntries S3.Hs S3.co.stopped S3.co.grp L A).filter
        fun a => pathSum A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A) a.host < R₀).map
        (subdivisionHost A (groupEntries S3.Hs S3.co.stopped S3.co.grp L A) (S3.Mf A))).toFinset,
        B.card ≤ R₀ * S3.Mf A * A.card := by
  have _ := hP
  refine ⟨?_, fun A hA => OneIncCost.dest_sum_le S3 hL R₀ hA⟩
  have hR : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  rw [OneIncCost.grouped_weight_split]
  calc _ ≤ ∑ A ∈ S3.mo.good, (A.card : ℝ) / R₀ :=
        Finset.sum_le_sum fun A hA =>
          OneIncCost.big_t_weight S3 hL hsite hR₀ (S3.mo.good_sub hA)
    _ = (∑ A ∈ S3.mo.good, (A.card : ℝ)) / R₀ := by rw [Finset.sum_div]
    _ ≤ (∑ A ∈ S3.co.groups, (A.card : ℝ)) / R₀ := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg S3.mo.good_sub fun _ _ _ => Nat.cast_nonneg _)
          hR.le
    _ ≤ _ := by
        exact div_le_div_of_nonneg_right (OneIncCost.mass_sum_le S3) hR.le

end MultilinearJumps

end
