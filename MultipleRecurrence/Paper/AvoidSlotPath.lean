module

public import MultipleRecurrence.Paper.AvoidDefs

/-! # Lemma `avoid`, one slot: the path estimate

For a fixed index `l` and a point `y`, the total density of the hosts through `y` that carry an
entry `a` with `k_a ≤ l ≤ log₂|B_M(a)|` is at most `(⌈C₀⌉ + 1)(M⁻¹ + h)` (paper `eqref{path}`):
the hosts of at most `⌈C₀⌉` levels above `l` contribute at most `h` each, and the lower ones lie
in a single subdivision class, whose path sum increases by less than `M⁻¹`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace AvoidSlot

theorem pathSum_anti {A : Finset ℤ} {L : List Paper.Entry} (hw : ∀ a ∈ L, 0 < a.weight)
    {I J : Finset ℤ} (hIJ : I ⊆ J) : pathSum A L J ≤ pathSum A L I := by
  classical
  unfold pathSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun K _ _ => Subdivision.density_nonneg L hw
  intro K hK
  simp only [Finset.mem_filter] at hK ⊢
  exact ⟨hK.1, hIJ.trans_ssubset hK.2⟩

open Classical in
/-- The hosts of the entries `a` that are eligible for the index `l`, i.e.
`k_a ≤ l ≤ log₂|B_M(a)|`. -/
noncomputable def eligHosts (A : Finset ℤ) (L : List Paper.Entry) (M l : ℕ) : Finset (Finset ℤ) :=
  (Paper.occupiedHosts L).filter fun I => ∃ a ∈ L, a.host = I ∧ Nat.log 2 a.len ≤ l ∧
    l ≤ Nat.log 2 (subdivisionHost A L M a).card

theorem log_card_le_of_admissible {C₀ : ℝ} {cc : ℕ} (hcc : C₀ ≤ cc) {I : Finset ℤ} {N : ℕ}
    (hI : (I.card : ℝ) ≤ C₀ * N) (hIpos : 0 < I.card) :
    Nat.log 2 I.card ≤ Nat.log 2 N + cc := by
  have h1 : I.card ≤ cc * N := by
    have : (I.card : ℝ) ≤ cc * N := hI.trans (mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg _))
    exact_mod_cast this
  have h2 : cc ≤ 2 ^ cc := (Nat.lt_two_pow_self).le
  have h3 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h4 : I.card < 2 ^ (Nat.log 2 N + cc + 1) := by
    calc I.card ≤ cc * N := h1
      _ ≤ 2 ^ cc * N := Nat.mul_le_mul_right _ h2
      _ < 2 ^ cc * 2 ^ (Nat.log 2 N + 1) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
      _ = 2 ^ (Nat.log 2 N + cc + 1) := by rw [← pow_add]; congr 1; omega
  have := Nat.log_lt_of_lt_pow hIpos.ne' h4
  omega

theorem path_bound (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ) (hA : Paper.IsDyadicRoot A)
    (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A) (M : ℕ) (hM : 1 ≤ M) (h : ℝ)
    (hh0 : 0 ≤ h) (hh : ∀ I ∈ Paper.occupiedHosts L, density L I ≤ h) (cc : ℕ) (hcc : C₀ ≤ cc)
    (l : ℕ) (y : ℤ) :
    ∑ I ∈ (eligHosts A L M l).filter (fun I => y ∈ I), density L I ≤
      ((cc : ℝ) + 1) * ((M : ℝ)⁻¹ + h) := by
  classical
  have hw : ∀ a ∈ L, 0 < a.weight := fun a ha => (hL a ha).2.2.2
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set Ey := (eligHosts A L M l).filter (fun I => y ∈ I) with hEy
  have memEy : ∀ I ∈ Ey, I ∈ dyadicGrid A ∧ y ∈ I ∧ I ∈ Paper.occupiedHosts L ∧
      ∃ a ∈ L, a.host = I ∧ Nat.log 2 a.len ≤ l ∧ l ≤ Nat.log 2 (subdivisionHost A L M a).card := by
    intro I hI
    simp only [hEy, eligHosts, Finset.mem_filter] at hI
    obtain ⟨⟨hocc, ha⟩, hy⟩ := hI
    obtain ⟨a, haL, rfl, hk⟩ := ha
    refine ⟨?_, hy, hocc, a, haL, rfl, hk⟩
    exact Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn (hL a haL).2.1,
      (hL a haL).2.1⟩
  have cardpow : ∀ I ∈ dyadicGrid A, ∃ k, I.card = 2 ^ k := fun I hI =>
    Subdivision.card_of_isDyadicIn (Subdivision.mem_dyadicGrid.1 hI).2
  have logcard : ∀ I ∈ dyadicGrid A, 2 ^ (Nat.log 2 I.card) = I.card := by
    intro I hI
    obtain ⟨k, hk⟩ := cardpow I hI
    rw [hk, Nat.log_pow (by norm_num)]
  have chain : ∀ I ∈ Ey, ∀ J ∈ Ey, I ⊆ J ∨ J ⊆ I := by
    intro I hI J hJ
    obtain ⟨hIg, hyI, -⟩ := memEy I hI
    obtain ⟨hJg, hyJ, -⟩ := memEy J hJ
    rcases dyadic_nested_or_disjoint A hA hIg hJg with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact (Finset.disjoint_left.1 h1 hyI hyJ).elim
  have loginj : ∀ I ∈ Ey, ∀ J ∈ Ey, Nat.log 2 I.card = Nat.log 2 J.card → I = J := by
    intro I hI J hJ hlog
    have hIg := (memEy I hI).1
    have hJg := (memEy J hJ).1
    have hc : I.card = J.card := by rw [← logcard I hIg, ← logcard J hJg, hlog]
    rcases chain I hI J hJ with h1 | h1
    · exact Finset.eq_of_subset_of_card_le h1 (le_of_eq hc.symm)
    · exact (Finset.eq_of_subset_of_card_le h1 (le_of_eq hc)).symm
  have cardle_of_log : ∀ I ∈ dyadicGrid A, ∀ J ∈ dyadicGrid A,
      Nat.log 2 I.card ≤ Nat.log 2 J.card → I.card ≤ J.card := by
    intro I hI J hJ hlog
    rw [← logcard I hI, ← logcard J hJ]
    exact Nat.pow_le_pow_right (by norm_num) hlog
  set Elo := Ey.filter (fun I => Nat.log 2 I.card ≤ l) with hElo
  set Ehi := Ey.filter (fun I => ¬ Nat.log 2 I.card ≤ l) with hEhi
  rw [← Finset.sum_filter_add_sum_filter_not Ey (fun I => Nat.log 2 I.card ≤ l)]
  have hhi : ∑ I ∈ Ehi, density L I ≤ cc * h := by
    have hcard : Ehi.card ≤ cc := by
      have : Ehi.card ≤ (Finset.Ioc l (l + cc)).card := by
        refine Finset.card_le_card_of_injOn (fun I => Nat.log 2 I.card) ?_ ?_
        · intro I hI
          obtain ⟨hIE, hnot⟩ := Finset.mem_filter.1 hI
          obtain ⟨hg, hy', hocc, a, haL, rfl, hk, hl⟩ := memEy _ hIE
          have hadm := (hL a haL).2.2.1
          have := log_card_le_of_admissible hcc hadm.2.2.2
            (Subdivision.card_pos_of_isDyadicIn (hL a haL).2.1)
          simp only [Finset.coe_Ioc, Set.mem_Ioc]
          omega
        · intro I hI J hJ hlog
          exact loginj I (Finset.mem_filter.1 hI).1 J (Finset.mem_filter.1 hJ).1 hlog
      simpa using this
    calc ∑ I ∈ Ehi, density L I ≤ ∑ I ∈ Ehi, h :=
          Finset.sum_le_sum fun I hI => hh I (memEy I (Finset.mem_filter.1 hI).1).2.2.1
      _ = Ehi.card * h := by simp
      _ ≤ cc * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hh0
  have hlo : ∑ I ∈ Elo, density L I ≤ (M : ℝ)⁻¹ + h := by
    rcases Elo.eq_empty_or_nonempty with hE | hE
    · rw [hE, Finset.sum_empty]; positivity
    obtain ⟨I0, hI0, hmin⟩ := Elo.exists_min_image Finset.card hE
    obtain ⟨I1, hI1, hmax⟩ := Elo.exists_max_image Finset.card hE
    have hEloEy : ∀ I ∈ Elo, I ∈ Ey := fun I hI => (Finset.mem_filter.1 hI).1
    have sub0 : ∀ I ∈ Elo, I0 ⊆ I := by
      intro I hI
      rcases chain I0 (hEloEy I0 hI0) I (hEloEy I hI) with h1 | h1
      · exact h1
      · have := Finset.eq_of_subset_of_card_le h1 (hmin I hI)
        rw [this]
    have sub1 : ∀ I ∈ Elo, I ⊆ I1 := by
      intro I hI
      rcases chain I (hEloEy I hI) I1 (hEloEy I1 hI1) with h1 | h1
      · exact h1
      · have := Finset.eq_of_subset_of_card_le h1 (hmax I hI)
        rw [this]
    have hbd : ∀ I ∈ Elo, ∃ B ∈ dyadicGrid A, I ⊆ B ∧ l ≤ Nat.log 2 B.card ∧
        ⌊(M : ℝ) * pathSum A L B⌋ = ⌊(M : ℝ) * pathSum A L I⌋ := by
      intro I hI
      obtain ⟨-, -, -, a, haL, rfl, hk, hl⟩ := memEy I (hEloEy I hI)
      obtain ⟨g1, g2, g3, g4, -⟩ := subdivisionHost_spec b C₀ A hA L hL M a haL
      exact ⟨_, g1, g2, hl, g4⟩
    have hfl : ⌊(M : ℝ) * pathSum A L I0⌋ = ⌊(M : ℝ) * pathSum A L I1⌋ := by
      obtain ⟨B, hBg, hI0B, hlB, hfB⟩ := hbd I0 hI0
      have hI1g := (memEy I1 (hEloEy I1 hI1)).1
      have hI1B : I1 ⊆ B := by
        have hyB : y ∈ B := hI0B (memEy I0 (hEloEy I0 hI0)).2.1
        have hyI1 := (memEy I1 (hEloEy I1 hI1)).2.1
        rcases dyadic_nested_or_disjoint A hA hI1g hBg with h1 | h1 | h1
        · exact h1
        · have hc : I1.card ≤ B.card :=
            cardle_of_log _ hI1g _ hBg ((Finset.mem_filter.1 hI1).2.trans hlB)
          have := Finset.eq_of_subset_of_card_le h1 hc
          rw [this]
        · exact (Finset.disjoint_left.1 h1 hyI1 hyB).elim
      have a1 := pathSum_anti (A := A) hw hI1B
      have a2 := pathSum_anti (A := A) hw (sub1 I0 hI0)
      have f1 : ⌊(M : ℝ) * pathSum A L B⌋ ≤ ⌊(M : ℝ) * pathSum A L I1⌋ :=
        Int.floor_mono (mul_le_mul_of_nonneg_left a1 hMpos.le)
      have f2 : ⌊(M : ℝ) * pathSum A L I1⌋ ≤ ⌊(M : ℝ) * pathSum A L I0⌋ :=
        Int.floor_mono (mul_le_mul_of_nonneg_left a2 hMpos.le)
      have f3 : ⌊(M : ℝ) * pathSum A L I0⌋ ≤ ⌊(M : ℝ) * pathSum A L I1⌋ := by
        rw [← hfB]; exact f1
      exact le_antisymm f3 f2
    have hdiff : (M : ℝ) * (pathSum A L I0 - pathSum A L I1) < 1 := by
      have := Int.abs_sub_lt_one_of_floor_eq_floor hfl
      rw [← mul_sub] at this
      exact (le_abs_self _).trans_lt this
    have hS : ∑ I ∈ Elo.erase I0, density L I ≤ pathSum A L I0 - pathSum A L I1 := by
      have hdisj : Disjoint (Elo.erase I0) ((dyadicGrid A).filter (fun K => I1 ⊂ K)) := by
        rw [Finset.disjoint_left]
        intro I hI1' hI2'
        have h1 := (Finset.mem_filter.1 hI2').2
        have h3 := sub1 I (Finset.mem_of_mem_erase hI1')
        exact lt_irrefl _ (h1.trans_le h3)
      have hsub : Elo.erase I0 ∪ (dyadicGrid A).filter (fun K => I1 ⊂ K) ⊆
          (dyadicGrid A).filter (fun K => I0 ⊂ K) := by
        intro K hK
        rcases Finset.mem_union.1 hK with hK | hK
        · obtain ⟨hne, hKE⟩ := Finset.mem_erase.1 hK
          refine Finset.mem_filter.2 ⟨(memEy K (hEloEy K hKE)).1, ?_⟩
          exact lt_of_le_of_ne (sub0 K hKE) (Ne.symm hne)
        · obtain ⟨hKg, hK1⟩ := Finset.mem_filter.1 hK
          exact Finset.mem_filter.2 ⟨hKg, (sub0 I1 hI1).trans_lt hK1⟩
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun K _ _ => Subdivision.density_nonneg (I := K) L hw)
      rw [Finset.sum_union hdisj] at this
      unfold pathSum
      linarith
    have hd2 : pathSum A L I0 - pathSum A L I1 ≤ (M : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ hMpos]; nlinarith
    calc ∑ I ∈ Elo, density L I
        = density L I0 + ∑ I ∈ Elo.erase I0, density L I := (Finset.add_sum_erase _ _ hI0).symm
      _ ≤ h + (pathSum A L I0 - pathSum A L I1) :=
          add_le_add (hh I0 (memEy I0 (hEloEy I0 hI0)).2.2.1) hS
      _ ≤ _ := by linarith
  have hcc0 : (0 : ℝ) ≤ cc := Nat.cast_nonneg _
  have hMi : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.2 hMpos.le
  nlinarith [mul_nonneg hcc0 hMi]

end AvoidSlot

end MultilinearJumps

end
