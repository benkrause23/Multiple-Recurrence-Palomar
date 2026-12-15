module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import MultipleRecurrence.Paper.Basic
public import MultipleRecurrence.Paper.Subdivision

/-! # The bound along a dyadic path

Section 9 of `sources/Multilinear_Jumps_Standalone.tex` (lines 906–911), display `(path)`:
along the dyadic intervals containing a point `y`, the densities of the eligible hosts sum to
`≲ M⁻¹ + h`. Graph node `eq:path`. -/

@[expose] public section

namespace MultilinearJumps

namespace PathBound

theorem card_eq_pow {A J : Finset ℤ} (hJ : J ∈ dyadicGrid A) :
    J.card = 2 ^ Nat.log 2 J.card := by
  obtain ⟨k, hk⟩ := Subdivision.card_of_isDyadicIn (Subdivision.mem_dyadicGrid.1 hJ).2
  rw [hk, Nat.log_pow (by norm_num)]

theorem log_lt_of_card_lt {A J K : Finset ℤ} (hJ : J ∈ dyadicGrid A) (hK : K ∈ dyadicGrid A)
    (h : J.card < K.card) : Nat.log 2 J.card < Nat.log 2 K.card := by
  have h1 := card_eq_pow hJ
  have h2 := card_eq_pow hK
  by_contra hc
  have hc := not_lt.1 hc
  have h3 : 2 ^ Nat.log 2 K.card ≤ 2 ^ Nat.log 2 J.card :=
    Nat.pow_le_pow_right (by norm_num) hc
  have h4 : K.card ≤ J.card := by
    calc K.card = 2 ^ Nat.log 2 K.card := h2
      _ ≤ 2 ^ Nat.log 2 J.card := h3
      _ = J.card := h1.symm
  exact absurd (lt_of_le_of_lt h4 h) (lt_irrefl _)

theorem chain {A : Finset ℤ} (hA : Paper.IsDyadicRoot A) {y : ℤ} {J K : Finset ℤ}
    (hJ : J ∈ dyadicGrid A) (hK : K ∈ dyadicGrid A) (hyJ : y ∈ J) (hyK : y ∈ K) :
    J ⊆ K ∨ K ⊆ J := by
  rcases dyadic_nested_or_disjoint A hA hJ hK with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hyK (Finset.disjoint_left.1 h hyJ)

theorem density_le_of_occupied {L : List Paper.Entry} {h : ℝ} (hh0 : 0 ≤ h)
    (hh : ∀ I ∈ Paper.occupiedHosts L, density L I ≤ h) (I : Finset ℤ) : density L I ≤ h := by
  by_cases hI : I ∈ Paper.occupiedHosts L
  · exact hh I hI
  · have : (L.filter fun a ↦ decide (a.host = I)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha hd
      apply hI
      have hd' : a.host = I := by simpa using hd
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, hd'⟩)
    simp [density, this, hh0]

theorem pathSum_anti {A : Finset ℤ} {L : List Paper.Entry} (hα : ∀ J, 0 ≤ density L J)
    {I J : Finset ℤ} (h : I ⊆ J) : pathSum A L J ≤ pathSum A L I := by
  classical
  unfold pathSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun P _ _ => hα P)
  intro P hP
  rw [Finset.mem_filter] at hP ⊢
  exact ⟨hP.1, Finset.ssubset_of_subset_of_ssubset h hP.2⟩

theorem fiber_sum {A : Finset ℤ} {L : List Paper.Entry} (hα : ∀ J, 0 ≤ density L J) {h : ℝ}
    (hdh : ∀ J, density L J ≤ h) (M : ℕ) (hM : 1 ≤ M) (F : Finset (Finset ℤ))
    (hF : ∀ J ∈ F, J ∈ dyadicGrid A)
    (hch : ∀ J ∈ F, ∀ K ∈ F, J ⊆ K ∨ K ⊆ J) (c : ℤ)
    (hc : ∀ J ∈ F, ⌊(M : ℝ) * pathSum A L J⌋ = c) :
    ∑ J ∈ F, density L J ≤ (M : ℝ)⁻¹ + h := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMh : 0 ≤ (M : ℝ)⁻¹ + h :=
    add_nonneg (by positivity) ((hα ∅).trans (hdh ∅))
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simpa using hMh
  obtain ⟨Imin, hmin, hminle⟩ := F.exists_min_image Finset.card hne
  obtain ⟨Imax, hmax, hmaxle⟩ := F.exists_max_image Finset.card hne
  have hsub : Imin ⊆ Imax := by
    rcases hch Imin hmin Imax hmax with h1 | h1
    · exact h1
    · have := Finset.eq_of_subset_of_card_le h1 (hminle Imax hmax)
      rw [this]
  have hD : ∑ P ∈ (dyadicGrid A).filter (Imax ⊂ ·), density L P +
      ∑ J ∈ F.erase Imin, density L J ≤ pathSum A L Imin := by
    rw [← Finset.sum_union]
    · unfold pathSum
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun P _ _ => hα P)
      intro P hP
      rw [Finset.mem_union] at hP
      rw [Finset.mem_filter]
      rcases hP with hP | hP
      · rw [Finset.mem_filter] at hP
        exact ⟨hP.1, Finset.ssubset_of_subset_of_ssubset hsub hP.2⟩
      · obtain ⟨hne', hP'⟩ := Finset.mem_erase.1 hP
        refine ⟨hF P hP', ?_⟩
        rcases hch Imin hmin P hP' with h1 | h1
        · exact Finset.ssubset_iff_subset_ne.2 ⟨h1, Ne.symm hne'⟩
        · exact absurd (Finset.eq_of_subset_of_card_le h1 (hminle P hP')) hne'
    · rw [Finset.disjoint_left]
      intro P hP1 hP2
      rw [Finset.mem_filter] at hP1
      have h5 := Finset.card_lt_card hP1.2
      have h6 := hmaxle P (Finset.mem_of_mem_erase hP2)
      omega
  have hmin' := hc Imin hmin
  have hmax' := hc Imax hmax
  have h7 : (c : ℝ) ≤ (M : ℝ) * pathSum A L Imax := by
    rw [← hmax']; exact Int.floor_le _
  have h8 : (M : ℝ) * pathSum A L Imin < c + 1 := by
    rw [← hmin']; exact Int.lt_floor_add_one _
  have h9 : pathSum A L Imin - pathSum A L Imax < (M : ℝ)⁻¹ := by
    calc pathSum A L Imin - pathSum A L Imax
        = (M : ℝ)⁻¹ * ((M : ℝ) * (pathSum A L Imin - pathSum A L Imax)) := by field_simp
      _ < (M : ℝ)⁻¹ * 1 := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = (M : ℝ)⁻¹ := mul_one _
  have hD' : pathSum A L Imax + ∑ J ∈ F.erase Imin, density L J ≤ pathSum A L Imin := hD
  rw [← Finset.add_sum_erase F _ hmin]
  have h10 := hdh Imin
  linarith

end PathBound

variable {m : ℕ}

open Classical in
theorem path_bound (b : Fin m → ℤ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (A : Finset ℤ)
    (hA : Paper.IsDyadicRoot A) (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A)
    (hsite : Paper.SiteCondition A L) (M : ℕ) (hM : 1 ≤ M) (l : ℕ) (h : ℝ) (hh0 : 0 ≤ h)
    (hh : ∀ I ∈ Paper.occupiedHosts L, density L I ≤ h) (y : ℤ) :
    ∑ I ∈ (dyadicGrid A).filter (fun I ↦ y ∈ I ∧ ∃ a ∈ L, a.host = I ∧
        Nat.log 2 a.len ≤ l ∧ l ≤ Nat.log 2 (subdivisionHost A L M a).card), density L I ≤
      (2 + Real.logb 2 C₀) * ((M : ℝ)⁻¹ + h) := by
  have _ := hsite
  have hw : ∀ a ∈ L, 0 < a.weight := fun a ha => (hL a ha).2.2.2
  have hα : ∀ J, 0 ≤ density L J := fun J => Subdivision.density_nonneg L hw
  have hdh := PathBound.density_le_of_occupied hh0 hh
  have hc0 : 0 ≤ Real.logb 2 C₀ := Real.logb_nonneg (by norm_num) hC₀
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMh : 0 ≤ (M : ℝ)⁻¹ + h := add_nonneg (by positivity) hh0
  set E := (dyadicGrid A).filter (fun I ↦ y ∈ I ∧ ∃ a ∈ L, a.host = I ∧
        Nat.log 2 a.len ≤ l ∧ l ≤ Nat.log 2 (subdivisionHost A L M a).card) with hE
  set K : ℕ := ⌈1 + Real.logb 2 C₀⌉₊ with hK
  have hK1 : 1 ≤ K := Nat.ceil_pos.2 (by linarith)
  have hdata : ∀ I ∈ E, I ∈ dyadicGrid A ∧ y ∈ I ∧ ∃ B, B ∈ dyadicGrid A ∧ I ⊆ B ∧
      ⌊(M : ℝ) * pathSum A L B⌋ = ⌊(M : ℝ) * pathSum A L I⌋ ∧ l ≤ Nat.log 2 B.card ∧
      Nat.log 2 I.card < l + K := by
    intro I hIE
    obtain ⟨hI, hy, a, ha, rfl, hk, hl⟩ := Finset.mem_filter.1 hIE
    obtain ⟨hB, hsub, -, hfl, -⟩ := subdivisionHost_spec b C₀ A hA L hL M a ha
    refine ⟨hI, hy, _, hB, hsub, hfl, hl, ?_⟩
    obtain ⟨-, -, hadm, -⟩ := hL a ha
    have hcard := hadm.2.2.2
    have hN : (a.len : ℝ) < 2 ^ (Nat.log 2 a.len + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) a.len
    have hpow : (2 : ℝ) ^ (Nat.log 2 a.len + 1) ≤ 2 ^ (l + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hu : ((a.host.card : ℕ) : ℝ) = 2 ^ Nat.log 2 a.host.card := by
      exact_mod_cast PathBound.card_eq_pow hI
    have h2 : (2 : ℝ) ^ Nat.log 2 a.host.card < 2 ^ (l + 1) * C₀ := by
      rw [← hu]
      calc (a.host.card : ℝ) ≤ C₀ * a.len := hcard
        _ < C₀ * 2 ^ (l + 1) := by
          apply mul_lt_mul_of_pos_left (lt_of_lt_of_le hN hpow) (by linarith)
        _ = _ := mul_comm _ _
    have h3 : (Nat.log 2 a.host.card : ℝ) < l + 1 + Real.logb 2 C₀ := by
      have h4 : (2 : ℝ) ^ (Nat.log 2 a.host.card : ℝ) <
          2 ^ ((l : ℝ) + 1 + Real.logb 2 C₀) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
        have e1 : (2 : ℝ) ^ (((l : ℝ) + 1)) = 2 ^ (l + 1) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
        rw [e1, Real.rpow_natCast]
        exact h2
      exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 h4
    have h5 : (1 + Real.logb 2 C₀) ≤ (K : ℝ) := Nat.le_ceil _
    have : (Nat.log 2 a.host.card : ℝ) < ((l + K : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have key : ∀ I ∈ E, ∀ I' ∈ E, ⌊(M : ℝ) * pathSum A L I⌋ < ⌊(M : ℝ) * pathSum A L I'⌋ →
      max (Nat.log 2 I'.card) l < max (Nat.log 2 I.card) l := by
    intro I hI I' hI' hlt
    obtain ⟨hIg, hyI, -⟩ := hdata I hI
    obtain ⟨hIg', hyI', B', hB', hsub', hfl', hl', -⟩ := hdata I' hI'
    have hyB' : y ∈ B' := hsub' hyI'
    have hcls : ⌊(M : ℝ) * pathSum A L B'⌋ > ⌊(M : ℝ) * pathSum A L I⌋ := by
      rw [hfl']; exact hlt
    have hB'I : B' ⊆ I := by
      rcases PathBound.chain hA hIg hB' hyI hyB' with h1 | h1
      · exfalso
        have := PathBound.pathSum_anti (A := A) hα h1
        have h2 : (M : ℝ) * pathSum A L B' ≤ (M : ℝ) * pathSum A L I :=
          mul_le_mul_of_nonneg_left this hM'.le
        have := Int.floor_le_floor h2
        omega
      · exact h1
    have hne : B' ≠ I := by
      intro he
      rw [he] at hcls
      exact lt_irrefl _ hcls
    have hlt2 : B'.card < I.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hB'I, hne⟩)
    have h3 := PathBound.log_lt_of_card_lt hB' hIg hlt2
    have h4 : Nat.log 2 I'.card ≤ Nat.log 2 B'.card :=
      Nat.log_mono_right (Finset.card_le_card hsub')
    omega
  have hmaps : ∀ I ∈ E, max (Nat.log 2 I.card) l ∈ Finset.Ico l (l + K) := by
    intro I hI
    obtain ⟨-, -, B, -, -, -, -, hu⟩ := hdata I hI
    rw [Finset.mem_Ico]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ ρ ∈ Finset.Ico l (l + K),
      ∑ I ∈ E.filter (fun I ↦ max (Nat.log 2 I.card) l = ρ), density L I ≤ (M : ℝ)⁻¹ + h := by
    intro ρ _
    set F := E.filter (fun I ↦ max (Nat.log 2 I.card) l = ρ) with hF
    rcases F.eq_empty_or_nonempty with he | ⟨I0, hI0⟩
    · rw [he]; simpa using hMh
    · have hFE : ∀ J ∈ F, J ∈ E ∧ max (Nat.log 2 J.card) l = ρ := fun J hJ => Finset.mem_filter.1 hJ
      refine PathBound.fiber_sum hα hdh M hM F (fun J hJ => (hdata J (hFE J hJ).1).1)
        (fun J hJ J' hJ' => ?_) ⌊(M : ℝ) * pathSum A L I0⌋ (fun J hJ => ?_)
      · exact PathBound.chain hA (hdata J (hFE J hJ).1).1 (hdata J' (hFE J' hJ').1).1
          (hdata J (hFE J hJ).1).2.1 (hdata J' (hFE J' hJ').1).2.1
      · rcases lt_trichotomy ⌊(M : ℝ) * pathSum A L J⌋ ⌊(M : ℝ) * pathSum A L I0⌋ with h1 | h1 | h1
        · have := key J (hFE J hJ).1 I0 (hFE I0 hI0).1 h1
          have := (hFE J hJ).2
          have := (hFE I0 hI0).2
          omega
        · exact h1
        · have := key I0 (hFE I0 hI0).1 J (hFE J hJ).1 h1
          have := (hFE J hJ).2
          have := (hFE I0 hI0).2
          omega
  calc ∑ ρ ∈ Finset.Ico l (l + K), ∑ I ∈ E.filter (fun I ↦ max (Nat.log 2 I.card) l = ρ),
        density L I ≤ ∑ ρ ∈ Finset.Ico l (l + K), ((M : ℝ)⁻¹ + h) := Finset.sum_le_sum hfib
    _ = (K : ℝ) * ((M : ℝ)⁻¹ + h) := by simp [mul_add]
    _ ≤ (2 + Real.logb 2 C₀) * ((M : ℝ)⁻¹ + h) := by
        refine mul_le_mul_of_nonneg_right ?_ hMh
        have := Nat.ceil_lt_add_one (a := 1 + Real.logb 2 C₀) (by linarith)
        linarith

end MultilinearJumps

end
