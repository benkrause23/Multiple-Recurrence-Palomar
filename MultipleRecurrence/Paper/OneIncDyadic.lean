module

public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1: dyadic combinatorics

The numerical exponent `exists_adj_exponent` (C0), the proposal of Step 4 (`proposal_unique_exists`,
C10a), its admissibility (`proposal_admissible`, C10b), the size of the boundary chains
(`chains_card`, C10c), monotonicity of the subdivision host (`subdivisionHost_sub_of_index_ne`,
C11a) and ordering of hosts after fates (`hostsOrdered_applyFates`, C11b). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

/-- (C0) an exponent `w ∈ (1, 2)` whose conjugate exponent is large. -/
theorem exists_adj_exponent (m : ℕ) :
    ∃ w : ℝ, 1 < w ∧ w < 2 ∧ 2 * ((2 : ℝ) ^ (m - 1) + 2) < Real.conjExponent w := by
  set K : ℝ := 2 * ((2 : ℝ) ^ (m - 1) + 2) with hK
  have hKpos : 0 < K := by positivity
  have hK1 : 4 ≤ K := by
    have : (1:ℝ) ≤ 2 ^ (m - 1) := one_le_pow₀ (by norm_num)
    rw [hK]; linarith
  refine ⟨1 + 1 / (K + 1), ?_, ?_, ?_⟩
  · have : 0 < 1 / (K + 1) := by positivity
    linarith
  · have : 1 / (K + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  · have h : Real.conjExponent (1 + 1 / (K + 1)) = K + 2 := by
      rw [Real.conjExponent]
      field_simp
      ring
    rw [h]; linarith

/-- (C10b) the proposal is admissible and at least as long as `N`. -/
theorem proposal_admissible (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) (C₀ : ℝ)
    (h8 : 8 * (Paper.bStar b : ℝ) ≤ C₀) (A J I : Finset ℤ) (hJ : J ∈ dyadicGrid A)
    (hmid : InMiddleHalf J I) (x : ℤ) (hx : x ∈ I) (N : ℕ) (hN : Paper.Admissible b C₀ I x N) :
    N ≤ Paper.maxLen b J x ∧ Paper.Admissible b C₀ J x (Paper.maxLen b J x) := by
  have _ := hJ
  obtain ⟨l, k, hJeq, hI⟩ := hmid
  obtain ⟨hN0, -, hNI, hcard⟩ := hN
  set T : ℕ := 2 ^ k with hT
  set c : ℕ := T / 4 with hc
  have hTpos : 0 < T := by positivity
  have hJcard : J.card = T := by
    rw [hJeq, Int.card_Icc]
    have : l + 2 ^ k - 1 + 1 - l = (T : ℤ) := by rw [hT]; push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcZ : ((2 : ℤ) ^ k / 4) = (c : ℤ) := by
    rw [hc, hT]; push_cast; rfl
  have hTZ : ((2 : ℤ) ^ k) = (T : ℤ) := by rw [hT]; push_cast; rfl
  have hI' : ∀ y ∈ I, l + c ≤ y ∧ y ≤ l + T - 1 - c := by
    intro y hy
    have := hI y hy
    rw [hcZ, hTZ] at this
    exact this
  have hmemJ : ∀ y, y ∈ J ↔ l ≤ y ∧ y ≤ l + T - 1 := by
    intro y
    rw [hJeq, Finset.mem_Icc, hTZ]
  have hIJ : ∀ y ∈ I, y ∈ J := by
    intro y hy
    have := hI' y hy
    rw [hmemJ]; omega
  have hxJ : x ∈ J := hIJ x hx
  have hi0 : Fin m := ⟨0, hm⟩
  -- b* ≥ 1
  have hbs : ∀ i, (b i).natAbs ≤ Paper.bStar b := fun i =>
    Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i)
  have hbs1 : 1 ≤ Paper.bStar b := by
    have := hbs hi0
    have : 0 < (b hi0).natAbs := Int.natAbs_pos.2 (hb0 hi0)
    omega
  set bs : ℕ := Paper.bStar b with hbsdef
  -- N < T
  have hNT : N ≤ T := by
    have h1 := hNI hi0
    have h2 := hIJ _ h1
    have h3 := (hbs hi0)
    rw [hmemJ] at h2 hxJ
    have h4 : (N : ℤ) ≤ |b hi0 * N| := by
      rw [abs_mul]
      have : (1 : ℤ) ≤ |b hi0| := Int.one_le_abs (hb0 hi0)
      have hN' : (0:ℤ) ≤ N := by positivity
      rw [Nat.abs_cast]
      nlinarith
    rcases abs_cases (b hi0 * N) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hP : ∀ n : ℕ, (∀ i, x + b i * n ∈ I) → ∀ i, x + b i * n ∈ J := fun n h i => hIJ _ (h i)
  have hmax1 : N ≤ Paper.maxLen b J x := by
    unfold Paper.maxLen
    rw [hJcard]
    exact Nat.le_findGreatest hNT (fun i => hIJ _ (hNI i))
  have hspec : ∀ i, x + b i * (Paper.maxLen b J x : ℕ) ∈ J := by
    have := Nat.findGreatest_spec (P := fun n : ℕ => ∀ i, x + b i * n ∈ J) (m := N)
      (n := J.card) (by rw [hJcard]; exact hNT) (fun i => hIJ _ (hNI i))
    exact this
  refine ⟨hmax1, by omega, hxJ, hspec, ?_⟩
  rw [hJcard]
  -- main counting
  by_cases hsmall : T < 8 * bs
  · have : (T : ℝ) ≤ 8 * bs := by exact_mod_cast hsmall.le
    have h1 : (1 : ℝ) ≤ (Paper.maxLen b J x : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Paper.maxLen b J x)
    have : (0:ℝ) ≤ C₀ := le_trans (by positivity) h8
    nlinarith
  · push Not at hsmall
    set n0 : ℕ := c / bs with hn0
    have hbsc : 8 * bs ≤ T := hsmall
    have hcge : 2 * bs ≤ c := by rw [hc]; omega
    have hn0bs : n0 * bs ≤ c := Nat.div_mul_le_self c bs
    have hn01 : 1 ≤ n0 := by
      rw [hn0]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hn0T : n0 ≤ T := by
      calc n0 ≤ n0 * bs := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ c := hn0bs
        _ ≤ T := by omega
    have hn0P : ∀ i, x + b i * (n0 : ℕ) ∈ J := by
      intro i
      have hxx := hI' x hx
      have hb' : |b i * (n0 : ℤ)| ≤ (c : ℤ) := by
        rw [abs_mul, Nat.abs_cast]
        have : |b i| ≤ (bs : ℤ) := by
          have := hbs i
          rw [Int.abs_eq_natAbs]; exact_mod_cast this
        calc |b i| * (n0 : ℤ) ≤ (bs : ℤ) * n0 := by
              exact mul_le_mul_of_nonneg_right this (by positivity)
          _ = ((n0 * bs : ℕ) : ℤ) := by push_cast; ring
          _ ≤ c := by exact_mod_cast hn0bs
      rw [hmemJ]
      rw [abs_le] at hb'
      omega
    have hn0le : n0 ≤ Paper.maxLen b J x := by
      unfold Paper.maxLen
      rw [hJcard]
      exact Nat.le_findGreatest hn0T hn0P
    have hTle : T ≤ 4 * c + 3 := by rw [hc]; omega
    have hnat : T ≤ 8 * bs * Paper.maxLen b J x := by
      have h1 : c < n0 * bs + bs := by
        have := Nat.lt_div_mul_add (a := c) (b := bs) (by omega)
        -- c < c / bs * bs + bs
        simpa [hn0] using this
      have h2 : bs ≤ n0 * bs := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : n0 * bs ≤ Paper.maxLen b J x * bs := Nat.mul_le_mul_right _ hn0le
      nlinarith
    have : (T : ℝ) ≤ 8 * bs * Paper.maxLen b J x := by exact_mod_cast hnat
    have hml : (0:ℝ) ≤ Paper.maxLen b J x := by positivity
    calc (T : ℝ) ≤ 8 * bs * Paper.maxLen b J x := this
      _ ≤ C₀ * Paper.maxLen b J x := mul_le_mul_of_nonneg_right h8 hml

namespace OneIncDyadic

theorem exists_Icc_of_mem_dyadicGrid {A J : Finset ℤ} (hJ : J ∈ dyadicGrid A) :
    ∃ (l : ℤ) (t : ℕ), J = Finset.Icc l (l + 2 ^ t - 1) := by
  obtain ⟨-, s, K, k, j, -, -, -, rfl⟩ := Subdivision.mem_dyadicGrid.1 hJ
  exact ⟨s + j * 2 ^ k, k, by congr 1; ring⟩

private theorem sum_image_le {ι : Type} (s : Finset ι) (g : ι → Finset ℤ)
    (f : Finset ℤ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.image g, f x ≤ ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases h : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem h]
      linarith [hf (g a), Finset.sum_nonneg (fun i (_ : i ∈ s) => hf (g i))]
    · rw [Finset.sum_insert h]; linarith

end OneIncDyadic

open Classical in
/-- (C10c) the two boundary chains have total size at most `4|B|`. -/
theorem chains_card (A B : Finset ℤ) (hB : B ∈ dyadicGrid A) :
    ∑ J ∈ (dyadicGrid A).filter (fun J => J ⊆ B ∧ OnChain B J), (J.card : ℝ) ≤ 4 * B.card := by
  obtain ⟨lo, r, hBeq⟩ := OneIncDyadic.exists_Icc_of_mem_dyadicGrid hB
  have hcard : ∀ (l : ℤ) (t : ℕ), (Finset.Icc l (l + 2 ^ t - 1)).card = 2 ^ t := by
    intro l t
    rw [Int.card_Icc]
    have : l + 2 ^ t - 1 + 1 - l = ((2 ^ t : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  let g : ℕ × Bool → Finset ℤ := fun p =>
    if p.2 then Finset.Icc lo (lo + 2 ^ p.1 - 1)
    else Finset.Icc (lo + 2 ^ r - 2 ^ p.1) (lo + 2 ^ r - 1)
  have hsub : (dyadicGrid A).filter (fun J => J ⊆ B ∧ OnChain B J) ⊆
      ((Finset.range (r + 1)) ×ˢ (Finset.univ : Finset Bool)).image g := by
    intro J hJ
    rw [Finset.mem_filter] at hJ
    obtain ⟨hJg, hJB, lo', hi', hBe, hc⟩ := hJ
    obtain ⟨j0, t, rfl⟩ := OneIncDyadic.exists_Icc_of_mem_dyadicGrid hJg
    have hr1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have ht1 : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have hj0 : j0 ∈ Finset.Icc j0 (j0 + 2 ^ t - 1) := by simp only [Finset.mem_Icc]; omega
    have hj1 : j0 + 2 ^ t - 1 ∈ Finset.Icc j0 (j0 + 2 ^ t - 1) := by
      simp only [Finset.mem_Icc]; omega
    have e0 := hJB hj0
    have e1 := hJB hj1
    rw [hBeq, Finset.mem_Icc] at e0 e1
    have hlo : lo ∈ B := by rw [hBeq, Finset.mem_Icc]; omega
    have hhi : lo + 2 ^ r - 1 ∈ B := by rw [hBeq, Finset.mem_Icc]; omega
    rw [hBe, Finset.mem_Icc] at hlo hhi
    have hlo' : lo' ∈ B := by rw [hBe, Finset.mem_Icc]; omega
    have hhi' : hi' ∈ B := by rw [hBe, Finset.mem_Icc]; omega
    rw [hBeq, Finset.mem_Icc] at hlo' hhi'
    have htr : t ≤ r := by
      by_contra h
      have : (2 : ℤ) ^ r < 2 ^ t := pow_lt_pow_right₀ (by norm_num) (by omega)
      omega
    rw [Finset.mem_image]
    rcases hc with h | h
    · rw [Finset.mem_Icc] at h
      refine ⟨(t, true), by simp; omega, ?_⟩
      have : j0 = lo := by omega
      simp [g, this]
    · rw [Finset.mem_Icc] at h
      refine ⟨(t, false), by simp; omega, ?_⟩
      have : j0 = lo + 2 ^ r - 2 ^ t := by omega
      simp only [g, Bool.false_eq_true, ite_false, this]
      congr 1; ring
  calc ∑ J ∈ (dyadicGrid A).filter (fun J => J ⊆ B ∧ OnChain B J), (J.card : ℝ)
      ≤ ∑ J ∈ ((Finset.range (r + 1)) ×ˢ (Finset.univ : Finset Bool)).image g, (J.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ (Finset.range (r + 1)) ×ˢ (Finset.univ : Finset Bool), ((g p).card : ℝ) :=
        OneIncDyadic.sum_image_le _ g (fun J => (J.card : ℝ)) (fun _ => by positivity)
    _ = ∑ t ∈ Finset.range (r + 1), (2 * (2 : ℝ) ^ t) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_bool]
        have h2 : (Finset.Icc (lo + 2 ^ r - 2 ^ t) (lo + 2 ^ r - 1)).card = 2 ^ t := by
          rw [Int.card_Icc]
          have : lo + 2 ^ r - 1 + 1 - (lo + 2 ^ r - 2 ^ t) = ((2 ^ t : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        simp only [g, ite_true, Bool.false_eq_true, ite_false, hcard, h2]
        push_cast; ring
    _ ≤ 4 * B.card := by
        have hg : ∀ n : ℕ, ∑ t ∈ Finset.range n, (2 : ℝ) ^ t = 2 ^ n - 1 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
        rw [← Finset.mul_sum, hg, hBeq, hcard]
        push_cast
        have : (0:ℝ) < 2 ^ r := by positivity
        have h3 : (2:ℝ) ^ (r + 1) = 2 * 2 ^ r := by ring
        rw [h3]; nlinarith

namespace OneIncDyadic

theorem pathSum_anti (A : Finset ℤ) (L : List Paper.Entry) (hw : ∀ a ∈ L, 0 < a.weight)
    {I I' : Finset ℤ} (h : I ⊆ I') : pathSum A L I' ≤ pathSum A L I := by
  classical
  unfold pathSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun J _ _ => Subdivision.density_nonneg L hw)
  intro J hJ
  rw [Finset.mem_filter] at hJ ⊢
  exact ⟨hJ.1, lt_of_le_of_lt h hJ.2⟩

end OneIncDyadic

/-- (C11a) the lower subdivision host lies strictly inside an upper old host of a different
subdivision index (monotonicity of `t_I`). -/
theorem subdivisionHost_sub_of_index_ne (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ)
    (hA : Paper.IsDyadicRoot A) (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A)
    (M : ℕ) (a a' : Paper.Entry) (ha : a ∈ L) (ha' : a' ∈ L) (hh : a.host ⊆ a'.host)
    (hne : ⌊(M : ℝ) * pathSum A L a.host⌋ ≠ ⌊(M : ℝ) * pathSum A L a'.host⌋) :
    subdivisionHost A L M a ⊂ a'.host := by
  have hw : ∀ a ∈ L, 0 < a.weight := fun a ha => (hL a ha).2.2.2
  obtain ⟨hBg, hsub, -, hfl, -⟩ := subdivisionHost_spec b C₀ A hA L hL M a ha
  set B := subdivisionHost A L M a with hBdef
  have hg' : a'.host ∈ dyadicGrid A := by
    obtain ⟨-, hd, -, -⟩ := hL a' ha'
    exact Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn hd, hd⟩
  have hpos : 0 < a.host.card := by
    obtain ⟨-, hd, -, -⟩ := hL a ha
    exact Subdivision.card_pos_of_isDyadicIn hd
  have hMnn : (0 : ℝ) ≤ M := by positivity
  rcases dyadic_nested_or_disjoint A hA hBg hg' with h | h | h
  · -- B ⊆ a'.host
    refine lt_of_le_of_ne h ?_
    intro heq
    apply hne
    rw [← hfl, heq]
  · exfalso
    -- a'.host ⊆ B
    have h1 := OneIncDyadic.pathSum_anti A L hw hh
    have h2 := OneIncDyadic.pathSum_anti A L hw h
    have h3 : ⌊(M : ℝ) * pathSum A L B⌋ ≤ ⌊(M : ℝ) * pathSum A L a'.host⌋ :=
      Int.floor_le_floor (mul_le_mul_of_nonneg_left h2 hMnn)
    have h4 : ⌊(M : ℝ) * pathSum A L a'.host⌋ ≤ ⌊(M : ℝ) * pathSum A L a.host⌋ :=
      Int.floor_le_floor (mul_le_mul_of_nonneg_left h1 hMnn)
    exact hne (by omega)
  · exfalso
    have h0 : a.host = ⊥ := disjoint_self.1 (Disjoint.mono hsub hh h)
    rw [h0] at hpos; simp at hpos

theorem OneIncDyadic.result_center (b : Fin m → ℤ) (a e : Paper.Entry) (f : Paper.Fate)
    (he : e ∈ f.result b a) : e.center = a.center := by
  cases f with
  | deleted => simp [Paper.Fate.result] at he
  | kept => simp only [Paper.Fate.result, Option.mem_def, Option.some.injEq] at he; rw [← he]
  | moved J =>
    simp only [Paper.Fate.result, Option.mem_def, Option.some.injEq] at he; rw [← he]

/-- (C11b) `HostsOrdered` of an `applyFates` list from a pointwise condition on the surviving
results. -/
theorem hostsOrdered_applyFates (b : Fin m → ℤ) (L : List Paper.Entry) (fates : List Paper.Fate)
    (hlen : fates.length = L.length)
    (h : ∀ (j k : ℕ) (hj : j < k) (hk : k < L.length), L[j].center = L[k].center →
      ∀ ej ∈ (fates[j]'(hlen ▸ hj.trans hk)).result b L[j],
      ∀ ek ∈ (fates[k]'(hlen ▸ hk)).result b L[k], ej.host ⊆ ek.host) :
    Paper.HostsOrdered (Paper.applyFates b L fates) := by
  have hP : List.Pairwise (fun p q : Paper.Entry × Paper.Fate => ∀ e ∈ p.2.result b p.1,
      ∀ e' ∈ q.2.result b q.1, e.center = e'.center → e.host ⊆ e'.host) (L.zip fates) := by
    rw [List.pairwise_iff_getElem]
    intro j k hj hk hjk e he e' he' hc
    have hjL : j < L.length := by
      have := hj; simp only [List.length_zip] at this; omega
    have hkL : k < L.length := by
      have := hk; simp only [List.length_zip] at this; omega
    simp only [List.getElem_zip] at he he' hc
    rw [OneIncDyadic.result_center b _ _ _ he, OneIncDyadic.result_center b _ _ _ he'] at hc
    exact h j k hjk hkL hc e he e' he'
  have hQ := List.pairwise_filterMap.2 hP
  intro j k hj hk hc
  exact List.pairwise_iff_getElem.1 hQ j k (hj.trans hk) hk hj hc

namespace OneIncDyadic

theorem ge_of_dvd {q s u : ℕ} (hd : 2 ^ q ∣ u) (hqs : q ≤ s) (h : 2 ^ s < u + 2 ^ q) :
    2 ^ s ≤ u := by
  obtain ⟨w, rfl⟩ := hd
  have h2 : 2 ^ s = 2 ^ q * 2 ^ (s - q) := by rw [← pow_add]; congr 1; omega
  rw [h2] at h ⊢
  have : 2 ^ (s - q) < w + 1 := by
    have h' : 2 ^ q * 2 ^ (s - q) < 2 ^ q * (w + 1) := by linarith
    exact lt_of_mul_lt_mul_left h' (Nat.zero_le _)
  exact Nat.mul_le_mul_left _ (by omega)

theorem exists_level (q r u : ℕ) (hd : 2 ^ q ∣ u) (hu : 0 < u) (hle : u + 2 ^ q ≤ 2 ^ (r - 1)) :
    ∃ t, t ≤ r ∧ 2 ^ t / 4 ≤ u ∧ u + 2 ^ q + 2 ^ t / 4 ≤ 2 ^ t := by
  classical
  have hex : ∃ t, u + 2 ^ q ≤ 2 ^ t := ⟨r - 1, hle⟩
  set t := Nat.find hex with ht
  have h1 : u + 2 ^ q ≤ 2 ^ t := Nat.find_spec hex
  have h2 : t ≤ r - 1 := Nat.find_min' hex hle
  have huq : 2 ^ q ≤ u := Nat.le_of_dvd hu hd
  have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
    omega
  obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  have h3 : ¬ u + 2 ^ q ≤ 2 ^ t' := Nat.find_min hex (by omega : t' < t)
  have hqt : q ≤ t' := by
    by_contra hcon
    have : 2 ^ t' < 2 ^ q := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ t = 2 * 2 ^ t' := by rw [ht', pow_succ]; ring
    omega
  have h5 : 2 ^ t' ≤ u := ge_of_dvd hd hqt (by omega)
  have h6 : 2 ^ t = 2 * 2 ^ t' := by rw [ht', pow_succ]; ring
  refine ⟨t + 1, by omega, ?_, ?_⟩
  · have : 2 ^ (t + 1) = 4 * 2 ^ t' := by rw [pow_succ, h6]; ring
    rw [this]; omega
  · have : 2 ^ (t + 1) = 4 * 2 ^ t' := by rw [pow_succ, h6]; ring
    rw [this]; omega

private theorem left_mem {A : Finset ℤ} {s : ℤ} {K r jB t : ℕ}
    (hAs : A = Finset.Icc s (s + 2 ^ K - 1))
    (hr : r ≤ K) (hj : jB < 2 ^ (K - r)) (ht : t ≤ r) :
    Finset.Icc (s + (jB : ℤ) * 2 ^ r) (s + (jB : ℤ) * 2 ^ r + 2 ^ t - 1) ∈ dyadicGrid A := by
  have h : Paper.IsDyadicIn A
      (Finset.Icc (s + (jB : ℤ) * 2 ^ r) (s + (jB : ℤ) * 2 ^ r + 2 ^ t - 1)) := by
    refine ⟨s, K, t, jB * 2 ^ (r - t), hAs, by omega, ?_, ?_⟩
    · have : 2 ^ (K - t) = 2 ^ (K - r) * 2 ^ (r - t) := by rw [← pow_add]; congr 1; omega
      rw [this]
      exact Nat.mul_lt_mul_of_pos_right hj (by positivity)
    · have h2 : (2 : ℤ) ^ r = 2 ^ (r - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
      push_cast
      rw [h2]
      congr 1 <;> ring
  exact Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn h, h⟩

private theorem right_mem {A : Finset ℤ} {s : ℤ} {K r jB t : ℕ}
    (hAs : A = Finset.Icc s (s + 2 ^ K - 1))
    (hr : r ≤ K) (hj : jB < 2 ^ (K - r)) (ht : t ≤ r) :
    Finset.Icc (s + (jB : ℤ) * 2 ^ r + 2 ^ r - 2 ^ t) (s + (jB : ℤ) * 2 ^ r + 2 ^ r - 1) ∈
      dyadicGrid A := by
  obtain ⟨c', hc'⟩ : ∃ c', 2 ^ (r - t) = c' + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  have h : Paper.IsDyadicIn A (Finset.Icc (s + (jB : ℤ) * 2 ^ r + 2 ^ r - 2 ^ t)
      (s + (jB : ℤ) * 2 ^ r + 2 ^ r - 1)) := by
    refine ⟨s, K, t, jB * (c' + 1) + c', hAs, by omega, ?_, ?_⟩
    · have : 2 ^ (K - t) = 2 ^ (K - r) * (c' + 1) := by rw [← hc', ← pow_add]; congr 1; omega
      rw [this]
      have : (jB + 1) * (c' + 1) ≤ 2 ^ (K - r) * (c' + 1) := Nat.mul_le_mul_right _ hj
      nlinarith
    · have h2 : (2 : ℤ) ^ r = (c' + 1) * 2 ^ t := by
        have : (2 : ℤ) ^ r = 2 ^ (r - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
        rw [this]; exact_mod_cast congrArg (fun n : ℕ => (n : ℤ) * 2 ^ t) hc'
      push_cast
      have h3 : (2 : ℤ) ^ r = (c' + 1) * 2 ^ t := h2
      congr 1
      · rw [h3]; ring
      · rw [h3]; ring
  exact Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn h, h⟩

theorem setup {A B I : Finset ℤ} (hB : B ∈ dyadicGrid A) (hI : I ∈ dyadicGrid A) (hIB : I ⊆ B) :
    ∃ (lo : ℤ) (r : ℕ) (i : ℤ) (q : ℕ), B = Finset.Icc lo (lo + 2 ^ r - 1) ∧
      I = Finset.Icc i (i + 2 ^ q - 1) ∧ q ≤ r ∧ (2 : ℤ) ^ q ∣ i - lo ∧
      ∀ t ≤ r, Finset.Icc lo (lo + 2 ^ t - 1) ∈ dyadicGrid A ∧
        Finset.Icc (lo + 2 ^ r - 2 ^ t) (lo + 2 ^ r - 1) ∈ dyadicGrid A := by
  obtain ⟨-, s, K, r, jB, hAs, hr, hjB, hBe⟩ := Subdivision.mem_dyadicGrid.1 hB
  obtain ⟨-, s', K', q, jI, hAs', hq, hjI, hIe⟩ := Subdivision.mem_dyadicGrid.1 hI
  have := Subdivision.dyadic_root_eq hAs hAs'
  subst this
  have hBe' : B = Finset.Icc (s + (jB : ℤ) * 2 ^ r) (s + (jB : ℤ) * 2 ^ r + 2 ^ r - 1) := by
    rw [hBe]; congr 1; ring
  have hIe' : I = Finset.Icc (s + (jI : ℤ) * 2 ^ q) (s + (jI : ℤ) * 2 ^ q + 2 ^ q - 1) := by
    rw [hIe]; congr 1; ring
  refine ⟨s + (jB : ℤ) * 2 ^ r, r, s + (jI : ℤ) * 2 ^ q, q, hBe', hIe', ?_, ?_, ?_⟩
  · have hq1 : (1 : ℤ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    have e0 : s + (jI : ℤ) * 2 ^ q ∈ B := hIB (by rw [hIe', Finset.mem_Icc]; omega)
    have e1 : s + (jI : ℤ) * 2 ^ q + 2 ^ q - 1 ∈ B := hIB (by rw [hIe', Finset.mem_Icc]; omega)
    rw [hBe', Finset.mem_Icc] at e0 e1
    by_contra h
    have : (2 : ℤ) ^ r < 2 ^ q := pow_lt_pow_right₀ (by norm_num) (by omega)
    omega
  · have hqr : q ≤ r := by
      have hq1 : (1 : ℤ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      have e0 : s + (jI : ℤ) * 2 ^ q ∈ B := hIB (by rw [hIe', Finset.mem_Icc]; omega)
      have e1 : s + (jI : ℤ) * 2 ^ q + 2 ^ q - 1 ∈ B := hIB (by rw [hIe', Finset.mem_Icc]; omega)
      rw [hBe', Finset.mem_Icc] at e0 e1
      by_contra h
      have : (2 : ℤ) ^ r < 2 ^ q := pow_lt_pow_right₀ (by norm_num) (by omega)
      omega
    have h2 : (2 : ℤ) ^ r = 2 ^ q * 2 ^ (r - q) := by rw [← pow_add]; congr 1; omega
    exact ⟨jI - jB * 2 ^ (r - q), by rw [h2]; ring⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · exact left_mem hAs hr hjB ht
    · have := right_mem hAs hr hjB ht
      convert this using 2

theorem exists_proposal {A B I : Finset ℤ} (hB : B ∈ dyadicGrid A) (hI : I ∈ dyadicGrid A)
    (hIB : I ⊆ B) (hnot : ¬ OnChain B I) :
    ∃ J : Finset ℤ, J ∈ dyadicGrid A ∧ I ⊆ J ∧ J ⊆ B ∧ OnChain B J ∧ InMiddleHalf J I := by
  obtain ⟨lo, r, i, q, hBe, hIe, hqr, hdvd, hgrid⟩ := setup hB hI hIB
  have hlo : lo ∉ I := fun h => hnot ⟨lo, lo + 2 ^ r - 1, hBe, Or.inl h⟩
  have hhi : lo + 2 ^ r - 1 ∉ I := fun h => hnot ⟨lo, lo + 2 ^ r - 1, hBe, Or.inr h⟩
  have hq1 : (1 : ℤ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have e0 : i ∈ B := hIB (by rw [hIe, Finset.mem_Icc]; omega)
  have e1 : i + 2 ^ q - 1 ∈ B := hIB (by rw [hIe, Finset.mem_Icc]; omega)
  rw [hBe, Finset.mem_Icc] at e0 e1
  have hl : lo ∉ I := hlo
  have hlt : lo < i := by
    rcases lt_or_eq_of_le e0.1 with h | h
    · exact h
    · exfalso; apply hlo; rw [hIe, Finset.mem_Icc, h]; omega
  have hgt : i + 2 ^ q - 1 < lo + 2 ^ r - 1 := by
    rcases lt_or_eq_of_le e1.2 with h | h
    · exact h
    · exfalso; apply hhi; rw [hIe, Finset.mem_Icc, ← h]; omega
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = i - lo := ⟨(i - lo).toNat, by omega⟩
  have hu0 : 0 < u := by omega
  have hud : 2 ^ q ∣ u := by
    have : ((2 ^ q : ℕ) : ℤ) ∣ (u : ℤ) := by rw [hu]; push_cast; exact hdvd
    exact Int.natCast_dvd_natCast.1 this
  have huq : 2 ^ q ≤ u := Nat.le_of_dvd hu0 hud
  have hmid : ∀ (l : ℤ) (t : ℕ), (∀ y ∈ I, l + 2 ^ t / 4 ≤ y ∧ y ≤ l + 2 ^ t - 1 - 2 ^ t / 4) →
      InMiddleHalf (Finset.Icc l (l + 2 ^ t - 1)) I := fun l t h => ⟨l, t, rfl, h⟩
  have hIy : ∀ y ∈ I, i ≤ y ∧ y ≤ i + 2 ^ q - 1 := by
    intro y hy; rw [hIe, Finset.mem_Icc] at hy; exact hy
  by_cases hcase : u + 2 ^ q ≤ 2 ^ (r - 1)
  · obtain ⟨t, htr, h1, h2⟩ := exists_level q r u hud hu0 hcase
    have h1' : ((2 : ℤ) ^ t / 4) ≤ (u : ℤ) := by exact_mod_cast h1
    have h2' : (u : ℤ) + 2 ^ q + 2 ^ t / 4 ≤ 2 ^ t := by exact_mod_cast h2
    have h3 : (2 : ℤ) ^ t ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) htr
    refine ⟨Finset.Icc lo (lo + 2 ^ t - 1), (hgrid t htr).1, ?_, ?_, ?_, ?_⟩
    · intro y hy; have := hIy y hy; rw [Finset.mem_Icc]; omega
    · intro y hy; rw [Finset.mem_Icc] at hy; rw [hBe, Finset.mem_Icc]; omega
    · have ht1 : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
      exact ⟨lo, lo + 2 ^ r - 1, hBe, Or.inl (by rw [Finset.mem_Icc]; omega)⟩
    · refine hmid lo t fun y hy => ?_
      have := hIy y hy; omega
  · push Not at hcase
    have hr0 : 1 ≤ r := by
      by_contra h
      have : r = 0 := by omega
      subst this
      simp at hcase hgt
      omega
    have hlt2 : u + 2 ^ q < 2 ^ r := by
      have : ((u + 2 ^ q : ℕ) : ℤ) < ((2 ^ r : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    have hqr1 : q ≤ r - 1 := by
      by_contra h
      have : 2 ^ r ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hge : 2 ^ (r - 1) ≤ u := ge_of_dvd hud hqr1 hcase
    have hr2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ]; ring
    obtain ⟨v, hv⟩ : ∃ v : ℕ, v + u + 2 ^ q = 2 ^ r := ⟨2 ^ r - u - 2 ^ q, by omega⟩
    have hv0 : 0 < v := by omega
    have hvd : 2 ^ q ∣ v := by
      have h1 : 2 ^ q ∣ 2 ^ r := pow_dvd_pow 2 (by omega)
      have h2 : 2 ^ q ∣ v + (u + 2 ^ q) := by
        rw [← add_assoc, hv]; exact h1
      exact (Nat.dvd_add_left (dvd_add hud dvd_rfl)).1 h2
    have hvle : v + 2 ^ q ≤ 2 ^ (r - 1) := by omega
    obtain ⟨t, htr, h1, h2⟩ := exists_level q r v hvd hv0 hvle
    have h1' : ((2 : ℤ) ^ t / 4) ≤ (v : ℤ) := by exact_mod_cast h1
    have h2' : (v : ℤ) + 2 ^ q + 2 ^ t / 4 ≤ 2 ^ t := by exact_mod_cast h2
    have h3 : (2 : ℤ) ^ t ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) htr
    have hvZ : (v : ℤ) + u + 2 ^ q = 2 ^ r := by exact_mod_cast hv
    have ht1 : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have hJeq : Finset.Icc (lo + 2 ^ r - 2 ^ t) (lo + 2 ^ r - 1) =
        Finset.Icc (lo + 2 ^ r - 2 ^ t) (lo + 2 ^ r - 2 ^ t + 2 ^ t - 1) := by congr 1; ring
    refine ⟨Finset.Icc (lo + 2 ^ r - 2 ^ t) (lo + 2 ^ r - 1), (hgrid t htr).2, ?_, ?_, ?_, ?_⟩
    · intro y hy; have := hIy y hy; rw [Finset.mem_Icc]; omega
    · intro y hy; rw [Finset.mem_Icc] at hy; rw [hBe, Finset.mem_Icc]; omega
    · exact ⟨lo, lo + 2 ^ r - 1, hBe, Or.inr (by rw [Finset.mem_Icc]; omega)⟩
    · rw [hJeq]
      refine hmid _ t fun y hy => ?_
      have := hIy y hy; omega

end OneIncDyadic

/-- (C10a) the proposal `J` of Step 4 (the largest admissible interval on the chain) exists and
is unique. -/
theorem proposal_unique_exists (A B I : Finset ℤ) (hB : B ∈ dyadicGrid A) (hI : I ∈ dyadicGrid A)
    (hIB : I ⊆ B) (hnot : ¬ OnChain B I) :
    ∃! J : Finset ℤ, J ∈ dyadicGrid A ∧ I ⊆ J ∧ J ⊆ B ∧ OnChain B J ∧ InMiddleHalf J I ∧
      ∀ J' ∈ dyadicGrid A, I ⊆ J' → J' ⊆ B → OnChain B J' → InMiddleHalf J' I → J' ⊆ J := by
  classical
  have hAroot : Paper.IsDyadicRoot A := by
    obtain ⟨-, s, K, -, -, hAs, -⟩ := Subdivision.mem_dyadicGrid.1 hB
    exact ⟨s, K, hAs⟩
  have hIpos : I.Nonempty := Finset.card_pos.1 (Subdivision.card_pos_of_isDyadicIn
    (Subdivision.mem_dyadicGrid.1 hI).2)
  obtain ⟨J0, hJ0, hIJ0, hJ0B, hJ0c, hJ0m⟩ := OneIncDyadic.exists_proposal hB hI hIB hnot
  let p : Finset ℤ → Prop := fun J => I ⊆ J ∧ J ⊆ B ∧ OnChain B J ∧ InMiddleHalf J I
  obtain ⟨hmem, hp, hall⟩ := Subdivision.sup_spec (p := p) (inst := Classical.decPred p)
    (dyadicGrid A) J0 hJ0 ⟨hIJ0, hJ0B, hJ0c, hJ0m⟩ (by
      intro x hx y hy hpx hpy
      rcases dyadic_nested_or_disjoint A hAroot hx hy with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        obtain ⟨z, hz⟩ := hIpos
        exact Finset.disjoint_left.1 h (hpx.1 hz) (hpy.1 hz))
  obtain ⟨J, hmem, hp, hall⟩ : ∃ J, J ∈ dyadicGrid A ∧ p J ∧ ∀ x ∈ dyadicGrid A, p x → x ⊆ J :=
    ⟨_, hmem, hp, hall⟩
  refine ⟨J, ⟨hmem, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, fun J' hJ' h1 h2 h3 h4 =>
    hall J' hJ' ⟨h1, h2, h3, h4⟩⟩, ?_⟩
  rintro J2 ⟨hg2, h1, h2, h3, h4, hmax⟩
  exact Finset.Subset.antisymm (hall J2 hg2 ⟨h1, h2, h3, h4⟩)
    (hmax J hmem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)


end MultilinearJumps

end
