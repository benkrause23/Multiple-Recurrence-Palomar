module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import MultipleRecurrence.Paper.Basic

/-! # Densities, path sums and the subdivision host

Section 3 of `sources/Multilinear_Jumps_Standalone.tex` (lines 323–339): the density `α_I` of
entries assigned to a dyadic interval `I`, the path sum `t_I` of the densities of its strict
ancestors, the inequalities (pathmass), and the subdivision host `B_M(a)`.
Graph nodes `def:subdivision` and `eq:pathmass`. -/

@[expose] public section


namespace MultilinearJumps

variable {m : ℕ}

open Classical in
/-- The set of dyadic intervals of the dyadic root `A` (its dyadic grid). -/
noncomputable def dyadicGrid (A : Finset ℤ) : Finset (Finset ℤ) :=
  A.powerset.filter (Paper.IsDyadicIn A)

/-- The density `α_I = |I|⁻¹ ∑_{a : I_a = I} w_a`. -/
noncomputable def density (L : List Paper.Entry) (I : Finset ℤ) : ℝ :=
  (I.card : ℝ)⁻¹ * ((L.filter fun a ↦ decide (a.host = I)).map Paper.Entry.weight).sum

open Classical in
/-- The path sum `t_I = ∑_{I ⊊ J ⊆ A} α_J` of the densities of the strict ancestors. -/
noncomputable def pathSum (A : Finset ℤ) (L : List Paper.Entry) (I : Finset ℤ) : ℝ :=
  ∑ J ∈ (dyadicGrid A).filter (fun J ↦ I ⊂ J), density L J

namespace Subdivision

theorem mem_dyadicGrid {A I : Finset ℤ} : I ∈ dyadicGrid A ↔ I ⊆ A ∧ Paper.IsDyadicIn A I := by
  classical
  simp [dyadicGrid]

theorem card_of_isDyadicIn {A I : Finset ℤ} (h : Paper.IsDyadicIn A I) :
    ∃ k : ℕ, I.card = 2 ^ k := by
  obtain ⟨s, K, k, j, -, -, -, rfl⟩ := h
  refine ⟨k, ?_⟩
  rw [Int.card_Icc]
  have : (s + ((j : ℤ) + 1) * 2 ^ k - 1 + 1 - (s + (j : ℤ) * 2 ^ k)) = ((2 ^ k : ℕ) : ℤ) := by
    push_cast; ring
  rw [this, Int.toNat_natCast]

theorem card_pos_of_isDyadicIn {A I : Finset ℤ} (h : Paper.IsDyadicIn A I) : 0 < I.card := by
  obtain ⟨k, hk⟩ := card_of_isDyadicIn h
  rw [hk]; positivity

private theorem nested_aux (s : ℤ) (k k' j j' : ℕ) (hkk : k ≤ k') (x : ℤ)
    (hxI : x ∈ Finset.Icc (s + j * 2 ^ k) (s + (j + 1) * 2 ^ k - 1))
    (hxJ : x ∈ Finset.Icc (s + j' * 2 ^ k') (s + (j' + 1) * 2 ^ k' - 1)) :
    Finset.Icc (s + (j : ℤ) * 2 ^ k) (s + ((j : ℤ) + 1) * 2 ^ k - 1) ⊆
      Finset.Icc (s + (j' : ℤ) * 2 ^ k') (s + ((j' : ℤ) + 1) * 2 ^ k' - 1) := by
  obtain ⟨c, hc⟩ := pow_dvd_pow 2 hkk
  have hcI : (2 : ℤ) ^ k' = 2 ^ k * (c : ℤ) := by exact_mod_cast hc
  have hP : (0 : ℤ) < 2 ^ k := by positivity
  rw [hcI] at hxJ ⊢
  simp only [Finset.mem_Icc] at hxI hxJ
  have h1 : (j' : ℤ) * c < j + 1 := by
    refine lt_of_mul_lt_mul_right (a := (2 : ℤ) ^ k) ?_ hP.le
    nlinarith
  have h2 : (j : ℤ) < (j' + 1) * c := by
    refine lt_of_mul_lt_mul_right (a := (2 : ℤ) ^ k) ?_ hP.le
    nlinarith
  have h1' : (j' : ℤ) * c ≤ j := by omega
  have h2' : (j : ℤ) + 1 ≤ (j' + 1) * c := by omega
  intro y hy
  simp only [Finset.mem_Icc] at hy ⊢
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1' hP.le]
  · nlinarith [mul_le_mul_of_nonneg_right h2' hP.le]

theorem dyadic_root_eq {A : Finset ℤ} {s s' : ℤ} {K K' : ℕ}
    (h : A = Finset.Icc s (s + 2 ^ K - 1)) (h' : A = Finset.Icc s' (s' + 2 ^ K' - 1)) :
    s = s' := by
  have hK : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hK' : (1 : ℤ) ≤ 2 ^ K' := one_le_pow₀ (by norm_num)
  have e1 : s ∈ A := by rw [h]; simp only [Finset.mem_Icc]; omega
  have e2 : s' ∈ A := by rw [h']; simp only [Finset.mem_Icc]; omega
  rw [h'] at e1; rw [h] at e2
  simp only [Finset.mem_Icc] at e1 e2
  omega

theorem subset_of_isDyadicIn {A I : Finset ℤ} (h : Paper.IsDyadicIn A I) : I ⊆ A := by
  obtain ⟨s, K, k, j, rfl, hk, hj, rfl⟩ := h
  intro x hx
  simp only [Finset.mem_Icc] at hx ⊢
  have h1 : ((j : ℤ) + 1) ≤ 2 ^ (K - k) := by
    have : j + 1 ≤ 2 ^ (K - k) := hj
    exact_mod_cast this
  have h2 : (2 : ℤ) ^ K = 2 ^ (K - k) * 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℤ) ≤ 2 ^ k)
  have h4 : 0 ≤ (j : ℤ) * 2 ^ k := by positivity
  constructor <;> nlinarith

theorem sum_filter_eq {α : Type} [DecidableEq α] (S : Finset α) (g : Paper.Entry → α)
    (f : Paper.Entry → ℝ) (L : List Paper.Entry) :
    ∑ I ∈ S, ((L.filter fun a ↦ decide (g a = I)).map f).sum =
      (L.map fun a ↦ if g a ∈ S then f a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h : ∀ I, (((a :: L).filter fun b ↦ decide (g b = I)).map f).sum =
        (if g a = I then f a else 0) + ((L.filter fun b ↦ decide (g b = I)).map f).sum := by
      intro I
      by_cases h : g a = I <;> simp [h]
    simp only [h, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, List.map_cons, List.sum_cons]

theorem list_sum_le {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem density_mul_card {A I : Finset ℤ} (hI : I ∈ dyadicGrid A) (L : List Paper.Entry) :
    density L I * I.card =
      ((L.filter fun a ↦ decide (a.host = I)).map Paper.Entry.weight).sum := by
  have := card_pos_of_isDyadicIn (mem_dyadicGrid.1 hI).2
  have h : (I.card : ℝ) ≠ 0 := by positivity
  unfold density
  field_simp

theorem weight_sum_nonneg (L : List Paper.Entry) (hw : ∀ a ∈ L, 0 < a.weight)
    (p : Paper.Entry → Bool) :
    0 ≤ ((L.filter p).map Paper.Entry.weight).sum := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact (hw a (List.mem_of_mem_filter ha)).le

theorem density_nonneg {I : Finset ℤ} (L : List Paper.Entry) (hw : ∀ a ∈ L, 0 < a.weight) :
    0 ≤ density L I :=
  mul_nonneg (by positivity) (weight_sum_nonneg L hw _)

theorem density_mul_card_nonneg {A I : Finset ℤ} (hI : I ∈ dyadicGrid A) (L : List Paper.Entry)
    (hw : ∀ a ∈ L, 0 < a.weight) : 0 ≤ density L I * I.card := by
  rw [density_mul_card hI]; exact weight_sum_nonneg L hw _

theorem root_mem_dyadicGrid {A : Finset ℤ} (hA : Paper.IsDyadicRoot A) : A ∈ dyadicGrid A := by
  obtain ⟨s, K, hAs⟩ := hA
  refine mem_dyadicGrid.2 ⟨subset_rfl, s, K, K, 0, hAs, le_rfl, by simp, ?_⟩
  rw [hAs]; simp

theorem sup_spec {p : Finset ℤ → Prop} {inst : DecidablePred p} (G : Finset (Finset ℤ))
    (h0 : Finset ℤ) (h0G : h0 ∈ G) (hp0 : p h0)
    (hchain : ∀ x ∈ G, ∀ y ∈ G, p x → p y → x ⊆ y ∨ y ⊆ x) :
    (G.filter p).sup id ∈ G ∧ p ((G.filter p).sup id) ∧ ∀ x ∈ G, p x → x ⊆ (G.filter p).sup id := by
  have hne : (G.filter p).Nonempty := ⟨h0, Finset.mem_filter.2 ⟨h0G, hp0⟩⟩
  obtain ⟨M, hM, hmax⟩ := (G.filter p).exists_max_image Finset.card hne
  have hall : ∀ x ∈ G.filter p, x ⊆ M := by
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    have hM' := Finset.mem_filter.1 hM
    rcases hchain x hx'.1 M hM'.1 hx'.2 hM'.2 with h | h
    · exact h
    · have := Finset.eq_of_subset_of_card_le h (hmax x hx)
      rw [this]
  have hsup : (G.filter p).sup id = M :=
    le_antisymm (Finset.sup_le fun x hx => hall x hx) (Finset.le_sup (f := id) hM)
  rw [hsup]
  have hM' := Finset.mem_filter.1 hM
  exact ⟨hM'.1, hM'.2, fun x hx hpx => hall x (Finset.mem_filter.2 ⟨hx, hpx⟩)⟩

end Subdivision

theorem dyadic_nested_or_disjoint (A : Finset ℤ) (hA : Paper.IsDyadicRoot A) {I J : Finset ℤ}
    (hI : I ∈ dyadicGrid A) (hJ : J ∈ dyadicGrid A) : I ⊆ J ∨ J ⊆ I ∨ Disjoint I J := by
  have _ := hA
  obtain ⟨-, s, K, k, j, hAs, hk, hj, rfl⟩ := Subdivision.mem_dyadicGrid.1 hI
  obtain ⟨-, s', K', k', j', hAs', hk', hj', rfl⟩ := Subdivision.mem_dyadicGrid.1 hJ
  have := Subdivision.dyadic_root_eq hAs hAs'
  subst this
  by_cases hd : Disjoint (Finset.Icc (s + (j : ℤ) * 2 ^ k) (s + ((j : ℤ) + 1) * 2 ^ k - 1))
      (Finset.Icc (s + (j' : ℤ) * 2 ^ k') (s + ((j' : ℤ) + 1) * 2 ^ k' - 1))
  · exact Or.inr (Or.inr hd)
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨x, hx1, hx2⟩ := hd
    rcases le_total k k' with h | h
    · exact Or.inl (Subdivision.nested_aux s k k' j j' h x hx1 hx2)
    · exact Or.inr (Or.inl (Subdivision.nested_aux s k' k j' j h x hx2 hx1))

theorem pathmass_left (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ) (hA : Paper.IsDyadicRoot A)
    (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A) (hsite : Paper.SiteCondition A L)
    (J : Finset ℤ) (hJ : J ∈ dyadicGrid A) :
    ∑ I ∈ (dyadicGrid A).filter (· ⊆ J), density L I * I.card ≤ J.card := by
  have _ := hA
  have hJA : J ⊆ A := (Subdivision.mem_dyadicGrid.1 hJ).1
  set S := (dyadicGrid A).filter (· ⊆ J) with hS
  have e1 : ∑ I ∈ S, density L I * I.card =
      ∑ I ∈ S, ((L.filter fun a ↦ decide (a.host = I)).map Paper.Entry.weight).sum :=
    Finset.sum_congr rfl fun I hI => Subdivision.density_mul_card (Finset.mem_filter.1 hI).1 L
  have e2 := Subdivision.sum_filter_eq J Paper.Entry.center Paper.Entry.weight L
  have e3 : ∑ x ∈ J, ((L.filter fun a ↦ decide (a.center = x)).map Paper.Entry.weight).sum ≤
      J.card := by
    calc _ ≤ ∑ x ∈ J, (1 : ℝ) := Finset.sum_le_sum fun x hx => hsite x (hJA hx)
      _ = J.card := by simp
  rw [e1, Subdivision.sum_filter_eq S Paper.Entry.host Paper.Entry.weight L]
  calc (L.map fun a ↦ if a.host ∈ S then a.weight else 0).sum
      ≤ (L.map fun a ↦ if a.center ∈ J then a.weight else 0).sum := by
        refine Subdivision.list_sum_le _ _ _ fun a ha => ?_
        obtain ⟨hc, hd, hadm, hw⟩ := hL a ha
        by_cases hh : a.host ∈ S
        · have hsub : a.host ⊆ J := (Finset.mem_filter.1 hh).2
          have : a.center ∈ J := hsub hadm.2.1
          simp [hh, this]
        · simp only [hh, ↓reduceIte]
          split_ifs
          · exact hw.le
          · exact le_rfl
    _ = _ := e2.symm
    _ ≤ J.card := e3

theorem pathmass_right (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ) (hA : Paper.IsDyadicRoot A)
    (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A) (hsite : Paper.SiteCondition A L) :
    ∑ I ∈ dyadicGrid A, pathSum A L I * density L I * I.card =
        ∑ J ∈ dyadicGrid A, density L J *
          ∑ I ∈ (dyadicGrid A).filter (· ⊂ J), density L I * I.card ∧
      ∑ J ∈ dyadicGrid A, density L J *
          ∑ I ∈ (dyadicGrid A).filter (· ⊂ J), density L I * I.card ≤ A.card := by
  classical
  have hw : ∀ a ∈ L, 0 < a.weight := fun a ha => (hL a ha).2.2.2
  refine ⟨?_, ?_⟩
  · simp only [pathSum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => ?_
    by_cases h : I ⊂ J
    · simp [h]; ring
    · simp [h]
  · have hnn : ∀ J ∈ dyadicGrid A, 0 ≤ density L J := fun J _ =>
      Subdivision.density_nonneg L hw
    have hinner : ∀ J ∈ dyadicGrid A,
        ∑ I ∈ (dyadicGrid A).filter (· ⊂ J), density L I * I.card ≤ J.card := by
      intro J hJ
      refine le_trans ?_ (pathmass_left b C₀ A hA L hL hsite J hJ)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun I hI _ =>
        Subdivision.density_mul_card_nonneg (Finset.mem_filter.1 hI).1 L hw
      intro I hI
      have := Finset.mem_filter.1 hI
      exact Finset.mem_filter.2 ⟨this.1, this.2.subset⟩
    have hAg := Subdivision.root_mem_dyadicGrid hA
    calc ∑ J ∈ dyadicGrid A, density L J *
          ∑ I ∈ (dyadicGrid A).filter (· ⊂ J), density L I * I.card
        ≤ ∑ J ∈ dyadicGrid A, density L J * J.card :=
          Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (hinner J hJ) (hnn J hJ)
      _ = ∑ I ∈ (dyadicGrid A).filter (· ⊆ A), density L I * I.card := by
          rw [Finset.filter_true_of_mem fun I hI => (Subdivision.mem_dyadicGrid.1 hI).1]
      _ ≤ A.card := pathmass_left b C₀ A hA L hL hsite A hAg

open Classical in
/-- The subdivision host `B_M(a)`: the largest occupied ancestor `B` of `I_a` with
`⌊M t_B⌋ = ⌊M t_{I_a}⌋`, defined as the union of the qualifying ancestors (they form a chain). -/
noncomputable def subdivisionHost (A : Finset ℤ) (L : List Paper.Entry) (M : ℕ)
    (a : Paper.Entry) : Finset ℤ :=
  ((dyadicGrid A).filter fun B ↦ a.host ⊆ B ∧ B ∈ Paper.occupiedHosts L ∧
    ⌊(M : ℝ) * pathSum A L B⌋ = ⌊(M : ℝ) * pathSum A L a.host⌋).sup id

theorem subdivisionHost_spec (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ) (hA : Paper.IsDyadicRoot A)
    (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A) (M : ℕ) (a : Paper.Entry)
    (ha : a ∈ L) :
    let B := subdivisionHost A L M a
    B ∈ dyadicGrid A ∧ a.host ⊆ B ∧ B ∈ Paper.occupiedHosts L ∧
      ⌊(M : ℝ) * pathSum A L B⌋ = ⌊(M : ℝ) * pathSum A L a.host⌋ ∧
      ∀ B' ∈ dyadicGrid A, a.host ⊆ B' → B' ∈ Paper.occupiedHosts L →
        ⌊(M : ℝ) * pathSum A L B'⌋ = ⌊(M : ℝ) * pathSum A L a.host⌋ → B' ⊆ B := by
  obtain ⟨hc, hd, hadm, hw⟩ := hL a ha
  have hhost : a.host ∈ dyadicGrid A :=
    Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn hd, hd⟩
  have hpos := Subdivision.card_pos_of_isDyadicIn hd
  have hocc : a.host ∈ Paper.occupiedHosts L :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)
  have hchain : ∀ x ∈ dyadicGrid A, ∀ y ∈ dyadicGrid A,
      (a.host ⊆ x ∧ x ∈ Paper.occupiedHosts L ∧
        ⌊(M : ℝ) * pathSum A L x⌋ = ⌊(M : ℝ) * pathSum A L a.host⌋) →
      (a.host ⊆ y ∧ y ∈ Paper.occupiedHosts L ∧
        ⌊(M : ℝ) * pathSum A L y⌋ = ⌊(M : ℝ) * pathSum A L a.host⌋) → x ⊆ y ∨ y ⊆ x := by
    intro x hx y hy hpx hpy
    rcases dyadic_nested_or_disjoint A hA hx hy with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have h0 : a.host = ⊥ := disjoint_self.1 (Disjoint.mono hpx.1 hpy.1 h)
      rw [h0] at hpos
      simp at hpos
  obtain ⟨h1, h2, h5⟩ := Subdivision.sup_spec
    (p := fun B => a.host ⊆ B ∧ B ∈ Paper.occupiedHosts L ∧
      ⌊(M : ℝ) * pathSum A L B⌋ = ⌊(M : ℝ) * pathSum A L a.host⌋)
    (dyadicGrid A) a.host hhost ⟨subset_rfl, hocc, rfl⟩ hchain
  intro B
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, fun B' hB' h3 h4 h6 => h5 B' hB' ⟨h3, h4, h6⟩⟩

end MultilinearJumps

end
