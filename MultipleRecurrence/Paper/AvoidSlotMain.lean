module

public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidGlue
public import MultipleRecurrence.Paper.AvoidSlotLeaf
public import MultipleRecurrence.Paper.AvoidSlotPath
public import MultipleRecurrence.Paper.AvoidSlotSum

/-! # Lemma `avoid`, one slot: the one-slot estimate `oneSlot_main` (A2d)

For a single slot `i`, the marked mass is bounded by `∑_l ∑_{a eligible for l}` of the normalized
progression mean of `U_l`. The mean on a progression through `x_a` of length `L_a` is at most
`(2C₀ + 2b_* + 1)` times `𝓜U_l(y)` for every `y` in the host `I_a` (A2a). Grouping the entries by
host and using the path estimate (`AvoidSlot.path_bound`) bounds the sum by
`(⌈C₀⌉ + 1)(M⁻¹ + h) ∑_{y ∈ A} 𝓜U_l(y)`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidSlot

theorem sum_fin_getElem {α : Type} (L : List α) (f : α → ℝ) :
    ∑ a : Fin L.length, f L[a] = (L.map f).sum :=
  Fin.sum_univ_fun_getElem L f

theorem fiber_bound {ι κ : Type} [Fintype ι] [DecidableEq κ] (E : Finset κ) (P : ι → Prop)
    [DecidablePred P] (host : ι → κ) (w : ι → ℝ) (g : κ → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hg : ∀ I, 0 ≤ g I) (hmaps : ∀ a, P a → host a ∈ E) :
    ∑ a, (if P a then w a * g (host a) else 0) ≤
      ∑ I ∈ E, (∑ a, (if host a = I then w a else 0)) * g I := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have : ∑ I ∈ E, (if host a = I then w a else 0) * g I =
      if host a ∈ E then w a * g (host a) else 0 := by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
  rw [this]
  by_cases hP : P a
  · simp only [hP, hmaps a hP, ↓reduceIte, le_refl]
  · simp only [hP, ↓reduceIte]
    split_ifs
    · exact mul_nonneg (hw a) (hg _)
    · exact le_rfl

theorem sum_fin_host (L : List Paper.Entry) (I : Finset ℤ) :
    ∑ a : Fin L.length, (if L[a].host = I then L[a].weight else 0) =
      ((L.filter fun a => decide (a.host = I)).map Paper.Entry.weight).sum := by
  rw [sum_fin_getElem L (fun a => if a.host = I then a.weight else 0), AvoidTrunc.list_sum_filter]
  simp

theorem grouped_bound (b : Fin m → ℤ) (C₀ : ℝ) (A : Finset ℤ) (hA : Paper.IsDyadicRoot A)
    (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ A) (M : ℕ) (hM : 1 ≤ M) (h : ℝ)
    (hh0 : 0 ≤ h) (hh : ∀ I ∈ Paper.occupiedHosts L, density L I ≤ h) (cc : ℕ) (hcc : C₀ ≤ cc)
    (l : ℕ) (f : ℤ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ a : Fin L.length, (if Nat.log 2 L[a].len ≤ l ∧
        l ≤ Nat.log 2 (subdivisionHost A L M L[a]).card then
      L[a].weight * ((L[a].host.card : ℝ)⁻¹ * ∑ y ∈ L[a].host, f y) else 0) ≤
      ((cc : ℝ) + 1) * ((M : ℝ)⁻¹ + h) * ∑ y ∈ A, f y := by
  classical
  have hw : ∀ a ∈ L, 0 < a.weight := fun a ha => (hL a ha).2.2.2
  set E := eligHosts A L M l with hE
  set g : Finset ℤ → ℝ := fun I => (I.card : ℝ)⁻¹ * ∑ y ∈ I, f y with hg
  have hg0 : ∀ I, 0 ≤ g I := fun I =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun y _ => hf y)
  have hEmem : ∀ I ∈ E, I ∈ dyadicGrid A ∧ I ∈ Paper.occupiedHosts L := by
    intro I hI
    simp only [hE, eligHosts, Finset.mem_filter] at hI
    obtain ⟨hocc, a, haL, rfl, -⟩ := hI
    exact ⟨Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn (hL a haL).2.1,
      (hL a haL).2.1⟩, hocc⟩
  -- Step A
  have hA1 : ∑ a : Fin L.length, (if Nat.log 2 L[a].len ≤ l ∧
        l ≤ Nat.log 2 (subdivisionHost A L M L[a]).card then
      L[a].weight * g L[a].host else 0) ≤
      ∑ I ∈ E, (∑ a : Fin L.length, (if L[a].host = I then L[a].weight else 0)) * g I := by
    refine fiber_bound E _ (fun a : Fin L.length => L[a].host) (fun a => L[a].weight) g
      (fun a => (hw _ (List.getElem_mem a.isLt)).le) hg0 ?_
    intro a ha
    simp only [hE, eligHosts, Finset.mem_filter]
    exact ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨L[a], List.getElem_mem a.isLt, rfl⟩),
      L[a], List.getElem_mem a.isLt, rfl, ha⟩
  have hB : ∀ I ∈ E, (∑ a : Fin L.length, (if L[a].host = I then L[a].weight else 0)) * g I =
      density L I * ∑ y ∈ I, f y := by
    intro I hI
    obtain ⟨hIg, -⟩ := hEmem I hI
    rw [sum_fin_host, ← Subdivision.density_mul_card hIg L]
    have hpos : (0 : ℝ) < I.card := by
      exact_mod_cast Subdivision.card_pos_of_isDyadicIn (Subdivision.mem_dyadicGrid.1 hIg).2
    simp only [hg]
    field_simp
  rw [Finset.sum_congr rfl hB] at hA1
  have hC : ∑ I ∈ E, density L I * ∑ y ∈ I, f y =
      ∑ y ∈ A, f y * ∑ I ∈ E.filter (fun I => y ∈ I), density L I := by
    have h1 : ∀ I ∈ E, ∑ y ∈ I, f y = ∑ y ∈ A, if y ∈ I then f y else 0 := by
      intro I hI
      obtain ⟨hIg, -⟩ := hEmem I hI
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Subdivision.mem_dyadicGrid.1 hIg).1]
    rw [Finset.sum_congr rfl fun I hI => by rw [h1 I hI]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> ring
  have hD : ∑ y ∈ A, f y * ∑ I ∈ E.filter (fun I => y ∈ I), density L I ≤
      ((cc : ℝ) + 1) * ((M : ℝ)⁻¹ + h) * ∑ y ∈ A, f y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := path_bound b C₀ A hA L hL M hM h hh0 hh cc hcc l y
    calc f y * ∑ I ∈ E.filter (fun I => y ∈ I), density L I
        ≤ f y * (((cc : ℝ) + 1) * ((M : ℝ)⁻¹ + h)) :=
          mul_le_mul_of_nonneg_left this (hf y)
      _ = _ := by ring
  have hfin := hA1.trans (hC.le.trans hD)
  simpa only [hg] using hfin

theorem abs_sub_le_card_of_isDyadicIn {A I : Finset ℤ} (hI : Paper.IsDyadicIn A I) {x y : ℤ}
    (hx : x ∈ I) (hy : y ∈ I) : |y - x| ≤ (I.card : ℤ) := by
  obtain ⟨s, K, k, j, -, -, -, rfl⟩ := hI
  rw [Finset.mem_Icc] at hx hy
  rw [Int.card_Icc]
  have h0 : 0 ≤ (s + ((j : ℤ) + 1) * 2 ^ k - 1 + 1 - (s + (j : ℤ) * 2 ^ k)) := by linarith
  rw [Int.toNat_of_nonneg h0, abs_le]
  constructor <;> linarith

variable (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ)

theorem card_A : (X.A.card : ℤ) = 2 ^ X.e := by
  have : (1 : ℤ) ≤ 2 ^ X.e := one_le_pow₀ (by norm_num)
  simp only [AvoidCtx.A, Int.card_Icc]
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem abs_b_le (i : Fin m) : |b i| ≤ (Paper.bStar b : ℤ) := by
  have h1 : (b i).natAbs ≤ Paper.bStar b :=
    Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1

theorem sample_mem_plus (M : ℕ) (Lsel : Fin X.L.length → ℕ)
    (hLsel : ∀ a, Lsel a ≤ (subdivisionHost X.A X.L M X.L[a]).card) (a : Fin X.L.length)
    (i : Fin m) (n : ℕ) (hn : n ∈ Finset.Icc 1 (Lsel a)) :
    X.L[a].center + b i * n ∈ plusInterval b X.s X.e := by
  have hc := (X.hL _ (X.mem_L a)).1
  have hcA : X.L[a].center ∈ Finset.Icc X.s (X.s + 2 ^ X.e - 1) := hc
  rw [Finset.mem_Icc] at hcA
  have hn' : (n : ℤ) ≤ 2 ^ X.e := by
    have h1 : n ≤ Lsel a := (Finset.mem_Icc.1 hn).2
    have h2 := (hLsel a).trans (X.host_card_le M a)
    have h3 : (n : ℤ) ≤ (X.A.card : ℤ) := by exact_mod_cast h1.trans h2
    rwa [card_A X] at h3
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg _
  have hb := abs_b_le (b := b) i
  have hP : (0 : ℤ) ≤ 2 ^ X.e := by positivity
  have hbn : |b i * (n : ℤ)| ≤ (Paper.bStar b : ℤ) * 2 ^ X.e := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul hb hn' hn0 (by positivity)
  have hbs0 : (0 : ℤ) ≤ (Paper.bStar b : ℤ) * 2 ^ X.e := by positivity
  rw [abs_le] at hbn
  simp only [plusInterval, Finset.mem_Icc]
  constructor <;> nlinarith

theorem Ul_eq_G (i : Fin m) (l : ℕ) (z : ℤ) (hz : z ∈ plusInterval b X.s X.e) :
    X.Ul i l z = if z ∈ X.A then X.Ul i l z else 0 := by
  split_ifs with hzA
  · rfl
  · unfold AvoidCtx.Ul
    refine Finset.sum_eq_zero fun u _ => ?_
    have := X.hsupp i u z hz hzA
    split_ifs
    · exact this
    · rfl

theorem entry_bound (hb0 : ∀ i, b i ≠ 0) (hC₀ : 1 ≤ C₀) (i : Fin m) (M : ℕ)
    (Lsel : Fin X.L.length → ℕ)
    (hLsel : ∀ a : Fin X.L.length, X.L[a].len ≤ Lsel a ∧
        Lsel a ≤ (subdivisionHost X.A X.L M X.L[a]).card)
    (a : Fin X.L.length) (l : ℕ) (y : ℤ) (hy : y ∈ X.L[a].host) :
    ((Lsel a : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (Lsel a), X.Ul i l (X.L[a].center + b i * n) ≤
      (2 * C₀ + 2 * (Paper.bStar b : ℝ) + 1) *
        (maximalFn (fun z => if z ∈ X.A then X.Ul i l z else 0) y).toReal := by
  set G : ℤ → ℝ := fun z => if z ∈ X.A then X.Ul i l z else 0 with hG
  have hGnn : ∀ z, 0 ≤ G z := fun z => by
    simp only [hG]; split_ifs
    · exact Ul_nonneg X i l z
    · exact le_rfl
  have hGsupp : ∀ z, z ∉ X.A → G z = 0 := fun z hz => by
    simp only [hG]; split_ifs; rfl
  have hGfin : (Function.support G).Finite := X.A.finite_toSet.subset fun z hz => by
    by_contra hn
    exact hz (hGsupp z (by simpa using hn))
  have hvalid := X.hL _ (X.mem_L a)
  obtain ⟨-, hdy, hadm, -⟩ := hvalid
  obtain ⟨hlen0, hcen, -, hcard⟩ := hadm
  have hL1 : 1 ≤ Lsel a := hlen0.trans_le (hLsel a).1
  have hLpos : (0 : ℝ) < Lsel a := by exact_mod_cast hL1
  have hsum : ∑ n ∈ Finset.Icc 1 (Lsel a), X.Ul i l (X.L[a].center + b i * n) =
      ∑ n ∈ Finset.Icc 1 (Lsel a), G (X.L[a].center + b i * n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact Ul_eq_G X i l _ (sample_mem_plus X M Lsel (fun a => (hLsel a).2) a i n hn)
  rw [hsum]
  have hA2a := sum_progression_le_maximal G hGfin hGnn X.L[a].center (b i) (hb0 i) (Lsel a) y
  have hdist : |y - X.L[a].center| ≤ (X.L[a].host.card : ℤ) :=
    abs_sub_le_card_of_isDyadicIn hdy hcen hy
  have hdist' : ((|y - X.L[a].center| : ℤ) : ℝ) ≤ (X.L[a].host.card : ℝ) := by exact_mod_cast hdist
  have hbi : ((|b i| : ℤ) : ℝ) ≤ (Paper.bStar b : ℝ) := by exact_mod_cast abs_b_le (b := b) i
  have hlenL : (X.L[a].len : ℝ) ≤ Lsel a := by exact_mod_cast (hLsel a).1
  have hcardL : (X.L[a].host.card : ℝ) ≤ C₀ * Lsel a :=
    hcard.trans (mul_le_mul_of_nonneg_left hlenL (by linarith))
  have hL1' : (1 : ℝ) ≤ Lsel a := by exact_mod_cast hL1
  have hcoef : ((2 * |y - X.L[a].center| + 2 * |b i| * (Lsel a : ℤ) + 1 : ℤ) : ℝ) ≤
      (2 * C₀ + 2 * (Paper.bStar b : ℝ) + 1) * Lsel a := by
    have e : ((2 * |y - X.L[a].center| + 2 * |b i| * (Lsel a : ℤ) + 1 : ℤ) : ℝ) =
        2 * ((|y - X.L[a].center| : ℤ) : ℝ) + 2 * ((|b i| : ℤ) : ℝ) * (Lsel a : ℝ) + 1 := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
    rw [e]
    have h0 : (0 : ℝ) ≤ ((|b i| : ℤ) : ℝ) := by positivity
    nlinarith
  have hM0 : 0 ≤ (maximalFn G y).toReal := ENNReal.toReal_nonneg
  calc ((Lsel a : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (Lsel a), G (X.L[a].center + b i * n)
      ≤ ((Lsel a : ℝ))⁻¹ * (((2 * |y - X.L[a].center| + 2 * |b i| * (Lsel a : ℤ) + 1 : ℤ) : ℝ) *
        (maximalFn G y).toReal) := mul_le_mul_of_nonneg_left hA2a (inv_nonneg.2 hLpos.le)
    _ ≤ ((Lsel a : ℝ))⁻¹ * (((2 * C₀ + 2 * (Paper.bStar b : ℝ) + 1) * Lsel a) *
        (maximalFn G y).toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hM0) (inv_nonneg.2 hLpos.le)
    _ = _ := by field_simp

theorem filter_single (i : Fin m) {Ω : Fin m → Type} [∀ j, Fintype (Ω j)]
    (F : LabelTuple Ω → ℝ)
    [DecidablePred (fun τ : LabelTuple Ω => ∀ j, (τ j).isSome ↔ j ∈ ({i} : Finset (Fin m)))] :
    ∑ τ ∈ Finset.univ.filter
        (fun τ : LabelTuple Ω => ∀ j, (τ j).isSome ↔ j ∈ ({i} : Finset (Fin m))), F τ =
      ∑ u : Ω i, F (Function.update (fun j => (none : Option (Ω j))) i (some u)) := by
  classical
  have hset : Finset.univ.filter
        (fun τ : LabelTuple Ω => ∀ j, (τ j).isSome ↔ j ∈ ({i} : Finset (Fin m))) =
      Finset.univ.image
        (fun u : Ω i => Function.update (fun j => (none : Option (Ω j))) i (some u)) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · intro h
      have hi : (τ i).isSome = true := (h i).2 rfl
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hi
      refine ⟨u, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hu.symm
      · rw [Function.update_of_ne hj]
        have h1 : ¬ (τ j).isSome = true := fun hs => hj ((h j).1 hs)
        cases hτ : τ j with
        | none => rfl
        | some v => exact absurd (by simp [hτ]) h1
    · rintro ⟨u, rfl⟩ j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  rw [hset, Finset.sum_image]
  intro u _ v _ huv
  have := congrFun huv i
  simp only [Function.update_self] at this
  exact Option.some.inj this

theorem labelProduct_single {q' Λ : ℝ} {κ' : ℕ} (S : Summands m q' Λ κ') (c : Fin m → ℤ) (i : Fin m)
    (u : S.Ω i) (N : ℕ) (y : ℤ) :
    labelProduct S.h c (Function.update (fun j => (none : Option (S.Ω j))) i (some u)) N y =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, S.h i u (y + c i * n) := by
  unfold labelProduct
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.prod_eq_single i]
  · simp [Function.update_self]
  · intro j _ hj; simp [Function.update_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem log_host_le (M : ℕ) (a : Fin X.L.length) :
    Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card ≤ X.e := by
  have h1 := Nat.log_mono_right (b := 2) (X.host_card_le M a)
  have h2 : X.A.card = 2 ^ X.e := by exact_mod_cast card_A X
  rw [h2, Nat.log_pow (by norm_num)] at h1
  exact h1

theorem marked_le_sum (i : Fin m) (M : ℕ) (Lsel : Fin X.L.length → ℕ) :
    markedMass b X.S X.J {i} X.A X.L M Lsel ≤
      ∑ l ∈ Finset.range (X.e + 1), ∑ a : Fin X.L.length,
        (if Nat.log 2 X.L[a].len ≤ l ∧
            l ≤ Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card then
          (X.L[a].weight / X.A.card) *
            ((Lsel a : ℝ)⁻¹ *
              ∑ n ∈ Finset.Icc 1 (Lsel a), X.Ul i l (X.L[a].center + b i * n))
        else 0) := by
  classical
  rw [Finset.sum_comm]
  unfold markedMass
  refine Finset.sum_le_sum fun a _ => ?_
  set c : ℝ := X.L[a].weight / X.A.card with hc
  have hc0 : 0 ≤ c := by
    have := (X.hL _ (X.mem_L a)).2.2.2
    positivity
  set N : ℕ := Lsel a with hN
  set p : ℕ → ℤ := fun n => X.L[a].center + b i * n with hp
  set cond : ℕ → Prop := fun l => Nat.log 2 X.L[a].len ≤ l ∧
    l ≤ Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card with hcond
  have hrhs : ∑ l ∈ Finset.range (X.e + 1),
      (if cond l then c * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, X.Ul i l (p n)) else 0) =
      c * ((N : ℝ)⁻¹ * ∑ u : X.S.Ω i, ∑ n ∈ Finset.Icc 1 N, ∑ l ∈ Finset.range (X.e + 1),
        (if cond l then (if l ∈ X.J (Function.update (fun j => (none : Option (X.S.Ω j))) i
          (some u)) then X.S.h i u (p n) else 0) else 0)) := by
    have e1 : ∀ l, (if cond l then c * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, X.Ul i l (p n)) else 0) =
        c * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ u : X.S.Ω i,
          (if cond l then (if l ∈ X.J (Function.update (fun j => (none : Option (X.S.Ω j))) i
            (some u)) then X.S.h i u (p n) else 0) else 0)) := by
      intro l
      unfold AvoidCtx.Ul
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun l _ => e1 l), ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    calc ∑ l ∈ Finset.range (X.e + 1), ∑ n ∈ Finset.Icc 1 N, ∑ u : X.S.Ω i,
          (if cond l then (if l ∈ X.J (Function.update (fun j => (none : Option (X.S.Ω j))) i
            (some u)) then X.S.h i u (p n) else 0) else 0)
        = ∑ n ∈ Finset.Icc 1 N, ∑ l ∈ Finset.range (X.e + 1), ∑ u : X.S.Ω i,
          (if cond l then (if l ∈ X.J (Function.update (fun j => (none : Option (X.S.Ω j))) i
            (some u)) then X.S.h i u (p n) else 0) else 0) := Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ u : X.S.Ω i, ∑ l ∈ Finset.range (X.e + 1),
          (if cond l then (if l ∈ X.J (Function.update (fun j => (none : Option (X.S.Ω j))) i
            (some u)) then X.S.h i u (p n) else 0) else 0) :=
          Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  rw [filter_single]
  simp only [labelProduct_single]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hT : ∀ n l, 0 ≤ (if cond l then (if l ∈ X.J (Function.update
      (fun j => (none : Option (X.S.Ω j))) i (some u)) then X.S.h i u (p n) else 0) else 0) := by
    intro n l
    split_ifs
    · exact AvoidGlue.h_nonneg X.S i u _
    all_goals exact le_rfl
  by_cases hne : (X.J (Function.update (fun j => (none : Option (X.S.Ω j))) i (some u)) ∩
      Finset.Icc (Nat.log 2 X.L[a].len)
        (Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card)).Nonempty
  · simp only [hne, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_)
      (inv_nonneg.2 (Nat.cast_nonneg _))
    obtain ⟨l, hl⟩ := hne
    obtain ⟨hlJ, hlI⟩ := Finset.mem_inter.1 hl
    obtain ⟨hlk, hlB⟩ := Finset.mem_Icc.1 hlI
    have hlr : l ∈ Finset.range (X.e + 1) := by
      have := log_host_le X M a
      rw [Finset.mem_range]; omega
    have h1 := Finset.single_le_sum (fun l _ => hT n l) hlr
    refine le_trans (le_of_eq ?_) h1
    have hc' : cond l := ⟨hlk, hlB⟩
    simp only [hc', hlJ, ↓reduceIte, hp]
  · simp only [hne, ↓reduceIte]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun l _ => hT n l)

end AvoidSlot

set_option linter.unusedVariables false in
/-- (A2d) the one-slot estimate: `markedMass ≲ (M⁻¹ + h) ∑_l H⁻¹ ∑_{y ∈ A} 𝓜U_l(y)`. -/
theorem oneSlot_main (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ cst : ℝ, 0 < cst ∧ ∀ {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}
      (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (i : Fin m) (M : ℕ) (hM : 1 ≤ M) (h : ℝ)
      (hh0 : 0 ≤ h) (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ h)
      (Lsel : Fin X.L.length → ℕ)
      (hLsel : ∀ a : Fin X.L.length, X.L[a].len ≤ Lsel a ∧
        Lsel a ≤ (subdivisionHost X.A X.L M X.L[a]).card),
      markedMass b X.S X.J {i} X.A X.L M Lsel ≤
        cst * ((M : ℝ)⁻¹ + h) * ∑ l ∈ Finset.range (X.e + 1),
          (X.A.card : ℝ)⁻¹ * ∑ y ∈ X.A,
            (maximalFn (fun z => if z ∈ X.A then X.Ul i l z else 0) y).toReal := by
  set cK : ℝ := 2 * C₀ + 2 * (Paper.bStar b : ℝ) + 1 with hcK
  set cc : ℕ := ⌈C₀⌉₊ with hccdef
  have hcK0 : 0 < cK := by
    have : (0 : ℝ) ≤ (Paper.bStar b : ℝ) := Nat.cast_nonneg _
    rw [hcK]; linarith
  refine ⟨cK * ((cc : ℝ) + 1), by positivity, ?_⟩
  intro κ C C₁ Cstar q K ξ X i M hM h hh0 hh Lsel hLsel
  classical
  have hApos : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hcc : C₀ ≤ cc := Nat.le_ceil C₀
  set G : ℕ → ℤ → ℝ := fun l z => if z ∈ X.A then X.Ul i l z else 0 with hG
  refine (AvoidSlot.marked_le_sum X i M Lsel).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hf : ∀ y, 0 ≤ (maximalFn (G l) y).toReal := fun y => ENNReal.toReal_nonneg
  have hgb := AvoidSlot.grouped_bound b C₀ X.A X.isDyadicRoot X.L X.hL M hM h hh0 hh cc hcc l
    (fun y => (maximalFn (G l) y).toReal) hf
  have hterm : ∀ a : Fin X.L.length,
      (if Nat.log 2 X.L[a].len ≤ l ∧
          l ≤ Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card then
        (X.L[a].weight / X.A.card) *
          ((Lsel a : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (Lsel a), X.Ul i l (X.L[a].center + b i * n))
      else 0) ≤
      (X.A.card : ℝ)⁻¹ * cK *
        (if Nat.log 2 X.L[a].len ≤ l ∧
            l ≤ Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card then
          X.L[a].weight * ((X.L[a].host.card : ℝ)⁻¹ * ∑ y ∈ X.L[a].host,
            (maximalFn (G l) y).toReal) else 0) := by
    intro a
    split_ifs with hcond
    · have hw := (X.hL _ (X.mem_L a)).2.2.2
      have hIpos : (0 : ℝ) < X.L[a].host.card := by
        exact_mod_cast Subdivision.card_pos_of_isDyadicIn (X.hL _ (X.mem_L a)).2.1
      set V : ℝ := (Lsel a : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (Lsel a),
        X.Ul i l (X.L[a].center + b i * n) with hV
      have hVy : ∀ y ∈ X.L[a].host, V ≤ cK * (maximalFn (G l) y).toReal := fun y hy =>
        AvoidSlot.entry_bound X hb0 hC₀ i M Lsel hLsel a l y hy
      have hsum : (X.L[a].host.card : ℝ) * V ≤
          ∑ y ∈ X.L[a].host, cK * (maximalFn (G l) y).toReal := by
        have := Finset.card_nsmul_le_sum X.L[a].host
          (fun y => cK * (maximalFn (G l) y).toReal) V hVy
        simp only [nsmul_eq_mul] at this
        exact this
      have hV2 : V ≤ cK * ((X.L[a].host.card : ℝ)⁻¹ * ∑ y ∈ X.L[a].host,
          (maximalFn (G l) y).toReal) := by
        rw [← Finset.mul_sum] at hsum
        have : V ≤ (X.L[a].host.card : ℝ)⁻¹ *
            (cK * ∑ y ∈ X.L[a].host, (maximalFn (G l) y).toReal) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hIpos]
          linarith
        calc V ≤ _ := this
          _ = _ := by ring
      calc X.L[a].weight / X.A.card * V ≤
          X.L[a].weight / X.A.card * (cK * ((X.L[a].host.card : ℝ)⁻¹ *
            ∑ y ∈ X.L[a].host, (maximalFn (G l) y).toReal)) :=
            mul_le_mul_of_nonneg_left hV2 (by positivity)
        _ = _ := by field_simp
    · simp
  have hsum1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [← Finset.mul_sum] at hsum1
  have hfin : (∑ a : Fin X.L.length, (if Nat.log 2 X.L[a].len ≤ l ∧
        l ≤ Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card then
      (X.L[a].weight / X.A.card) *
        ((Lsel a : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (Lsel a), X.Ul i l (X.L[a].center + b i * n))
      else 0)) ≤ (X.A.card : ℝ)⁻¹ * cK * (((cc : ℝ) + 1) * ((M : ℝ)⁻¹ + h) *
        ∑ y ∈ X.A, (maximalFn (G l) y).toReal) :=
    hsum1.trans (mul_le_mul_of_nonneg_left hgb (by positivity))
  refine hfin.trans (le_of_eq ?_)
  ring

end MultilinearJumps

end
