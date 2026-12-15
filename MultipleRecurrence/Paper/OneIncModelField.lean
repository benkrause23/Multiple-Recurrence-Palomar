module

public import MultipleRecurrence.Paper.OneIncModelCore
public import MultipleRecurrence.Paper.OneIncModelTS

/-! # Lemma 4.1, Step 3: the model estimate for a `ChainOutcome`
Display (model) for the entries of a list grouped at the kept groups, uniformly in the lengths: the
telescoping estimate of `model_core`, with the `ν`-norms of `W - g` and of the majorants `H`
bounded by display (nu), and the choice of the `ρ_i`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

lemma sum_fin_getElem {α : Type*} (l : List α) (f : α → ℝ) :
    ∑ k : Fin l.length, f l[k] = (l.map f).sum := by
  have := Fin.sum_univ_getElem (l.map f)
  simp

lemma list_filter_center (L : List Paper.Entry) (y : ℤ) :
    ((L.filter fun a => decide (a.center = y)).map Paper.Entry.weight).sum =
      (L.map fun a => if a.center = y then a.weight else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : a.center = y <;> simp [h, ih]

lemma entry_valid_get {b : Fin m → ℤ} {C₀ : ℝ} {P : Finset ℤ} {L : List Paper.Entry}
    (hvalid : ∀ a ∈ L, a.IsValid b C₀ P) (a : Fin L.length) : (L[a]).IsValid b C₀ P :=
  hvalid _ (List.getElem_mem a.2)

lemma entry_valid_parts {b : Fin m → ℤ} {C₀ : ℝ} {P : Finset ℤ} {a : Paper.Entry}
    (h : a.IsValid b C₀ P) : a.center ∈ P ∧ Paper.IsDyadicIn P a.host ∧
      Paper.Admissible b C₀ a.host a.center a.len ∧ 0 < a.weight := h

lemma exists_Icc_of_isDyadicIn {P A : Finset ℤ} (h : Paper.IsDyadicIn P A) :
    ∃ lo hi : ℤ, A = Finset.Icc lo hi := by
  obtain ⟨s, K, k, j, -, -, -, rfl⟩ := h
  exact ⟨_, _, rfl⟩

lemma mem_Icc_of_between {lo hi x c : ℤ} (hx : x ∈ Finset.Icc lo hi) {N n : ℕ}
    (hN : x + c * N ∈ Finset.Icc lo hi) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    x + c * n ∈ Finset.Icc lo hi := by
  rw [Finset.mem_Icc] at hx hN ⊢
  have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hn1
  have h2 : (n : ℤ) ≤ N := by exact_mod_cast hnN
  rcases le_total 0 c with hc | hc
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- The Hölder-type bound `(∑_B ∑_y |P|⁻¹ f)^{1/s} ≤ c` from a bound `∑_B ∑_y f ≤ c^s |P|`. -/
lemma norm_nu_le {P : Finset ℤ} (hPpos : (0 : ℝ) < P.card) (Bs Gs : Finset (Finset ℤ))
    (hsub : Bs ⊆ Gs) (f : Finset ℤ → ℤ → ℝ) (hf : ∀ B y, 0 ≤ f B y) {s c : ℝ} (hs : 0 < s)
    (hc : 0 ≤ c) (h : ∑ B ∈ Gs, ∑ y ∈ B, f B y ≤ c ^ s * P.card) :
    (∑ B ∈ Bs, ∑ y ∈ B, (P.card : ℝ)⁻¹ * f B y) ^ (1 / s) ≤ c := by
  have h0 : 0 ≤ ∑ B ∈ Bs, ∑ y ∈ B, (P.card : ℝ)⁻¹ * f B y :=
    Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (hf B y)
  have h1 : ∑ B ∈ Bs, ∑ y ∈ B, (P.card : ℝ)⁻¹ * f B y ≤ c ^ s := by
    calc ∑ B ∈ Bs, ∑ y ∈ B, (P.card : ℝ)⁻¹ * f B y
        ≤ ∑ B ∈ Gs, ∑ y ∈ B, (P.card : ℝ)⁻¹ * f B y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun B _ _ =>
            Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (hf B y)
      _ = (P.card : ℝ)⁻¹ * ∑ B ∈ Gs, ∑ y ∈ B, f B y := by
          simp only [Finset.mul_sum]
      _ ≤ (P.card : ℝ)⁻¹ * (c ^ s * P.card) := by gcongr
      _ = c ^ s := by field_simp
  calc (∑ B ∈ Bs, ∑ y ∈ B, (P.card : ℝ)⁻¹ * f B y) ^ (1 / s) ≤ (c ^ s) ^ (1 / s) :=
        Real.rpow_le_rpow h0 h1 (by positivity)
    _ = c := by
        rw [← Real.rpow_mul hc, mul_one_div_cancel hs.ne', Real.rpow_one]


/-- The bound on the `i`-th telescoping term, from the `ν`-norm bounds and the choice of `ρ`. -/
theorem term_bound {b : Fin m → ℤ} {C₀ a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs)
    (hPpos : (0 : ℝ) < P.card) (Bs : Finset (Finset ℤ)) (himg : Bs ⊆ co.groups)
    (Wf Hf : Finset ℤ → Fin m → ℤ → ℝ)
    {w r t M' cE cH : ℝ} (hw0 : 0 < w) (hr0 : 0 < r)
    (ρ X Bd : Fin m → ℝ) (hρ0 : ∀ i, 0 < ρ i) (hX : ∀ i, 0 ≤ X i) (hBd : ∀ j, 0 ≤ Bd j)
    (hν1 : ∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |Wf A i y - co.g A i y| ^ w ≤
      (t ^ 4 * ρ i) ^ w * P.card)
    (hν2 : ∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |Hf A i y| ^ r ≤ (t ^ 2 * X i) ^ r * P.card)
    (hM' : 1 ≤ M') (hMc : cH * t ^ 2 ≤ M') (hcE : 0 ≤ cE) (hcH : 0 ≤ cH)
    (hρ2 : ∀ i, (1 + cE * t ^ 4 * M' ^ m) * ρ i * (∏ j ∈ Finset.univ.filter (· < i), X j) *
      ∏ j ∈ Finset.univ.filter (i < ·), Bd j ≤ a₀ / m) (i : Fin m) :
    (∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
      (cE * (∑ B ∈ Bs, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Wf B i y - co.g B i y| ^ w) ^ (1 / w)) *
      ∏ j ∈ Finset.univ.filter (· < i), (cH *
        (∑ B ∈ Bs, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Hf B j y| ^ r) ^ (1 / r)) ≤ a₀ / m := by
  have hE := norm_nu_le hPpos _ co.groups himg (fun B y => |Wf B i y - co.g B i y| ^ w)
    (fun B y => by positivity) hw0 (by have := hρ0 i; positivity) (hν1 i)
  have hH : ∀ j, (∑ B ∈ Bs, ∑ y ∈ B,
        (P.card : ℝ)⁻¹ * |Hf B j y| ^ r) ^ (1 / r) ≤ t ^ 2 * X j := fun j =>
    norm_nu_le hPpos _ co.groups himg (fun B y => |Hf B j y| ^ r) (fun B y => by positivity)
      hr0 (mul_nonneg (by positivity) (hX j)) (hν2 j)
  have hBp : 0 ≤ ∏ j ∈ Finset.univ.filter (i < ·), Bd j :=
    Finset.prod_nonneg fun j _ => hBd j
  have hEn : 0 ≤ (∑ B ∈ Bs, ∑ y ∈ B,
        (P.card : ℝ)⁻¹ * |Wf B i y - co.g B i y| ^ w) ^ (1 / w) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (by positivity) (by positivity)) _
  have hHn : ∀ j, 0 ≤ (∑ B ∈ Bs, ∑ y ∈ B,
        (P.card : ℝ)⁻¹ * |Hf B j y| ^ r) ^ (1 / r) := fun j =>
    Real.rpow_nonneg (Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (by positivity) (by positivity)) _
  have hρi := (hρ0 i).le
  have hprod : ∏ j ∈ Finset.univ.filter (· < i), (cH *
      (∑ B ∈ Bs, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Hf B j y| ^ r) ^ (1 / r)) ≤
      M' ^ m * ∏ j ∈ Finset.univ.filter (· < i), X j := by
    calc _ ≤ ∏ j ∈ Finset.univ.filter (· < i), (M' * X j) := by
          refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg hcH (hHn j)) fun j _ => ?_
          calc cH * _ ≤ cH * (t ^ 2 * X j) := mul_le_mul_of_nonneg_left (hH j) hcH
            _ = (cH * t ^ 2) * X j := by ring
            _ ≤ M' * X j := mul_le_mul_of_nonneg_right hMc (hX j)
      _ = M' ^ (Finset.univ.filter (· < i)).card * ∏ j ∈ Finset.univ.filter (· < i), X j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ M' ^ m * ∏ j ∈ Finset.univ.filter (· < i), X j := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM' ?_)
            (Finset.prod_nonneg fun j _ => hX j)
          calc (Finset.univ.filter (· < i)).card ≤ (Finset.univ : Finset (Fin m)).card :=
                Finset.card_filter_le _ _
            _ = m := by simp
  have hXp : 0 ≤ ∏ j ∈ Finset.univ.filter (· < i), X j := Finset.prod_nonneg fun j _ => hX j
  have hM'm : 0 ≤ M' ^ m := by positivity
  calc _ ≤ (∏ j ∈ Finset.univ.filter (i < ·), Bd j) * (cE * (t ^ 4 * ρ i)) *
        (M' ^ m * ∏ j ∈ Finset.univ.filter (· < i), X j) := by
        refine mul_le_mul ?_ hprod (Finset.prod_nonneg fun j _ =>
          mul_nonneg hcH (hHn j)) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hcE) hBp
    _ = (cE * t ^ 4 * M' ^ m) * ρ i * (∏ j ∈ Finset.univ.filter (· < i), X j) *
        ∏ j ∈ Finset.univ.filter (i < ·), Bd j := by ring
    _ ≤ (1 + cE * t ^ 4 * M' ^ m) * ρ i * (∏ j ∈ Finset.univ.filter (· < i), X j) *
        ∏ j ∈ Finset.univ.filter (i < ·), Bd j := by
        have : 0 ≤ ρ i * (∏ j ∈ Finset.univ.filter (· < i), X j) *
            ∏ j ∈ Finset.univ.filter (i < ·), Bd j := by positivity
        nlinarith
    _ ≤ a₀ / m := hρ2 i


/-- Display (model) for the kept groups, uniformly in the lengths; for an abstract finite family of
entries `e`. -/
theorem model_field {b : Fin m → ℤ} {C₀ a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs)
    (hP : Paper.IsDyadicRoot P) {κ : Type} [Fintype κ] (e : κ → Paper.Entry)
    (hsite : ∀ y ∈ P, ∑ a : κ, (if (e a).center = y then (e a).weight else 0) ≤ 1)
    (hvalid : ∀ a, (e a).IsValid b C₀ P) (good : Finset (Finset ℤ)) (hgs : good ⊆ co.groups)
    (Wf Hf : Finset ℤ → Fin m → ℤ → ℝ) (hWH : ∀ B j y, |Wf B j y| ≤ Hf B j y)
    {w u r t M' cE cH : ℝ} (hu : 1 ≤ u) (huw : u < w) (hr : 2 ≤ r)
    (hhol : u⁻¹ + (m : ℝ) * (r / 2)⁻¹ ≤ 1)
    (ρ X Bd : Fin m → ℝ) (hρ0 : ∀ i, 0 < ρ i) (hX : ∀ i, 0 ≤ X i) (hBd : ∀ j, 0 ≤ Bd j)
    (hBd' : ∀ A ∈ co.groups, ∀ j, ∀ y ∈ A, |co.g A j y| ≤ Bd j)
    (hν1 : ∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |Wf A i y - co.g A i y| ^ w ≤
      (t ^ 4 * ρ i) ^ w * P.card)
    (hν2 : ∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |Hf A i y| ^ r ≤ (t ^ 2 * X i) ^ r * P.card)
    (hM' : 1 ≤ M') (hMc : cH * t ^ 2 ≤ M') (hcE : 0 ≤ cE) (hcH : 0 ≤ cH)
    (hcE_def : cE = readsConst (Paper.bStar b) w u)
    (hcH_def : cH = readsConst (Paper.bStar b) r (r / 2))
    (hρ2 : ∀ i, (1 + cE * t ^ 4 * M' ^ m) * ρ i * (∏ j ∈ Finset.univ.filter (· < i), X j) *
      ∏ j ∈ Finset.univ.filter (i < ·), Bd j ≤ a₀ / m) (hm1 : 1 ≤ m) :
    ∀ lens : κ → ℕ,
    (∀ a, ((e a).host ∈ Hs ∧ (e a).host ∉ co.stopped) → ∀ i,
      (e a).center + b i * lens a ∈ co.grp (e a).host) →
    ∑ a : κ, (if (e a).host ∈ Hs ∧ (e a).host ∉ co.stopped ∧ co.grp (e a).host ∈ good
      then (e a).weight * |Paper.intAverage b (co.g (co.grp (e a).host)) (lens a) (e a).center -
        Paper.intAverage b (Wf (co.grp (e a).host)) (lens a) (e a).center| else 0) ≤
      a₀ * P.card := by
  intro lens hlens
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hPpos : (0 : ℝ) < P.card := by
    obtain ⟨s0, K, hPe⟩ := hP
    have h1 : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    rw [hPe]
    exact_mod_cast Finset.card_pos.2 ⟨s0, Finset.mem_Icc.2 ⟨le_rfl, by push_cast; linarith⟩⟩
  have hw0 : 0 < w := by linarith
  have hr0 : 0 < r := by linarith
  rw [← Finset.sum_filter]
  obtain ⟨F, hF⟩ : ∃ F : Finset κ, F = Finset.univ.filter (fun a =>
    (e a).host ∈ Hs ∧ (e a).host ∉ co.stopped ∧ co.grp (e a).host ∈ good) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset κ, S = F.filter (fun a => 0 < lens a) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : κ → ℝ, ∀ a, T a =
    (e a).weight * |Paper.intAverage b (co.g (co.grp (e a).host)) (lens a) (e a).center -
      Paper.intAverage b (Wf (co.grp (e a).host)) (lens a) (e a).center| :=
    ⟨fun a => (e a).weight * |Paper.intAverage b (co.g (co.grp (e a).host)) (lens a)
      (e a).center - Paper.intAverage b (Wf (co.grp (e a).host)) (lens a) (e a).center|,
      fun a => rfl⟩
  have hFeq : ∑ a ∈ Finset.univ.filter (fun a =>
      (e a).host ∈ Hs ∧ (e a).host ∉ co.stopped ∧ co.grp (e a).host ∈ good),
      (e a).weight * |Paper.intAverage b (co.g (co.grp (e a).host)) (lens a) (e a).center -
        Paper.intAverage b (Wf (co.grp (e a).host)) (lens a) (e a).center| = ∑ a ∈ F, T a := by
    rw [hF]; exact Finset.sum_congr rfl fun a _ => (hT a).symm
  rw [hFeq]
  have hSF : S ⊆ F := by rw [hS]; exact Finset.filter_subset _ _
  have hsum : ∑ a ∈ F, T a = ∑ a ∈ S, T a := by
    symm
    refine Finset.sum_subset hSF fun a haF haS => ?_
    have : ¬ (0 < lens a) := fun h => haS (by rw [hS]; exact Finset.mem_filter.2 ⟨haF, h⟩)
    have h0 : lens a = 0 := by omega
    rw [hT]
    simp [Paper.intAverage, h0]
  rw [hsum, ← Finset.sum_coe_sort S T]
  have hSmem : ∀ x, x ∈ S ↔ x ∈ F ∧ 0 < lens x := fun x => by rw [hS, Finset.mem_filter]
  have hFmem : ∀ x, x ∈ F ↔ ((e x).host ∈ Hs ∧ (e x).host ∉ co.stopped ∧
      co.grp (e x).host ∈ good) := fun x => by
    rw [hF, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hcS : ∀ a : ↥S, ((e a.1).host ∈ Hs ∧ (e a.1).host ∉ co.stopped ∧
      co.grp (e a.1).host ∈ good) ∧ 0 < lens a.1 := fun a => by
    have h1 := (hSmem a.1).1 a.2
    exact ⟨(hFmem a.1).1 h1.1, h1.2⟩
  have hgrp : ∀ a : ↥S, co.grp (e a.1).host ∈ co.groups ∧ (e a.1).host ⊆ co.grp (e a.1).host :=
    fun a => co.grp_mem _ (hcS a).1.1 (hcS a).1.2.1
  have hgA : ∀ a : ↥S, co.grp (e a.1).host ∈ good := fun a => (hcS a).1.2.2
  have hx' : ∀ a : ↥S, (e a.1).center ∈ P := fun a => (entry_valid_parts (hvalid a.1)).1
  have hwt' : ∀ a : ↥S, 0 < (e a.1).weight := fun a => (entry_valid_parts (hvalid a.1)).2.2.2
  have hsite' : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a : ↥S => (e a.1).center = y),
      (e a.1).weight ≤ 1 := by
    intro y hy
    have h1 : ∑ a ∈ Finset.univ.filter (fun a : ↥S => (e a.1).center = y), (e a.1).weight =
        ∑ a ∈ S, (if (e a).center = y then (e a).weight else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_coe_sort S (fun a => if (e a).center = y then (e a).weight else 0)
    rw [h1]
    calc _ ≤ ∑ a : κ, (if (e a).center = y then (e a).weight else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun a _ _ => by
            split_ifs
            · exact (entry_valid_parts (hvalid a)).2.2.2.le
            · exact le_rfl)
      _ ≤ 1 := hsite y hy
  have hA' : ∀ a : ↥S, Paper.IsDyadicIn P (co.grp (e a.1).host) ∧
      (e a.1).center ∈ co.grp (e a.1).host := fun a =>
    ⟨(Subdivision.mem_dyadicGrid.1 (co.groups_sub _ (hgrp a).1)).2,
      (hgrp a).2 (entry_valid_parts (hvalid a.1)).2.2.1.2.1⟩
  have hpts' : ∀ a : ↥S, ∀ n ∈ Finset.Icc 1 (lens a.1), ∀ j,
      (e a.1).center + b j * (n : ℤ) ∈ co.grp (e a.1).host := by
    intro a n hn j
    obtain ⟨lo, hi, hA⟩ := exists_Icc_of_isDyadicIn (hA' a).1
    have hc : (e a.1).center ∈ co.grp (e a.1).host := (hA' a).2
    have he : (e a.1).center + b j * (lens a.1 : ℤ) ∈ co.grp (e a.1).host :=
      hlens a.1 ⟨(hcS a).1.1, (hcS a).1.2.1⟩ j
    rw [hA] at hc he ⊢
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
    exact mem_Icc_of_between hc he hn1 hn2
  have hG' : ∀ a : ↥S, ∀ j, ∀ y ∈ co.grp (e a.1).host, |co.g (co.grp (e a.1).host) j y| ≤ Bd j :=
    fun a j y hy => hBd' _ (hgrp a).1 j y hy
  have hcore := model_core b hP (ι := ↥S) (fun a => (e a.1).center) hx'
    (fun a => (e a.1).weight) hwt' hsite' (fun a => co.grp (e a.1).host) hA'
    (fun a => lens a.1) (fun a => (hcS a).2) hpts' co.g Wf Hf Bd hG' hBd hWH hu huw hr hhol
  have himg : (Finset.univ.image fun a : ↥S => co.grp (e a.1).host) ⊆ co.groups := by
    intro B hB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hB
    exact hgs (hgA a)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => hT a.1)) (le_trans hcore ?_)
  rw [← hcE_def, ← hcH_def]
  calc (P.card : ℝ) * ∑ i : Fin m, _ ≤ P.card * ∑ _i : Fin m, a₀ / m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => term_bound co hPpos _ himg Wf Hf
          hw0 hr0 ρ X Bd hρ0 hX hBd hν1 hν2 hM' hMc hcE hcH hρ2 i) hPpos.le
    _ = a₀ * P.card := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- The list version of `model_field`. -/
theorem model_field_list {b : Fin m → ℤ} {C₀ a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs)
    (hP : Paper.IsDyadicRoot P) (L : List Paper.Entry) (hsite : Paper.SiteCondition P L)
    (hvalid : ∀ a ∈ L, a.IsValid b C₀ P) (good : Finset (Finset ℤ)) (hgs : good ⊆ co.groups)
    (Wf Hf : Finset ℤ → Fin m → ℤ → ℝ) (hWH : ∀ B j y, |Wf B j y| ≤ Hf B j y)
    {w u r t M' cE cH : ℝ} (hu : 1 ≤ u) (huw : u < w) (hr : 2 ≤ r)
    (hhol : u⁻¹ + (m : ℝ) * (r / 2)⁻¹ ≤ 1)
    (ρ X Bd : Fin m → ℝ) (hρ0 : ∀ i, 0 < ρ i) (hX : ∀ i, 0 ≤ X i) (hBd : ∀ j, 0 ≤ Bd j)
    (hBd' : ∀ A ∈ co.groups, ∀ j, ∀ y ∈ A, |co.g A j y| ≤ Bd j)
    (hν1 : ∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |Wf A i y - co.g A i y| ^ w ≤
      (t ^ 4 * ρ i) ^ w * P.card)
    (hν2 : ∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |Hf A i y| ^ r ≤ (t ^ 2 * X i) ^ r * P.card)
    (hM' : 1 ≤ M') (hMc : cH * t ^ 2 ≤ M') (hcE : 0 ≤ cE) (hcH : 0 ≤ cH)
    (hcE_def : cE = readsConst (Paper.bStar b) w u)
    (hcH_def : cH = readsConst (Paper.bStar b) r (r / 2))
    (hρ2 : ∀ i, (1 + cE * t ^ 4 * M' ^ m) * ρ i * (∏ j ∈ Finset.univ.filter (· < i), X j) *
      ∏ j ∈ Finset.univ.filter (i < ·), Bd j ≤ a₀ / m) (hm1 : 1 ≤ m) :
    ∀ lens : Fin L.length → ℕ,
    (∀ a, (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped) → ∀ i,
      L[a].center + b i * lens a ∈ co.grp L[a].host) →
    ∑ a : Fin L.length, (if L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧ co.grp L[a].host ∈ good
      then L[a].weight * |Paper.intAverage b (co.g (co.grp L[a].host)) (lens a) L[a].center -
        Paper.intAverage b (Wf (co.grp L[a].host)) (lens a) L[a].center| else 0) ≤
      a₀ * P.card := by
  refine model_field co hP (fun a : Fin L.length => L[a]) ?_ (fun a => entry_valid_get hvalid a)
    good hgs Wf Hf hWH hu huw hr hhol ρ X Bd hρ0 hX hBd hBd' hν1 hν2 hM' hMc hcE hcH
    hcE_def hcH_def hρ2 hm1
  intro y hy
  have h1 := hsite y hy
  rw [list_filter_center,
    ← sum_fin_getElem L (fun a => if a.center = y then a.weight else 0)] at h1
  exact h1

end OneIncModel

end MultilinearJumps

end
