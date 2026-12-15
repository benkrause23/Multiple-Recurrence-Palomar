module

public import MultipleRecurrence.Paper.OneIncModelNu

/-! # Lemma 4.1, Step 3: the theorem `eq_nu`
(C4) display (nu): replace each update by its approximation from `adj`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

open Classical in
/-- The sum over the distinct updates of the `s`-th moments on the full intervals. -/
theorem inner_sum_le {b : Fin m → ℤ} {C₀ a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs) (i : Fin m)
    (good : Update m → Prop) (δ : Update m → ℤ → ℝ) (s B : ℝ) (hB : 0 ≤ B)
    (hgb : ∀ U, good U → ∑ y ∈ U.J, |δ U y| ^ s ≤ B * U.J.card) :
    ∑ U ∈ (co.allUps i).toFinset, ∑ y ∈ U.J, (if good U then |δ U y| ^ s else 0) ≤
      B * (C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 * P.card) := by
  have h1 : ∀ U : Update m, ∑ y ∈ U.J, (if good U then |δ U y| ^ s else 0) ≤
      B * U.J.card := by
    intro U
    by_cases h : good U
    · simp only [h, ↓reduceIte]; exact hgb U h
    · simp only [h, ↓reduceIte, Finset.sum_const_zero]; positivity
  calc ∑ U ∈ (co.allUps i).toFinset, ∑ y ∈ U.J, (if good U then |δ U y| ^ s else 0)
      ≤ ∑ U ∈ (co.allUps i).toFinset, B * (U.J.card : ℝ) := Finset.sum_le_sum fun U _ => h1 U
    _ = B * ∑ U ∈ (co.allUps i).toFinset, (U.J.card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ B * (((co.allUps i).map fun up => (up.J.card : ℝ)).sum) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact toFinset_sum_le_list_sum (co.allUps i) (fun U => (U.J.card : ℝ))
          (fun _ => Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (co.size i) hB

lemma avgNorm_sub_comm {E : Finset ℤ} {s : ℝ} (f g : ℤ → ℝ) :
    avgNorm E s (fun y => f y - g y) = avgNorm E s (fun y => g y - f y) := by
  unfold avgNorm
  simp only [abs_sub_comm (f _)]

end OneIncModel

open OneIncModel in
open Classical in
set_option linter.unusedVariables false in
/-- (C4) display (nu): replace each update by its approximation from `adj`; the new summands are
`TestSums`. -/
theorem eq_nu (b : Fin m → ℤ) (C₀ w : ℝ) (hadj : AdjStatement b C₀ w) (hm : 2 ≤ m)
    (hinj : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) (h8 : 8 * (Paper.bStar b : ℝ) ≤ C₀)
    (hw1 : 1 < w) (hw2 : w < 2) (hwc : 2 * ((2 : ℝ) ^ (m - 1) + 2) < Real.conjExponent w) :
    ∃ Cadj : ℕ, ∀ {a₀ pstar : ℝ} (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) (hC₀ : 1 ≤ C₀) (hp : 0 ≤ pstar)
      {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {Hs : Finset (Finset ℤ)}
      (co : ChainOutcome b C₀ a₀ pstar P v Hs) (ρ : Fin m → ℝ) (r : ℝ) (hr : 2 ≤ r)
      (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1)
      (hbig : ∀ A ∈ co.groups, ∀ i, ∀ up ∈ co.ups A i,
        Real.exp ((2 + (pstar + 2) + r + (ρ i)⁻¹) ^ Cadj) ≤ up.J.card),
    ∃ (qq : ℝ) (W : Finset ℤ → TestSums m qq),
      qq ≤ (2 + (pstar + 2) + r + ∑ i, (ρ i)⁻¹) ^ Cadj +
        Real.log ((oiTstar m C₀ a₀ : ℝ) + 1) ∧
      (∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |(W A).W i y - co.g A i y| ^ w ≤
        (((oiTstar m C₀ a₀ : ℝ) + 1) ^ 4 * ρ i) ^ w * P.card) ∧
      (∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |(W A).H i y| ^ r ≤
        (((oiTstar m C₀ a₀ : ℝ) + 1) ^ 2 * (2 + (ρ i)⁻¹) ^ Cadj) ^ r * P.card) := by
  obtain ⟨C, hC⟩ := hadj hm hinj hb0 h8 hw1 hw2 hwc
  refine ⟨C, ?_⟩
  intro a₀ pstar ha₀ ha₀1 hC₀ hp P v Hs co ρ r hr hρ hbig
  have hm1 : 1 ≤ m := by omega
  obtain ⟨-, hTol, -, -, -⟩ := tolerances_spec hm1 hC₀ ha₀ ha₀1
  set Xi : Fin m → ℝ := fun i => 2 + (pstar + 2) + r + (ρ i)⁻¹ with hXi
  set X' : ℝ := 2 + (pstar + 2) + r + ∑ i, (ρ i)⁻¹ with hX'
  set t : ℝ := (oiTstar m C₀ a₀ : ℝ) + 1 with ht
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin m → ℝ, ∀ i, lam i = tolLam m C₀ a₀ (i + 1) := ⟨_, fun _ => rfl⟩
  have ht1 : 1 ≤ t := by simp [ht]
  have ht0 : 0 < t := by linarith
  have hρinv : ∀ i, 0 < (ρ i)⁻¹ := fun i => inv_pos.2 (hρ i).1
  have hXi0 : ∀ i, 0 ≤ Xi i := fun i => by
    change 0 ≤ 2 + (pstar + 2) + r + (ρ i)⁻¹
    have := hρinv i; linarith
  have hXiX : ∀ i, Xi i ≤ X' := fun i => by
    change 2 + (pstar + 2) + r + (ρ i)⁻¹ ≤ 2 + (pstar + 2) + r + ∑ i, (ρ i)⁻¹
    have : (ρ i)⁻¹ ≤ ∑ j, (ρ j)⁻¹ :=
      Finset.single_le_sum (f := fun j => (ρ j)⁻¹) (fun j _ => (hρinv j).le) (Finset.mem_univ i)
    linarith
  have hXiC : ∀ i, Xi i ^ C ≤ X' ^ C := fun i => pow_le_pow_left₀ (hXi0 i) (hXiX i) C
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1
  set qq : ℝ := X' ^ C + Real.log t with hqq
  have hXq : ∀ i, Xi i ^ C ≤ qq := fun i => by have := hXiC i; linarith
  have hexpq : Real.exp qq = Real.exp (X' ^ C) * t := by
    rw [hqq, Real.exp_add, Real.exp_log ht0]
  -- tolerances
  have hA : ∀ i : Fin m, 0 < tolA m C₀ a₀ (i + 1) ∧ tolA m C₀ a₀ (i + 1) ≤ 1 := fun i => by
    obtain ⟨h1, h2, -⟩ := hTol (i + 1) (by omega)
    refine ⟨h1, h2.trans ?_⟩
    rw [div_le_one (by exact_mod_cast hm1)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => by
    rw [hlam]; simp only [tolLam]; exact div_nonneg (hA i).1.le (by positivity)
  have hlam1 : ∀ i, lam i ≤ 1 := fun i => by
    rw [hlam]; simp only [tolLam]
    rw [div_le_one (by positivity)]
    nlinarith [(hA i).2]
  have hTle : ∀ i : Fin m, (tolT m C₀ a₀ (i + 1) : ℝ) ≤ t := fun i => by
    have : tolT m C₀ a₀ (i + 1) ≤ oiTstar m C₀ a₀ :=
      Finset.single_le_sum (f := fun j => tolT m C₀ a₀ (j + 1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 i.2)
    simp only [ht]
    have : (tolT m C₀ a₀ (i + 1) : ℝ) ≤ oiTstar m C₀ a₀ := by exact_mod_cast this
    linarith
  have hTa : ∀ i : Fin m, (tolA m C₀ a₀ (i + 1))⁻¹ ^ 2 ≤ (tolT m C₀ a₀ (i + 1) : ℝ) := fun i => by
    have ha := (hA i).1
    have h1 : (m : ℝ) * C₀ ^ 2 / (a₀ * tolA m C₀ a₀ (i + 1) ^ 2) ≤ tolT m C₀ a₀ (i + 1) :=
      Nat.le_ceil _
    refine le_trans ?_ h1
    rw [inv_pow, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h : a₀ ≤ m * C₀ ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hm') (sq_nonneg C₀)]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  -- the approximation of one update
  have hsel : ∀ U : Update m, ∃ (K : ℕ) (cf : Fin K → ℝ) (ψ : Fin K → ℤ → ℝ),
      (U.Valid b C₀ pstar P ∧ Real.exp (Xi U.slot ^ C) ≤ U.J.card) →
      (K : ℝ) ≤ Real.exp (Xi U.slot ^ C) ∧ (∀ ν, ψ ν ∈ Nils (m - 1) (Xi U.slot ^ C)) ∧
        ∑ ν, |cf ν| ≤ Real.exp (Xi U.slot ^ C) ∧
        avgNorm U.J w (fun y => U.D b y - ∑ ν, cf ν * ψ ν y) ≤ ρ U.slot ∧
        avgNorm U.J r (fun y => ∑ ν, |cf ν| * ψ ν y) ≤ (2 + (ρ U.slot)⁻¹) ^ C := by
    rintro ⟨slot, J, F, N, χ, u⟩
    by_cases h : (Update.mk slot J F N χ u).Valid b C₀ pstar P ∧
        Real.exp (Xi slot ^ C) ≤ J.card
    · obtain ⟨hv, hexp⟩ := h
      obtain ⟨lo, hi, rfl⟩ := exists_Icc_of_mem_dyadicGrid hv.1
      obtain ⟨-, hFJ, hFne, hFcard, hadm, hχ, hu⟩ := hv
      have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
      have hJpos : (0 : ℝ) < (Finset.Icc lo hi).card := by
        exact_mod_cast (hFne.mono hFJ).card_pos
      have hlog : 2 + Real.log (((Finset.Icc lo hi).card : ℝ) / F.card) ≤ pstar + 2 := by
        have e : Real.exp pstar * Real.exp (-pstar) = 1 := by rw [← Real.exp_add]; simp
        have h1 : ((Finset.Icc lo hi).card : ℝ) / F.card ≤ Real.exp pstar := by
          rw [div_le_iff₀ hFpos]
          calc ((Finset.Icc lo hi).card : ℝ)
              = Real.exp pstar * (Real.exp (-pstar) * (Finset.Icc lo hi).card) := by
                rw [← mul_assoc, e, one_mul]
            _ ≤ Real.exp pstar * F.card :=
                mul_le_mul_of_nonneg_left hFcard (Real.exp_pos pstar).le
        have := (Real.log_le_iff_le_exp (div_pos hJpos hFpos)).2 h1
        linarith
      obtain ⟨K, cf, ψ, h1, h2, h3, h4, h5⟩ := hC lo hi F N slot χ u (pstar + 2) r (ρ slot)
        hFne hFJ hadm hχ hu hlog hr (hρ _).1 (hρ _).2 hexp
      exact ⟨K, cf, ψ, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun _ => 0, fun _ _ => 0, fun h' => absurd h' h⟩
  choose Kf cf ψ hsel using hsel
  -- the updates used in the groups are good
  set good : Fin m → Update m → Prop := fun i U =>
    U.slot = i ∧ U.Valid b C₀ pstar P ∧ Real.exp (Xi U.slot ^ C) ≤ U.J.card with hgooddef
  have hgood : ∀ A ∈ co.groups, ∀ i, ∀ U ∈ co.ups A i, good i U := by
    intro A hA i U hU
    obtain ⟨hvalid, hslot, -, -⟩ := co.ups_valid A hA i U hU
    refine ⟨hslot, hvalid, ?_⟩
    have := hbig A hA i U hU
    rw [hslot]
    exact this
  have hexpX : ∀ i U, good i U → Real.exp (Xi U.slot ^ C) ≤ Real.exp (X' ^ C) := by
    intro i U hU
    rw [hU.1]
    exact Real.exp_le_exp.2 (hXiC i)
  have hlenT : ∀ A ∈ co.groups, ∀ i : Fin m, ((co.ups A i).length : ℝ) ≤ t := fun A hA i =>
    (by exact_mod_cast co.ups_len A hA i : ((co.ups A i).length : ℝ) ≤ tolT m C₀ a₀ (i + 1)).trans
      (hTle i)
  -- the test sums
  have hexists : ∀ A : Finset ℤ, ∃ T : TestSums m qq, A ∈ co.groups → ∀ i y,
      T.W i y = ((co.ups A i).map fun U => lam i * ∑ ν, cf U ν * ψ U ν y).sum ∧
      T.H i y = ((co.ups A i).map fun U => |lam i| * ∑ ν, |cf U ν| * ψ U ν y).sum := by
    intro A
    by_cases hA : A ∈ co.groups
    · have hψ : ∀ i, ∀ U ∈ co.ups A i, ∀ ν, ψ U ν ∈ Nils (m - 1) qq := by
        intro i U hU ν
        obtain ⟨hs, hv, hx⟩ := hgood A hA i U hU
        have := (hsel U ⟨hv, hx⟩).2.1 ν
        exact Nils.mono this le_rfl (by rw [hs]; exact hXq i)
      have hcard : ∀ i, ((co.ups A i).map fun U => (Kf U : ℝ)).sum ≤ Real.exp qq := by
        intro i
        refine (List.sum_le_length_nsmul _ (Real.exp (X' ^ C)) ?_).trans ?_
        · intro x hx
          obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hx
          have hg := hgood A hA i U hU
          exact (hsel U ⟨hg.2.1, hg.2.2⟩).1.trans (hexpX i U hg)
        · rw [List.length_map, nsmul_eq_mul, hexpq]
          exact (mul_le_mul_of_nonneg_right (hlenT A hA i) (Real.exp_pos _).le).trans_eq
            (mul_comm _ _)
      have hcoef : ∀ i, ((co.ups A i).map fun U => |lam i| * ∑ ν, |cf U ν|).sum ≤
          Real.exp qq := by
        intro i
        refine (List.sum_le_length_nsmul _ (Real.exp (X' ^ C)) ?_).trans ?_
        · intro x hx
          obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hx
          have hg := hgood A hA i U hU
          have h3 := (hsel U ⟨hg.2.1, hg.2.2⟩).2.2.1
          have h4 := hexpX i U hg
          rw [abs_of_nonneg (hlam0 i)]
          calc lam i * ∑ ν, |cf U ν| ≤ 1 * Real.exp (X' ^ C) :=
                mul_le_mul (hlam1 i) (h3.trans h4) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  zero_le_one
            _ = _ := one_mul _
        · rw [List.length_map, nsmul_eq_mul, hexpq]
          exact (mul_le_mul_of_nonneg_right (hlenT A hA i) (Real.exp_pos _).le).trans_eq
            (mul_comm _ _)
      exact ⟨mkTS lam (co.ups A) Kf cf ψ hψ hcard hcoef, fun _ i y =>
        ⟨mkTS_W lam (co.ups A) Kf cf ψ hψ hcard hcoef i y,
          mkTS_H lam (co.ups A) Kf cf ψ hψ hcard hcoef i y⟩⟩
    · exact ⟨mkTS lam (fun _ => []) Kf cf ψ (fun i U hU => absurd hU (by simp))
        (fun i => by simpa using (Real.exp_pos qq).le)
        (fun i => by simpa using (Real.exp_pos qq).le), fun h => absurd h hA⟩
  choose Wt hWt using hexists
  refine ⟨qq, Wt, le_rfl, ?_, ?_⟩
  · intro i
    have hw0 : 0 < w := by linarith
    have hΦ : ∀ A ∈ co.groups, ∀ y ∈ A, (Wt A).W i y - co.g A i y =
        ((co.ups A i).map fun U => (-lam i) * (U.D b y - ∑ ν, cf U ν * ψ U ν y)).sum := by
      intro A hA y hy
      rw [(hWt A hA i y).1, co.g_eq A hA i y hy, ← hlam i, list_sum_sub]
      congr 1
      exact List.map_congr_left fun U _ => by ring
    have h1 := nu_charge co i (s := w) (c := -lam i) (T := (tolT m C₀ a₀ (i + 1) : ℝ))
      (t := t) hw1.le (Nat.cast_nonneg _) ht1 (fun A hA => by exact_mod_cast co.ups_len A hA i)
      (hTle i) co.mass (good i) (fun A hA U hU => hgood A hA i U hU)
      (fun U y => U.D b y - ∑ ν, cf U ν * ψ U ν y)
      (fun A y => (Wt A).W i y - co.g A i y) hΦ
    have h2 := inner_sum_le co i (good i) (fun U y => U.D b y - ∑ ν, cf U ν * ψ U ν y) w
      (ρ i ^ w) (Real.rpow_nonneg (hρ i).1.le _) (fun U hU => by
        have := (hsel U ⟨hU.2.1, hU.2.2⟩).2.2.2.1
        rw [hU.1] at this
        exact sum_le_of_avgNorm_le hw0 this)
    have hN : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have h3 := nu1_arith (t := t) (T := (tolT m C₀ a₀ (i + 1) : ℝ))
      (a := tolA m C₀ a₀ (i + 1)) (C₀ := C₀) (w := w) (ρ := ρ i) (N := P.card) ht1 (hTle i)
      (hTa i) (hA i).1 (hA i).2 hC₀ hw1 hw2 (hρ i).1.le hN
    rw [abs_neg, abs_of_nonneg (hlam0 i), hlam i] at h1
    refine h1.trans ?_
    refine le_trans ?_ h3
    simp only [tolLam]
    gcongr
    exact Real.rpow_nonneg (div_nonneg (hA i).1.le (by positivity)) _
  · intro i
    have hr0 : 0 < r := by linarith
    have h1 := nu_charge co i (s := r) (c := |lam i|) (T := (tolT m C₀ a₀ (i + 1) : ℝ))
      (t := t) (by linarith) (Nat.cast_nonneg _) ht1
      (fun A hA => by exact_mod_cast co.ups_len A hA i)
      (hTle i) co.mass (good i) (fun A hA U hU => hgood A hA i U hU)
      (fun U y => ∑ ν, |cf U ν| * ψ U ν y) (fun A y => (Wt A).H i y)
      (fun A hA y _ => (hWt A hA i y).2)
    have hZ : 0 ≤ (2 + (ρ i)⁻¹) ^ C := by have := hρinv i; positivity
    have h2 := inner_sum_le co i (good i) (fun U y => ∑ ν, |cf U ν| * ψ U ν y) r
      (((2 + (ρ i)⁻¹) ^ C) ^ r) (Real.rpow_nonneg hZ _) (fun U hU => by
        have := (hsel U ⟨hU.2.1, hU.2.2⟩).2.2.2.2
        rw [hU.1] at this
        exact sum_le_of_avgNorm_le hr0 this)
    have hN : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have h3 := nu2_arith (t := t) (T := (tolT m C₀ a₀ (i + 1) : ℝ))
      (a := tolA m C₀ a₀ (i + 1)) (C₀ := C₀) (r := r) (Z := (2 + (ρ i)⁻¹) ^ C) (N := P.card)
      ht1 (hTle i) (hA i).1 (hA i).2 hC₀ hr hZ hN (Nat.cast_nonneg _)
    rw [abs_abs, abs_of_nonneg (hlam0 i), hlam i] at h1
    refine h1.trans ?_
    refine le_trans ?_ h3
    simp only [tolLam]
    gcongr
    exact Real.rpow_nonneg (div_nonneg (hA i).1.le (by positivity)) _

end MultilinearJumps

end
