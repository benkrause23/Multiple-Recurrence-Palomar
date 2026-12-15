module

public import MultipleRecurrence.Paper.OneIncModelEqNu
public import MultipleRecurrence.Paper.OneIncModelAsm
public import MultipleRecurrence.Paper.OneIncModelBounds
public import MultipleRecurrence.Paper.OneIncNumRho

/-! # Lemma 4.1, Step 3: the theorem `modelOutcome_exists`
(C6+C7, assembly of Step 3): `(nu)`, `choose-rho`, `(model)`, `discard-large-majorants`.
`X = 2+p+ε⁻¹`; everything is a polynomial in `X`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

lemma readsConst_nonneg {bs : ℕ} {s t : ℝ} (hts : t < s) (ht : 0 < t) :
    0 ≤ readsConst bs s t := by
  unfold readsConst
  have hu : 1 < s / t := by rw [lt_div_iff₀ ht]; linarith
  have hmc : 0 ≤ maximalConst (s / t) := by
    unfold maximalConst
    refine div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (Real.rpow_nonneg (by norm_num) _)) (by linarith)
  positivity

/-- Exponents for Hölder: `u = (1+w)/2` and `r = 100 m + 2 m u'` with `u' = u/(u-1)`. -/
lemma exists_exponents {w : ℝ} (hw1 : 1 < w) (hm1 : 1 ≤ m) :
    ∃ u r : ℝ, 1 < u ∧ u < w ∧ 100 * (m : ℝ) ≤ r ∧ u⁻¹ + (m : ℝ) * (r / 2)⁻¹ ≤ 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  set u : ℝ := (1 + w) / 2 with hu
  have hu1 : 1 < u := by rw [hu]; linarith
  have huw : u < w := by rw [hu]; linarith
  set u' : ℝ := u / (u - 1) with hu'
  have hu'0 : 0 < u' := div_pos (by linarith) (by linarith)
  refine ⟨u, 100 * m + 2 * m * u', hu1, huw, by nlinarith [mul_pos hm0 hu'0], ?_⟩
  have h1 : (m : ℝ) * u' ≤ (100 * m + 2 * m * u') / 2 := by nlinarith [mul_pos hm0 hu'0]
  have h2 : ((100 * (m : ℝ) + 2 * m * u') / 2)⁻¹ ≤ ((m : ℝ) * u')⁻¹ :=
    inv_anti₀ (mul_pos hm0 hu'0) h1
  have h3 : (m : ℝ) * ((m : ℝ) * u')⁻¹ = (u - 1) / u := by
    rw [hu']; field_simp
  calc u⁻¹ + (m : ℝ) * ((100 * m + 2 * m * u') / 2)⁻¹ ≤ u⁻¹ + (m : ℝ) * ((m : ℝ) * u')⁻¹ := by
        gcongr
    _ = 1 := by
        rw [h3]; field_simp; ring

lemma hbig_of {b : Fin m → ℤ} {C₀ a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs) {Q₀ : ℝ}
    (hQ₀ : ∀ I ∈ Hs, Real.exp Q₀ ≤ I.card) (f : Fin m → ℝ) (hf : ∀ i, f i ≤ Q₀) :
    ∀ A ∈ co.groups, ∀ i, ∀ up ∈ co.ups A i, Real.exp (f i) ≤ up.J.card := by
  intro A hA i up hup
  obtain ⟨I, hI, hnst, hgrp⟩ := co.groups_used A hA
  have h1 : I ⊆ A := by
    have := (co.grp_mem I hI hnst).2
    rwa [hgrp] at this
  obtain ⟨-, -, hAJ, -⟩ := co.ups_valid A hA i up hup
  exact (Real.exp_le_exp.2 (hf i)).trans ((hQ₀ I hI).trans
    (by exact_mod_cast Finset.card_le_card (h1.trans hAJ)))

end OneIncModel

open OneIncModel in
set_option linter.unusedVariables false in
/-- (C6+C7, assembly of Step 3): `(nu)`, `choose-rho`, `(model)`, `discard-large-majorants`.
`X = 2+p+ε⁻¹`; everything is a polynomial in `X`. -/
theorem modelOutcome_exists (b : Fin m → ℤ) (C₀ w : ℝ) (hadj : AdjStatement b C₀ w)
    (hm : 2 ≤ m) (hinj : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (h8 : 8 * (Paper.bStar b : ℝ) ≤ C₀) (hC₀ : 1 ≤ C₀) (hw1 : 1 < w) (hw2 : w < 2)
    (hwc : 2 * ((2 : ℝ) ^ (m - 1) + 2) < Real.conjExponent w) :
    ∃ D : ℕ, ∀ (p ε : ℝ), 2 ≤ p → 0 < ε → ε < 1 / 2 → ∀ Q₀ : ℝ, (2 + p + ε⁻¹) ^ D ≤ Q₀ →
      ∀ {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {Hs : Finset (Finset ℤ)}
      (co : ChainOutcome b C₀ (ε / 100) (oiPstar m C₀ (ε / 100) p) P v Hs),
      (∀ I ∈ Hs, Real.exp Q₀ ≤ I.card) → ∀ L : List Paper.Entry,
      Paper.IsDyadicRoot P → Paper.SiteCondition P L → (∀ a ∈ L, a.IsValid b C₀ P) →
      ∃ qq K : ℝ, qq ≤ (2 + p + ε⁻¹) ^ D ∧ K ≤ (2 + p + ε⁻¹) ^ D ∧ 2 ≤ qq ∧ 1 ≤ K ∧
        Nonempty (ModelOutcome b C₀ (ε / 100) (oiPstar m C₀ (ε / 100) p) P v Hs co qq K L) := by
  have hm1 : 1 ≤ m := by omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨Cadj, hnu⟩ := eq_nu b C₀ w hadj hm hinj hb0 h8 hw1 hw2 hwc
  obtain ⟨u, r, hu1, huw, hr100, hhol⟩ := exists_exponents hw1 hm1
  have hr2 : 2 ≤ r := by linarith
  obtain ⟨cE, hcEdef⟩ : ∃ cE, cE = readsConst (Paper.bStar b) w u := ⟨_, rfl⟩
  obtain ⟨cH, hcHdef⟩ : ∃ cH, cH = readsConst (Paper.bStar b) r (r / 2) := ⟨_, rfl⟩
  have hcE : 0 ≤ cE := hcEdef ▸ readsConst_nonneg huw (by linarith)
  have hcH : 0 ≤ cH := hcHdef ▸ readsConst_nonneg (by linarith) (by linarith)
  obtain ⟨N₁, hN₁⟩ := num_base hm1 hC₀
  obtain ⟨kE, hkE⟩ := const_le_pow cE
  obtain ⟨kH, hkH⟩ := const_le_pow cH
  obtain ⟨kr, hkr⟩ := const_le_pow r
  obtain ⟨km, hkm⟩ := const_le_pow (m : ℝ)
  obtain ⟨Dρ, hDρ⟩ := choose_rho hm1 Cadj (kE + N₁ * 4 + (kH + N₁ * 2) * m + 1) N₁ 7
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℕ, A1 = (N₁ + kr + Dρ + 3) * Cadj := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℕ, A2 = (N₁ + kr + (km + Dρ) + 3) * Cadj := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3 : ℕ, A3 = (1 + Dρ + 1) * Cadj := ⟨_, rfl⟩
  refine ⟨A1 + A2 + A3 + 3 * N₁ + 2 * km + 10, ?_⟩
  intro p ε hp hε hε2 Q₀ hQ₀
  obtain ⟨hY6, hpY, hεY, ha0, ha1, hainv⟩ := X_facts hp hε hε2
  obtain ⟨hTt, hBB, hps0, hps1⟩ := hN₁ p ε hp hε hε2
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = ε / 100 := ⟨_, rfl⟩
  obtain ⟨pstar, hpstar⟩ : ∃ pstar : ℝ, pstar = oiPstar m C₀ (ε / 100) p := ⟨_, rfl⟩
  rw [← hpstar] at hps0 hps1
  rw [← ha₀] at hTt hBB ha0 ha1 hainv
  rw [← hpstar, ← ha₀]
  intro P v Hs co hHs L hroot hsite hvalid
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 2 + p + ε⁻¹ := ⟨_, rfl⟩
  rw [← hY] at hY6 hTt hBB hps1 hainv hQ₀ ⊢
  have hY2 : 2 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (oiTstar m C₀ a₀ : ℝ) + 1 := ⟨_, rfl⟩
  rw [← ht] at hTt
  have ht1 : 1 ≤ t := by simp [ht]
  have hspec := tolerances_spec hm1 hC₀ ha0 ha1
  have hB1 : ∀ j : Fin m, 1 ≤ tolB m C₀ a₀ (j + 1) := fun j => (hspec.2.1 (j + 1) (by omega)).2.2
  have hCst1 : 1 ≤ 1 + cE * t ^ 4 * (max 1 (cH * t ^ 2)) ^ m := by
    have : 0 ≤ cE * t ^ 4 * (max 1 (cH * t ^ 2)) ^ m := by positivity
    linarith
  have hCstY := cst_bound hY2 hcE hcH ht1 (hkE Y hY2) (hkH Y hY2) hTt m
  obtain ⟨ρ, hρ, hρ2⟩ := hDρ Y a₀ (1 + cE * t ^ 4 * (max 1 (cH * t ^ 2)) ^ m)
    (fun j => tolB m C₀ a₀ (j + 1)) hY2 ha0 hainv hCst1 hCstY (fun j => ⟨hB1 j, hBB j⟩)
  have hρ01 : ∀ i, 0 < ρ i ∧ ρ i < 1 := fun i => ⟨(hρ i).1, (hρ i).2.1⟩
  -- the lower bound on the sizes of the updates
  have hbase : ∀ i, 2 + (pstar + 2) + r + (ρ i)⁻¹ ≤ Y ^ (N₁ + kr + Dρ + 3) := fun i => by
    have := pb_base4 hY2 hps1 (hkr Y hY2) (hρ i).2.2
    linarith
  have hbig := hbig_of co hHs (fun i => (2 + (pstar + 2) + r + (ρ i)⁻¹) ^ Cadj) (fun i => by
    have h0 : 0 ≤ 2 + (pstar + 2) + r + (ρ i)⁻¹ := by
      have := inv_pos.2 (hρ i).1; linarith
    calc (2 + (pstar + 2) + r + (ρ i)⁻¹) ^ Cadj ≤ Y ^ ((N₁ + kr + Dρ + 3) * Cadj) :=
          pb_pow h0 (hbase i) Cadj
      _ ≤ Y ^ (A1 + A2 + A3 + 3 * N₁ + 2 * km + 10) :=
          pow_le_pow_right₀ hY1 (by omega)
      _ ≤ Q₀ := hQ₀)
  obtain ⟨qq0, W0, hqq0, hν1, hν2⟩ := hnu ha0 ha1 hC₀ hps0 co ρ r hr2 hρ01 hbig
  rw [← ht] at hν1 hν2 hqq0
  obtain ⟨qq, K, hqq, hK, hq2, hK1, hne⟩ := assemble co hroot L hsite hvalid hm1 ha0 ha1 hu1.le huw
    hr100 hhol ht1 ρ (fun i => (2 + (ρ i)⁻¹) ^ Cadj) (fun j => tolB m C₀ a₀ (j + 1))
    (fun i => (hρ i).1) (fun i => by
      have := inv_pos.2 (hρ i).1; positivity) (fun j => (zero_le_one.trans (hB1 j)))
    (fun A hA j y hy => co.bound A hA j y hy) W0 hν1 hν2 (le_max_left _ _) (le_max_right _ _)
    hcE hcH hcEdef hcHdef hρ2
  refine ⟨qq, K, ?_, ?_, hq2, hK1, hne⟩
  · have hS0 : 0 ≤ ∑ i, (ρ i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hρ i).1).le
    have hS : ∑ i, (ρ i)⁻¹ ≤ Y ^ (km + Dρ) := by
      calc ∑ i, (ρ i)⁻¹ ≤ ∑ _i : Fin m, Y ^ Dρ := Finset.sum_le_sum fun i _ => (hρ i).2.2
        _ = m * Y ^ Dρ := by simp
        _ ≤ Y ^ km * Y ^ Dρ :=
            mul_le_mul_of_nonneg_right (hkm Y hY2) (by positivity)
        _ = _ := by rw [pow_add]
    have hqb := qq_bound (Cadj := Cadj) hY2 hps0 hps1 (by linarith) (hkr Y hY2) hS0 hS hTt ht1
    rw [← hA2] at hqb
    refine hqq.trans ((max_le_max hqq0 le_rfl).trans (hqb.trans ?_))
    exact pow_le_pow_right₀ hY1 (by omega)
  · have hKb := K_bound (Cadj := Cadj) (N₁ := N₁) (km := km) (Dρ := Dρ) hY2 ρ
      (fun i => ⟨(hρ i).1, (hρ i).2.2⟩) hTt (by linarith) (hkm Y hY2) hainv ha0
    rw [← hA3] at hKb
    refine hK.trans (hKb.trans ?_)
    exact pow_le_pow_right₀ hY1 (by omega)

end MultilinearJumps

end
