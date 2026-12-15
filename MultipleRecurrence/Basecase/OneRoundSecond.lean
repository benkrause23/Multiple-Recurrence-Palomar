module

public import MultipleRecurrence.Basecase.OneRoundCases

/-! # One round: the second alternative at a center

At a center with both local means large and the localized convolution far from one, a large moment
of `R_F` gives (`second_alternative_sampling`) kept sets, then (`second_alternative_shape`) a
permitted shape on which the mean square of `P_C F` is large, then (`second_alternative_drop`) a
drop of the potential of the returning pair (`return_round`). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
namespace W61A

variable {N : ℕ} [NeZero N]

/-- Properties of the normalized localized weight. -/
lemma locF_facts {par : Par} {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (x₀ : ZMod N)
    {L : Finset (ZMod N)} (hL : L.Nonempty) (hm : c0 * par.κ ≤ locMean H x₀ L) :
    (∀ x, 0 ≤ locF H x₀ L x) ∧ (∀ x, locF H x₀ L x ≤ par.M) ∧
      (∀ x, x ∉ L → locF H x₀ L x = 0) ∧ ∑ x, locF H x₀ L x = L.card := by
  have hcκ : 0 < c0 * par.κ := by unfold c0; have := par.hκ0; positivity
  have hm0 : 0 < locMean H x₀ L := lt_of_lt_of_le hcκ hm
  refine ⟨fun x => div_nonneg (W58B.locW_nonneg (fun x => (hH x).1) x₀ L x) hm0.le,
    fun x => ?_, fun x hx => ?_, ?_⟩
  · unfold locF
    rw [div_le_iff₀ hm0]
    have h1 := W58B.locW_le_one hH x₀ L x
    have h2 : par.M * (c0 * par.κ) = 1 := by rw [par.hM]; exact inv_mul_cancel₀ hcκ.ne'
    have h3 : 0 ≤ par.M := by rw [par.hM]; positivity
    nlinarith [mul_le_mul_of_nonneg_left hm h3]
  · unfold locF
    rw [W58B.locW_eq_zero hx, zero_div]
  · unfold locF
    rw [← Finset.sum_div, W58B.sum_locW H x₀ hL]
    field_simp

/-- The density bound of the sampling is the one required by the shape. -/
lemma exp_le_zpow (par : Par) (q : ℕ) :
    Real.exp (-(1 + q * Real.log (2 * par.M ^ 2))) ≤ (2 * par.M ^ 2) ^ (-(q : ℤ)) / 2 := by
  have hM : 1 ≤ par.M := (W58B.par_facts par).1
  have hx : 0 < 2 * par.M ^ 2 := by positivity
  have e1 : Real.exp (-(1 + q * Real.log (2 * par.M ^ 2))) =
      Real.exp (-1) * ((2 * par.M ^ 2) ^ q)⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg (q * Real.log (2 * par.M ^ 2)), Real.exp_nat_mul,
      Real.exp_log hx]
  have e2 : (2 * par.M ^ 2) ^ (-(q : ℤ)) = ((2 * par.M ^ 2) ^ q)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have e3 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (Real.exp 1)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  rw [e1, e2]
  have hpos : 0 ≤ ((2 * par.M ^ 2) ^ q)⁻¹ := by positivity
  nlinarith

variable {par : Par} {A W Dmax Wmax : ℝ} {f g : ZMod N → ℝ} {r : ℕ} {P : CellPair Creg N}

/-- The numerical constraints on the parameters of the shape given by the sampling at moment `q`. -/
lemma shape_params (hc : Ctx par A W Dmax Wmax f g r P) {q : ℕ} (hqs : q ≤ 2 * par.R₀ * par.j) :
    (2 + (1 + q * Real.log (2 * par.M ^ 2)) + 100 / par.c₂) ^ capShape ≤ A ∧
      (2 + (P.Ω.card : ℝ) + (1 + q * Real.log (2 * par.M ^ 2)) + 100 / par.c₂) ^ capShape +
        Real.log (2000 * Creg * P.Ω.card / par.ζ) + 2 * Lg par Dmax ≤ W := by
  obtain ⟨hA0, hD1, hD, hLg, hW3⟩ := hc.facts
  have hcap := capShape_nonneg
  have hl0 := (W59B.log_two_M_sq_le par).1
  have hc2 := W59B.c₂_pos par
  have hqr : (q : ℝ) ≤ 2 * par.R₀ * par.j := by exact_mod_cast hqs
  have hql : (q : ℝ) * Real.log (2 * par.M ^ 2) ≤ (2 * par.R₀ * par.j : ℝ) *
      Real.log (2 * par.M ^ 2) := mul_le_mul_of_nonneg_right hqr hl0
  have hq0 : 0 ≤ (q : ℝ) * Real.log (2 * par.M ^ 2) := mul_nonneg (Nat.cast_nonneg _) hl0
  have hqm : 1 + (q : ℝ) * Real.log (2 * par.M ^ 2) ≤ qmax par := by unfold qmax; linarith
  have hD0 : (0 : ℝ) < P.Ω.card := by exact_mod_cast P.nonempty.card_pos
  refine ⟨le_trans (Real.rpow_le_rpow (by positivity) (by linarith) hcap) hc.hA, ?_⟩
  have h1 : (2 + (P.Ω.card : ℝ) + (1 + q * Real.log (2 * par.M ^ 2)) + 100 / par.c₂) ^ capShape ≤
      (2 + Dmax + qmax par + 100 / par.c₂) ^ capShape :=
    Real.rpow_le_rpow (by positivity) (by linarith) hcap
  have h2 : Real.log (2000 * Creg * P.Ω.card / par.ζ) ≤ Lg par Dmax := by
    unfold Lg
    refine Real.log_le_log (by have := par.hζ0; have := W58B.creg_pos; positivity) ?_
    have := par.hζ0
    have := W58B.creg_pos
    gcongr
  have h3 := hc.hW
  unfold Lg at *
  linarith

/-- Class C: the second alternative. -/
lemma center_second (hc : Ctx par A W Dmax Wmax f g r P) {ωL ωS ωS' : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) (hS' : DilAt par P.Ω ωS ωS')
    (x₀ y₀ : ZMod N)
    (hu₀ : c0 * P.u ≤ locMean P.H₁ x₀ (bohrSet N P.Ω ωL))
    (hv₀ : c0 * P.v ≤ locMean P.H₂ y₀ (bohrSet N P.Ω ωL))
    (F : ZMod N → ℝ) (hF : F = locF P.H₁ x₀ (bohrSet N P.Ω ωL) ∨
      F = locF P.H₂ y₀ (bohrSet N P.Ω ωL))
    {q : ℕ} (hq : Even q) (hq1 : 2 * par.j ≤ q) (hqs : q ≤ 2 * par.R₀ * par.j)
    (hmom : (1 + 2 * par.c₂) ^ q ≤ ((bohrSet N P.Ω ωS).card : ℝ)⁻¹ ^ 2 *
      ∑ s ∈ bohrSet N P.Ω ωS, ∑ s' ∈ bohrSet N P.Ω ωS,
        |RF (bohrSet N P.Ω ωL) F (s + s')| ^ q) :
    ∃ (rd : Round Creg N) (Ωc : Finset (ZMod N)) (ωc pot : ℝ),
      CenterOut par A W r P f g ωL ωS x₀ y₀ rd Ωc ωc pot := by
  obtain ⟨hL0, hLle, hL1, hS0, hSL, hS1, hSreg, -, -, -, -⟩ := dil_chain hc hL hS
  obtain ⟨-, -, hLreg, -, -, -, -⟩ := W59A.dil_widths par P hL hS
  have hcκ : 0 < c0 * par.κ := by unfold c0; have := par.hκ0; positivity
  have hu₀' : c0 * par.κ ≤ locMean P.H₁ x₀ (bohrSet N P.Ω ωL) :=
    le_trans (mul_le_mul_of_nonneg_left hc.hu (by unfold c0; norm_num)) hu₀
  have hv₀' : c0 * par.κ ≤ locMean P.H₂ y₀ (bohrSet N P.Ω ωL) :=
    le_trans (mul_le_mul_of_nonneg_left hc.hv (by unfold c0; norm_num)) hv₀
  have hLne := W59A.bohr_ne P.Ω hL0.le
  have hFacts : (∀ x, 0 ≤ F x) ∧ (∀ x, F x ≤ par.M) ∧
      (∀ x, x ∉ bohrSet N P.Ω ωL → F x = 0) ∧
      ∑ x, F x = (bohrSet N P.Ω ωL).card := by
    rcases hF with rfl | rfl
    · exact locF_facts P.H₁_mem x₀ hLne hu₀'
    · exact locF_facts P.H₂_mem y₀ hLne hv₀'
  obtain ⟨hF0, hFM, hFsupp, hFmean⟩ := hFacts
  obtain ⟨s₀, -, A₁, A₂, hA₁, hA₂, hd₁, hd₂, hbad⟩ := second_alternative_sampling par P.nonempty
    hL0 hL1 hLreg hS hS' hF0 hFM hFsupp hFmean hq hq1 hqs hmom
  have hdens : ∀ (n : ℝ) (m : ℕ), (2 * par.M ^ 2) ^ (-(q : ℤ)) / 2 * n ≤ m →
      0 ≤ n → Real.exp (-(1 + q * Real.log (2 * par.M ^ 2))) * n ≤ m :=
    fun n m h hn => le_trans (mul_le_mul_of_nonneg_right (exp_le_zpow par q) hn) h
  obtain ⟨Ωc, ωc, hperm, hsq⟩ := (Classical.choose_spec second_alternative_shape).2 par P.nonempty
    hL0 hL1 hLreg hS hS' hF0 s₀ A₁ A₂ hA₁ hA₂
    (hdens _ _ hd₁ (Nat.cast_nonneg _)) (hdens _ _ hd₂ (Nat.cast_nonneg _)) hbad
  obtain ⟨hA', hW'⟩ := shape_params hc hqs
  have hperm' : PermittedAt par ((2 + (1 + q * Real.log (2 * par.M ^ 2)) + 100 / par.c₂) ^
      capShape) ((2 + (P.Ω.card : ℝ) + (1 + q * Real.log (2 * par.M ^ 2)) + 100 / par.c₂) ^
        capShape + Real.log (2000 * Creg * P.Ω.card / par.ζ)) P.Ω ωS Ωc ωc := hperm
  obtain ⟨hpS, hpS'⟩ := hc.permitted_pair hL hS hperm' hA' (by linarith)
  have hsq' : 1 + par.c₂ / 3 ≤ ((bohrSet N P.Ω ωL).card : ℝ)⁻¹ * ∑ x,
      (avg (bohrSet N Ωc ωc) fun t => F (x + t)) ^ 2 := by
    obtain ⟨-, hc20, hc21⟩ := W58B.par_facts par
    nlinarith
  have hdrop := second_alternative_drop par P hL hS x₀ y₀ Ωc ωc hpS hpS' hc.hnc hc.hu hc.hv hu₀ hv₀
    (by rcases hF with rfl | rfl
        exacts [Or.inl hsq', Or.inr hsq'])
  obtain ⟨rd, hσ, hchild, hI, hP, hLF⟩ := return_round par P
    (truncA_abs par hc.hf0 hc.hf hc.hg0) hL hS x₀ y₀ Ωc ωc hpS (tailG g par.b)
  refine ⟨rd, Ωc, ωc, _, ⟨hpS, fragI_mono hI ?_, hP, Or.inr (Or.inr hdrop),
    fragL_mono hLF fun z => le_add_of_nonneg_left (centerNu_nonneg _ x₀ y₀ z),
    fun ν => adm_succ hc.hP hpS' (hchild ν).1 (hchild ν).2⟩⟩
  have := xpot_nonneg P (bohrSet N P.Ω ωL) x₀ y₀
  have := par.hη0
  nlinarith

/-- The numerical hypotheses of the dichotomy. -/
lemma dich_params (par : Par) :
    0 < par.ζ ∧ par.ζ < 1 ∧ 1 ≤ par.M ∧ 0 < par.δ ∧ par.δ ≤ 1 ∧
      12000 * par.M * par.ζ ≤ par.δ ^ 2 := by
  obtain ⟨hM1, hc20, hc21⟩ := W58B.par_facts par
  have hδ0 : 0 < par.δ := by rw [par.hδ]; have := par.hε0; positivity
  have hδ1 : par.δ < 1 := by rw [par.hδ]; have := par.hε1; linarith
  have hζ0 := par.hζ0
  have hR : 1 ≤ par.R₀ := by
    rw [par.hR₀]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hn : 1 ≤ 2 * (2 * par.R₀ * par.j) := by
    have := par.hj
    nlinarith
  have hMn : par.M ≤ par.M ^ (2 * (2 * par.R₀ * par.j)) :=
    le_self_pow₀ hM1 (by omega)
  have h1 : par.M * par.ζ ≤ c3 * par.c₂ :=
    (mul_le_mul_of_nonneg_right hMn hζ0.le).trans par.hζc
  have hc3 : c3 = 1 / 10000 := rfl
  have h2 : par.c₂ = par.δ ^ 2 / 1000 := par.hc₂
  have hδ2 : par.δ ^ 2 < 1 := by nlinarith
  have hζM : par.M * par.ζ ≤ 1 / 10000 * (par.δ ^ 2 / 1000) := by
    rw [hc3, h2] at h1; exact h1
  refine ⟨hζ0, ?_, hM1, hδ0, hδ1.le, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hM1 hζ0.le]
  · nlinarith

/-- Every center is of one of the three classes. -/
lemma center_round (hc : Ctx par A W Dmax Wmax f g r P) {ωL ωS ωS' : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) (hS' : DilAt par P.Ω ωS ωS')
    (x₀ y₀ : ZMod N) :
    ∃ (rd : Round Creg N) (Ωc : Finset (ZMod N)) (ωc pot : ℝ),
      CenterOut par A W r P f g ωL ωS x₀ y₀ rd Ωc ωc pot := by
  by_cases hsmall : locMean P.H₁ x₀ (bohrSet N P.Ω ωL) < c0 * P.u ∨
      locMean P.H₂ y₀ (bohrSet N P.Ω ωL) < c0 * P.v
  · exact center_small hc hL hS hS' x₀ y₀ hsmall
  rw [not_or, not_lt, not_lt] at hsmall
  obtain ⟨hu₀, hv₀⟩ := hsmall
  obtain ⟨hL0, hLle, hL1, hS0, hSL, hS1, hSreg, -, -, -, -⟩ := dil_chain hc hL hS
  obtain ⟨-, -, hLreg, -, -, -, -⟩ := W59A.dil_widths par P hL hS
  obtain ⟨hζ0, hζ1, hM1, hδ0, hδ1, hζM⟩ := dich_params par
  obtain ⟨-, -, -, hle, -⟩ := W58B.dil_facts par P.nonempty hL0 hL1 hS
  obtain ⟨hτ1, hτ0⟩ := W55B.Measure.tau_le P.nonempty
  have hLne := W59A.bohr_ne P.Ω hL0.le
  have hSne := W59A.bohr_ne P.Ω hS0.le
  have hu₀' : c0 * par.κ ≤ locMean P.H₁ x₀ (bohrSet N P.Ω ωL) :=
    le_trans (mul_le_mul_of_nonneg_left hc.hu (by unfold c0; norm_num)) hu₀
  have hv₀' : c0 * par.κ ≤ locMean P.H₂ y₀ (bohrSet N P.Ω ωL) :=
    le_trans (mul_le_mul_of_nonneg_left hc.hv (by unfold c0; norm_num)) hv₀
  have hSS : ∀ s ∈ bohrSet N P.Ω ωS, ∀ s' ∈ bohrSet N P.Ω ωS,
      s + s' ∈ bohrSet N P.Ω (1 / (Creg * P.Ω.card) * par.ζ * ωL) := by
    intro s hs s' hs'
    refine BohrRegular.bohrSet_mono P.Ω ?_ (bohrSet_add_subset N P.Ω s hs s' hs')
    have hX : 0 ≤ 1 / (Creg * (P.Ω.card : ℝ)) * par.ζ * ωL := by positivity
    have e : 1 / (Creg * (P.Ω.card : ℝ)) * par.ζ / 500 * ωL =
        1 / (Creg * (P.Ω.card : ℝ)) * par.ζ * ωL / 500 := by ring
    rw [e] at hle
    linarith
  have hsymm : ∀ s ∈ bohrSet N P.Ω ωS, -s ∈ bohrSet N P.Ω ωS :=
    fun s hs => BohrRegular.neg_mem_bohrSet P.Ω hs
  obtain ⟨hF₁0, hF₁M, hF₁s, hF₁m⟩ := locF_facts P.H₁_mem x₀ hLne hu₀'
  obtain ⟨hF₂0, hF₂M, hF₂s, hF₂m⟩ := locF_facts P.H₂_mem y₀ hLne hv₀'
  rcases localized_convolution_dichotomy Creg W58B.creg_pos N P.Ω P.nonempty ωL hL0 hL1 hLreg
    (bohrSet N P.Ω ωS) hSne hsymm hζ0 hζ1 hM1 hδ0 hδ1 hζM hSS par.hj
    (locF P.H₁ x₀ (bohrSet N P.Ω ωL)) (locF P.H₂ y₀ (bohrSet N P.Ω ωL)) hF₁0 hF₁M hF₁s hF₁m
    hF₂0 hF₂M hF₂s hF₂m with h | ⟨F, hF, q, hq, hq1, hqs, hmom⟩
  · exact center_terminal hc hL hS hS' x₀ y₀ hu₀' hv₀' h
  · refine center_second hc hL hS hS' x₀ y₀ hu₀ hv₀ F hF hq hq1 ?_ ?_
    · rw [par.hR₀]; exact hqs
    · rw [par.hc₂]; exact hmom

end W61A
end BasecaseSetup
end MultilinearJumps

end
