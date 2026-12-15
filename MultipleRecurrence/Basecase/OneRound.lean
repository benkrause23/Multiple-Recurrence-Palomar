module

public import MultipleRecurrence.Basecase.OneRoundMix

/-! # One round of the base-case construction

`one_round` (graph node `basecase#round-construction`; paper L1175-L1305).  The round is
`removal_round` appended with the mixture over the centers (`OneRoundMix`): the removal children
and the discarded remainder are handled here, the mixture at the pair with concentrations removed
by `main_case`.  The three Step conditions combine the fragments of the two parts. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup

variable {N : ℕ} [NeZero N]

namespace W61A

lemma lam_nonneg (P : CellPair Creg N) (z : ZMod N) : 0 ≤ P.Lam z := by
  unfold CellPair.Lam
  refine conv_nonneg (fun w => conv_nonneg (fun v => ?_) (unifMeas_nonneg _) w)
    (unifMeas_nonneg _) z
  unfold pointMass; split_ifs
  exacts [zero_le_one, le_rfl]

lemma lam_congr {P P' : CellPair Creg N} (hΩ : P'.Ω = P.Ω) (hω : P'.ω = P.ω)
    (hx : P'.xB = P.xB) (hy : P'.yB = P.yB) : P'.Lam = P.Lam := by
  unfold CellPair.Lam CellPair.plus
  rw [hΩ, hω, hx, hy]

/-- The error `e^b ζ` is a small multiple of `η Φ` once both means are at least `κ`. -/
lemma exp_zeta_le (par : Par) (P : CellPair Creg N) (hu : par.κ ≤ P.u) (hv : par.κ ≤ P.v) :
    Real.exp par.b * par.ζ ≤ c3 * par.η * P.Phi := by
  have hκ := par.hκ0
  have hθ : 0 ≤ 2 * CellPair.theta := by unfold CellPair.theta; norm_num
  have hκθ : 0 < par.κ ^ (2 * CellPair.theta) := Real.rpow_pos_of_pos hκ _
  have h1 : par.κ ^ (2 * CellPair.theta) ≤ P.Phi := by
    have e : par.κ ^ (2 * CellPair.theta) = (par.κ * par.κ) ^ CellPair.theta := by
      rw [Real.rpow_mul hκ.le, Real.rpow_two, sq]
    rw [e]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul hu hv hκ.le
      (le_trans hκ.le hu)) (by unfold CellPair.theta; norm_num)
  have h2 := par.hζη
  have h3 : Real.exp par.b * par.ζ = (Real.exp par.b * par.κ ^ (-(2 * CellPair.theta)) * par.ζ) *
      par.κ ^ (2 * CellPair.theta) := by
    rw [Real.rpow_neg hκ.le]
    field_simp
  rw [h3]
  calc (Real.exp par.b * par.κ ^ (-(2 * CellPair.theta)) * par.ζ) * par.κ ^ (2 * CellPair.theta)
      ≤ (c3 * par.η) * par.κ ^ (2 * CellPair.theta) :=
        mul_le_mul_of_nonneg_right h2 hκθ.le
    _ ≤ (c3 * par.η) * P.Phi := mul_le_mul_of_nonneg_left h1 (by
        have := par.hη0; unfold c3; positivity)

end W61A

/-- **One round** (graph node `basecase#round-construction`; paper L1175-L1305) at a pair `P`
with `Adm r P`.  Assembly (the proof): `removal_round` ⊕ `Round.mix` over the centers
`(x₀,y₀) ∈ cell₁ × cell₂` (weights `1/|B|²`) of: `Round.stop (centerNu ..)` in the first
alternative (`first_alternative` + `torus_bound`), `return_round` with a shape from
`second_alternative_shape` in the second alternative, and `return_round` with a small
dilate of `S` in the small-mean case.  The fragments add by `Round.FragI.append/mix`,
`localization_identity` converts `P'.I a` to the center average, `potential_accounting`
gives (stepP), `removal_measure_bound` + `terminal_measure_bound` + `return_measure_bound` +
`stepL_budget` give (stepL), and `Adm (r+1)` for the children follows from `PermittedAt` and
`DilAt`.  Discarded pairs (`discard_bound`) contribute only to `η Φ_B`. -/
theorem one_round (par : Par) (A W Dmax Wmax : ℝ) {f g : ZMod N → ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hf : ∀ z, f z ≤ Real.exp par.p) (hg0 : ∀ z, 0 ≤ g z)
    (htor : TorusBound f g par.η Dmax Wmax) {γ : ℝ} (hγ : γ ≤ dropFactor par / 2)
    (hA : (2 + qmax par + 100 / par.c₂) ^ capShape ≤ A)
    (hW : (2 + Dmax + qmax par + 100 / par.c₂) ^ capShape +
      3 * Real.log (2000 * Creg * Dmax / par.ζ) ≤ W)
    (r : ℕ) (hr₁ : 1 + r * A ≤ Dmax)
    (hr₂ : r * W + 3 * Real.log (2000 * Creg * Dmax / par.ζ) ≤ Wmax)
    (P : CellPair Creg N) (hP : Adm A W r P) :
    ∃ rd : Round Creg N,
      rd.StepI P (truncA f g par.ε par.b) (tailG g par.b) par.η ∧ rd.StepP P γ ∧
      rd.StepL P (32 / par.κ) ∧ ∀ ν, Adm A W (r + 1) (rd.child ν) := by
  classical
  have ha := W61A.truncA_abs par hf0 hf hg0
  have hae := W61A.truncA_le par hf hg0
  obtain ⟨rr, P', hΩ, hω, hx, hy, -, -, hσ, hperm, hI, hΦ, hLr, hcls⟩ :=
    removal_round par A W P (a := truncA f g par.ε par.b) (G₁ := tailG g par.b) ha hae
  have hΦ0 := W56A.Phi_nonneg P
  have hΦ'0 := W56A.Phi_nonneg P'
  have hS₁ : 0 ≤ ∑ ν, rr.b ν * (rr.child ν).Phi :=
    Finset.sum_nonneg fun ν _ => mul_nonneg (rr.b_nonneg ν) (W56A.Phi_nonneg _)
  have hη := par.hη0
  have hκ := par.hκ0
  obtain ⟨hd0, hd1⟩ := W61A.dropFactor_facts par
  have hΛ := W61A.lam_congr hΩ hω hx hy
  have hadmr : ∀ ν, Adm A W (r + 1) (rr.child ν) := fun ν => by
    obtain ⟨Ω', ω', h1, h2, h3⟩ := hperm ν
    exact W61A.adm_succ hP h1 h2 h3
  have hσsum : ∑ z, tailG g par.b z * rr.σ z = 0 :=
    Finset.sum_eq_zero fun z _ => by rw [hσ z, mul_zero]
  have hI' : P.I (truncA f g par.ε par.b) - P'.I (truncA f g par.ε par.b) ≤
      ∑ ν, rr.b ν * (rr.child ν).I (truncA f g par.ε par.b) + par.η / 10 * P.Phi := by
    have := hI
    unfold Round.FragI at this
    rw [hσsum] at this
    linarith
  have hΦ'le : P'.Phi ≤ P.Phi := by linarith
  have hL8 : ∀ z, rr.σ z + ∑ ν, rr.b ν * (rr.child ν).Lam z ≤ 8 / par.κ * P.Lam z := hLr
  by_cases hsmall : P'.u < par.κ ∨ P'.v < par.κ
  · -- the remainder is discarded
    have hdis := discard_bound par P' (a := truncA f g par.ε par.b) hae (by
      rcases hsmall with h | h
      exacts [lt_of_le_of_lt (min_le_left _ _) h, lt_of_le_of_lt (min_le_right _ _) h])
    refine ⟨rr, ?_, ?_, ?_, hadmr⟩
    · unfold Round.StepI
      rw [hσsum]
      nlinarith [mul_le_mul_of_nonneg_left hΦ'le hη.le]
    · unfold Round.StepP
      have hγ1 : γ ≤ 1 / 2 := by linarith
      nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - γ by linarith) hΦ0]
    · intro z
      refine (hL8 z).trans (mul_le_mul_of_nonneg_right ?_ (W61A.lam_nonneg P z))
      rw [div_le_div_iff_of_pos_right hκ]
      norm_num
  · -- the main case
    rw [not_or, not_lt, not_lt] at hsmall
    obtain ⟨hu, hv⟩ := hsmall
    have hnc : NoConc par A W P' := by
      rcases hcls with h | h | h
      · exact absurd h (not_lt.2 hu)
      · exact absurd h (not_lt.2 hv)
      · exact h
    have hP' : Adm A W r P' := by
      unfold Adm at *
      rw [hΩ, hω]
      exact hP
    obtain ⟨mx, Q, hmI, hmP, hacc, hmL, hmadm⟩ :=
      W61A.main_case (W61A.Ctx.mk hf0 hf hg0 htor hA hW hr₁ hr₂ hP' hnc hu hv)
    have hζ := W61A.exp_zeta_le par P' hu hv
    refine ⟨rr.append mx, ?_, ?_, ?_, ?_⟩
    · have h := Round.FragI.append hI hmI
      rw [sub_add_cancel] at h
      refine W61A.fragI_mono h ?_
      have hc3 : c3 = 1 / 10000 := rfl
      rw [hc3] at hζ
      nlinarith [mul_le_mul_of_nonneg_left hΦ'le hη.le]
    · have h := Round.FragP.append (r₁ := rr) (x₁ := ∑ ν, rr.b ν * (rr.child ν).Phi)
        (le_refl _) hmP
      have h2 := hacc _ P.Phi hS₁ hΦ
      refine W61A.fragP_mono h (h2.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) hΦ0
    · have h := Round.FragL.append hLr hmL
      rw [← hΛ] at h
      refine W61A.fragL_mono h fun z => ?_
      have h1 := stepL_budget hκ par.hκ1
      have h2 := W61A.lam_nonneg P' z
      rw [hΛ] at h2 ⊢
      nlinarith
    · rintro (ν | ν)
      · exact hadmr ν
      · exact hmadm ν

end BasecaseSetup
end MultilinearJumps

end
