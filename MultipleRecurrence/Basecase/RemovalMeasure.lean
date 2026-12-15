module

public import MultipleRecurrence.Basecase.RemovalShift

/-! # The measure bound for the removal children

`removal_measure_bound`: the removal children of one side contribute at most `4/κ · Λ_B` to the
pointwise measure inequality (paper, "The pointwise measure bound"). The proof applies the counting
lemma `sum_le_indicator` of `MeasureBounds` to the translate of the smoothing measure, once per
removed weight (`single_bound`), and sums over the disjoint removed weights (`removal_core`). -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]
namespace W56A
open W55B.Measure

lemma sum_shift_conv (F H : ZMod N → ℝ) (d : ZMod N) :
    ∑ q, conv F H (q + d) = ∑ q, conv F H q :=
  Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)

lemma plus_ne (Ω' : Finset (ZMod N)) {ω' : ℝ} (hω' : 0 < ω') :
    (bohrPlus Creg Ω' ω').Nonempty := by
  refine ⟨0, BohrRegular.zero_mem_bohrSet _ ?_⟩
  have : (0 : ℝ) ≤ 1 / (Creg * (Ω'.card : ℝ)) := by unfold Creg; positivity
  positivity

/-- A shifted two-fold smoothing measure, summed against the indicator of `B⁺`. -/
lemma shift_indicator (par : Par) (A W : ℝ) {Ω : Finset (ZMod N)} {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hΩ : Ω.Nonempty) {Ω' : Finset (ZMod N)} {ω' : ℝ}
    (hperm : PermittedAt par A W Ω ω₀ Ω' ω') {d : ZMod N} (hd : d ∈ bohrSet N Ω' ω') (w : ZMod N) :
    ∑ b' ∈ bohrSet N Ω ω₀,
      conv (unifMeas (bohrPlus Creg Ω' ω')) (unifMeas (bohrPlus Creg Ω' ω')) (w - b' + d) ≤
      if w ∈ bohrPlus Creg Ω ω₀ then 1 else 0 := by
  obtain ⟨hne, hω'0, -, -, hsub, hplus, -, -⟩ := hperm
  set m := unifMeas (bohrPlus Creg Ω' ω') with hm
  have hτ : 0 < 1 / (Creg * (Ω.card : ℝ)) := by
    have := hΩ.card_pos; unfold Creg; positivity
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  have key := sum_le_indicator (Ω := Ω) (ω := ω₀) (fun q => conv m m (q + d))
    (fun q => Facts.conv_nonneg (Facts.unifMeas_nonneg _) (Facts.unifMeas_nonneg _) _)
    (by
      rw [sum_shift_conv, Facts.sum_conv, hm, Facts.sum_unifMeas (plus_ne Ω' hω'0), one_mul])
    (by
      intro q hq
      have hq' : conv m m (q + d) ≠ 0 := hq
      rw [hm, conv_unif_eq] at hq'
      have h1 : q + d ∈ bohrSet N Ω (1 / (Creg * Ω.card) * par.ζ / 50 * ω₀ +
          1 / (Creg * Ω.card) * par.ζ / 50 * ω₀) :=
        muA_supp (fun e he => hplus he) le_rfl _ hq'
      have h2 : -d ∈ bohrSet N Ω (1 / (Creg * Ω.card) * par.ζ / 100 * ω₀) :=
        BohrRegular.neg_mem_bohrSet Ω (hsub hd)
      have h3 := bohrSet_add_subset N Ω _ h1 _ h2
      rw [show q + d + -d = q by abel] at h3
      refine BohrRegular.bohrSet_mono Ω ?_ h3
      generalize 1 / (Creg * (Ω.card : ℝ)) = τ at hτ ⊢ h3
      have h4 : 0 ≤ τ * ω₀ := by positivity
      have h5 : 0 ≤ τ * ω₀ * (1 - par.ζ) := mul_nonneg h4 (by linarith)
      nlinarith) w
  simpa using key


lemma count_bound {Ω : Finset (ZMod N)} {ω : ℝ} (hΩ : Ω.Nonempty) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hreg : IsRegularBohr Creg N Ω ω) (w : ZMod N) :
    ((bohrSet N Ω ω).card : ℝ)⁻¹ ^ 2 *
      ∑ b ∈ bohrSet N Ω ω, (if w - b ∈ bohrPlus Creg Ω ω then (1 : ℝ) else 0) ≤
      4 * conv (unifMeas (bohrPlus Creg Ω ω)) (unifMeas (bohrPlus Creg Ω ω)) w := by
  classical
  have hC : (0 : ℝ) < Creg := by unfold Creg; norm_num
  have h2 := (regular_translation_bound Creg hC N Ω hΩ ω hω0 hω1 hreg).1
  have hBpos : (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω hω0.le
  have hBpl : bohrSet N Ω ω ⊆ bohrPlus Creg Ω ω := by
    refine BohrRegular.bohrSet_mono Ω ?_
    have : (0 : ℝ) ≤ 1 / (Creg * Ω.card) := by positivity
    nlinarith
  have hBp : (0 : ℝ) < (bohrPlus Creg Ω ω).card := by
    exact_mod_cast Finset.card_pos.2 ⟨0, hBpl (BohrRegular.zero_mem_bohrSet Ω hω0.le)⟩
  rw [conv_plus_eq]
  set B := bohrSet N Ω ω
  set Bp := bohrPlus Creg Ω ω
  have h2' : (Bp.card : ℝ) ≤ 2 * B.card := h2
  calc (B.card : ℝ)⁻¹ ^ 2 * ∑ b ∈ B, (if w - b ∈ Bp then (1 : ℝ) else 0)
      ≤ (B.card : ℝ)⁻¹ ^ 2 * ∑ b ∈ Bp, (if w - b ∈ Bp then (1 : ℝ) else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hBpl (fun _ _ _ => by positivity)
    _ ≤ 4 * ((Bp.card : ℝ)⁻¹ ^ 2 * ∑ b ∈ Bp, (if w - b ∈ Bp then (1 : ℝ) else 0)) := by
        have hs : 0 ≤ ∑ b ∈ Bp, (if w - b ∈ Bp then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by positivity
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hs
        have h3 : (B.card : ℝ)⁻¹ ≤ 2 * (Bp.card : ℝ)⁻¹ := by
          rw [show 2 * (Bp.card : ℝ)⁻¹ = ((Bp.card : ℝ) / 2)⁻¹ by field_simp]
          exact inv_anti₀ (by positivity) (by linarith)
        calc (B.card : ℝ)⁻¹ ^ 2 ≤ (2 * (Bp.card : ℝ)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h3 2
          _ = 4 * (Bp.card : ℝ)⁻¹ ^ 2 := by ring

/-- The measure bound for a single removed weight. -/
lemma single_bound (par : Par) (A W : ℝ) {Ω : Finset (ZMod N)} {ω : ℝ} (hΩ : Ω.Nonempty)
    (hω0 : 0 < ω) (yB : ZMod N) {Ω' : Finset (ZMod N)} {ω' : ℝ} {xk : ZMod N}
    (H : ZMod N → ℝ) (hperm : PermittedAt par A W Ω ω Ω' ω') (hH0 : ∀ x, 0 ≤ H x)
    (hsupp : ∀ x, x ∉ cell Ω' ω' xk → H x = 0)
    (hmass : par.κ * (bohrSet N Ω' ω').card ≤ ∑ x, H x) (z : ZMod N) :
    par.κ * (((bohrSet N Ω' ω').card / (bohrSet N Ω ω).card : ℝ) *
      avg (cell Ω ω yB) (fun yc => conv (conv (pointMass (xk + yc))
        (unifMeas (bohrPlus Creg Ω' ω'))) (unifMeas (bohrPlus Creg Ω' ω')) z)) ≤
      ((bohrSet N Ω ω).card : ℝ)⁻¹ ^ 2 *
        ∑ x, H x * (if z - x - yB ∈ bohrPlus Creg Ω ω then 1 else 0) := by
  classical
  have hBpos : (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω hω0.le
  set B := bohrSet N Ω ω with hB
  set ρ : ZMod N → ℝ := fun x => if z - x - yB ∈ bohrPlus Creg Ω ω then 1 else 0 with hρ
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => by simp only [hρ]; split_ifs <;> norm_num
  set E := avg (cell Ω ω yB) (fun yc => conv (conv (pointMass (xk + yc))
      (unifMeas (bohrPlus Creg Ω' ω'))) (unifMeas (bohrPlus Creg Ω' ω')) z) with hE
  have hE0 : 0 ≤ E := Facts.avg_nonneg _ fun _ =>
    Facts.conv_nonneg (Facts.conv_nonneg (Facts.pointMass_nonneg _) (Facts.unifMeas_nonneg _))
      (Facts.unifMeas_nonneg _) _
  have hEx : ∀ x, H x ≠ 0 → E ≤ (B.card : ℝ)⁻¹ * ρ x := by
    intro x hx
    have hxc : x ∈ cell Ω' ω' xk := by
      by_contra h; exact hx (hsupp x h)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hxc
    have hEq : E = (B.card : ℝ)⁻¹ * ∑ b' ∈ B, conv (unifMeas (bohrPlus Creg Ω' ω'))
        (unifMeas (bohrPlus Creg Ω' ω'))
        ((z - (xk + d) - yB) - b' + d) := by
      rw [hE, avg_cell]
      unfold avg
      congr 1
      refine Finset.sum_congr rfl fun b' _ => ?_
      beta_reduce
      rw [conv_conv_pointMass]
      congr 1; ring
    rw [hEq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact shift_indicator par A W hω0 hΩ hperm hd _
  have h1 : ∀ x, H x * E ≤ H x * ((B.card : ℝ)⁻¹ * ρ x) := by
    intro x
    by_cases hx : H x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (hEx x hx) (hH0 x)
  have h2 : (∑ x, H x) * E ≤ (B.card : ℝ)⁻¹ * ∑ x, H x * ρ x := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc H x * E ≤ H x * ((B.card : ℝ)⁻¹ * ρ x) := h1 x
      _ = _ := by ring
  have h3 : par.κ * (bohrSet N Ω' ω').card * E ≤ (∑ x, H x) * E :=
    mul_le_mul_of_nonneg_right hmass hE0
  calc par.κ * (((bohrSet N Ω' ω').card / B.card : ℝ) * E)
      = (B.card : ℝ)⁻¹ * (par.κ * (bohrSet N Ω' ω').card * E) := by
        field_simp
    _ ≤ (B.card : ℝ)⁻¹ * ((B.card : ℝ)⁻¹ * ∑ x, H x * ρ x) :=
        mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
    _ = _ := by ring

/-- Core of the removal measure bound, for one side. -/
lemma removal_core (par : Par) (A W : ℝ) {Ω : Finset (ZMod N)} {ω : ℝ} (hΩ : Ω.Nonempty)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr Creg N Ω ω) (xB yB : ZMod N) {n : ℕ}
    (Ωk : Fin n → Finset (ZMod N)) (ωk : Fin n → ℝ) (xk : Fin n → ZMod N)
    (Hk : Fin n → ZMod N → ℝ)
    (hperm : ∀ k, PermittedAt par A W Ω ω (Ωk k) (ωk k))
    (hH0 : ∀ k x, 0 ≤ Hk k x)
    (hsupp : ∀ k x, x ∉ cell (Ωk k) (ωk k) (xk k) → Hk k x = 0)
    (hcell : ∀ k x, x ∉ cell Ω ω xB → Hk k x = 0) (hsum : ∀ x, ∑ k, Hk k x ≤ 1)
    (hmass : ∀ k, par.κ * (bohrSet N (Ωk k) (ωk k)).card ≤ ∑ x, Hk k x) (z : ZMod N) :
    ∑ k, ((bohrSet N (Ωk k) (ωk k)).card / (bohrSet N Ω ω).card : ℝ) *
      avg (cell Ω ω yB) (fun yc => conv (conv (pointMass (xk k + yc))
        (unifMeas (bohrPlus Creg (Ωk k) (ωk k)))) (unifMeas (bohrPlus Creg (Ωk k) (ωk k))) z) ≤
      4 / par.κ * conv (unifMeas (bohrPlus Creg Ω ω)) (unifMeas (bohrPlus Creg Ω ω))
        (z - (xB + yB)) := by
  classical
  have hκ := par.hκ0
  have hBpos : (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω hω0.le
  set B := bohrSet N Ω ω with hB
  set ρ : ZMod N → ℝ := fun x => if z - x - yB ∈ bohrPlus Creg Ω ω then 1 else 0 with hρ
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => by simp only [hρ]; split_ifs <;> norm_num
  have hsumk : par.κ * ∑ k, (((bohrSet N (Ωk k) (ωk k)).card / B.card : ℝ) *
      avg (cell Ω ω yB) (fun yc => conv (conv (pointMass (xk k + yc))
        (unifMeas (bohrPlus Creg (Ωk k) (ωk k)))) (unifMeas (bohrPlus Creg (Ωk k) (ωk k))) z)) ≤
      (B.card : ℝ)⁻¹ ^ 2 * ∑ b ∈ B, (if (z - (xB + yB)) - b ∈ bohrPlus Creg Ω ω then
        (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ =>
      single_bound par A W hΩ hω0 yB (Hk k) (hperm k) (hH0 k) (hsupp k) (hmass k) z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcellsum : ∑ x ∈ cell Ω ω xB, ρ x =
        ∑ b ∈ B, (if (z - (xB + yB)) - b ∈ bohrPlus Creg Ω ω then (1 : ℝ) else 0) := by
      unfold cell
      rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hρ]
      congr 2; ring
    rw [← hcellsum]
    calc ∑ x, ∑ k, Hk k x * ρ x = ∑ x ∈ cell Ω ω xB, ∑ k, Hk k x * ρ x := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          exact Finset.sum_eq_zero fun k _ => by rw [hcell k x hx, zero_mul]
      _ ≤ ∑ x ∈ cell Ω ω xB, ρ x := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.sum_mul]
          calc (∑ k, Hk k x) * ρ x ≤ 1 * ρ x :=
                mul_le_mul_of_nonneg_right (hsum x) (hρ0 x)
            _ = ρ x := one_mul _
  have hfin := (hsumk.trans (count_bound hΩ hω0 hω1 hreg (z - (xB + yB))))
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  linarith

end W56A

/-- (stepL) for the removal children of one side (paper L1302-L1303): `4Λ_B/κ`. The other side is
symmetric. `hmass` is the bound `mass(H_k) ≥ κ |C_k|` from `u ≥ κ`, `u₁ > K u`. -/
theorem removal_measure_bound (par : Par) (A W : ℝ) (P : CellPair Creg N) {n : ℕ}
    (Ωk : Fin n → Finset (ZMod N)) (ωk : Fin n → ℝ) (xk : Fin n → ZMod N)
    (Hk : Fin n → ZMod N → ℝ)
    (hperm : ∀ k, PermittedAt par A W P.Ω P.ω (Ωk k) (ωk k))
    (hH0 : ∀ k x, 0 ≤ Hk k x)
    (hsupp : ∀ k x, x ∉ cell (Ωk k) (ωk k) (xk k) → Hk k x = 0)
    (hcell : ∀ k x, x ∉ P.cell₁ → Hk k x = 0) (hsum : ∀ x, ∑ k, Hk k x ≤ 1)
    (hmass : ∀ k, par.κ * (bohrSet N (Ωk k) (ωk k)).card ≤ ∑ x, Hk k x) :
    ∀ z, ∑ k, ((bohrSet N (Ωk k) (ωk k)).card / (bohrSet N P.Ω P.ω).card : ℝ) *
      avg P.cell₂ (fun yc => conv (conv (pointMass (xk k + yc))
        (unifMeas (bohrPlus Creg (Ωk k) (ωk k)))) (unifMeas (bohrPlus Creg (Ωk k) (ωk k))) z) ≤
      4 / par.κ * P.Lam z := by
  intro z
  rw [W55B.Measure.Lam_eq]
  exact W56A.removal_core par A W P.nonempty P.ω_pos P.ω_le P.regular P.xB P.yB Ωk ωk xk Hk
    hperm hH0 hsupp hcell hsum hmass z

end BasecaseSetup
end MultilinearJumps

end
