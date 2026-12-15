module

public import MultipleRecurrence.Basecase.RemovalMeasure
public import MultipleRecurrence.Analysis.RemovalSteps
public import MultipleRecurrence.Analysis.LocalizePotential

/-! # One removal step

A single removal of a concentration on the first side (paper, "Removing concentrations"): the
restriction `H_*` of `H₁` to a cell `x₀ + C` of permitted shape on which `H₁` has mean `u₁ > K u` is
removed, and the second sample is replaced by a uniform center in `y_B + B` plus a uniform
`C`-sample. The children are the pairs `(x₀ + C, y_B + ν + C)`, `ν ∈ B`, with coefficients
`|C|/|B|²`. The step lemma `removal_step` gives the integral error (`step_err`, regularity of `B`),
the potential drop (`step_drop`, `removal_step_potential_drop`, concavity through
`expect_rpow_quarter_le`) and the measure bound (`step_L`, `single_bound`). The second side is
obtained by swapping the roles of the two cells (`swapPair`). Helpers live in `W56A`. -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]
namespace W56A
open W55B.Measure
set_option linter.unusedSectionVars false

/-- Swap the two sides of a cell pair. -/
def swapPair {C : ℝ} (P : CellPair C N) : CellPair C N where
  C_pos := P.C_pos
  Ω := P.Ω
  ω := P.ω
  xB := P.yB
  yB := P.xB
  H₁ := P.H₂
  H₂ := P.H₁
  nonempty := P.nonempty
  ω_pos := P.ω_pos
  ω_le := P.ω_le
  regular := P.regular
  H₁_mem := P.H₂_mem
  H₂_mem := P.H₁_mem
  H₁_supp := P.H₂_supp
  H₂_supp := P.H₁_supp

lemma swapPair_I {C : ℝ} (P : CellPair C N) (a : ZMod N → ℝ) :
    (swapPair P).I a = P.I a := by
  unfold CellPair.I
  change avg P.cell₂ (fun x => avg P.cell₁ fun y => P.H₂ x * P.H₁ y * a (x + y)) = _
  rw [avg_comm]
  congr 1; funext x; congr 1; funext y
  rw [add_comm y x]; ring

lemma swapPair_Phi {C : ℝ} (P : CellPair C N) : (swapPair P).Phi = P.Phi := by
  unfold CellPair.Phi
  change (P.v * P.u) ^ CellPair.theta = _
  rw [mul_comm]

lemma swapPair_Lam {C : ℝ} (P : CellPair C N) (z : ZMod N) : (swapPair P).Lam z = P.Lam z := by
  unfold CellPair.Lam
  change conv (conv (pointMass (P.yB + P.xB)) _) _ z = _
  rw [add_comm]
  rfl

lemma Kc_gt : 2 < CellPair.theta * Kc ^ (1 - CellPair.theta) := by
  unfold CellPair.theta Kc
  have h1 : (20 : ℝ) ^ ((1 : ℝ) - 1 / 4) = (20 : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
  rw [h1]
  have h2 : ((20 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 8000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hcon
  push Not at hcon
  have h3 : (20 : ℝ) ^ ((3 : ℝ) / 4) ≤ 8 := by linarith
  have h4 : 0 ≤ (20 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have := pow_le_pow_left₀ h4 h3 4
  rw [h2] at this
  norm_num at this

lemma one_le_Kc : 1 ≤ Kc := by unfold Kc; norm_num


/-- Restriction of a weight to a set. -/
def restr (S : Finset (ZMod N)) (H : ZMod N → ℝ) : ZMod N → ℝ := fun x => if x ∈ S then H x else 0

lemma card_cell (Ω : Finset (ZMod N)) (ω : ℝ) (x : ZMod N) :
    (cell Ω ω x).card = (bohrSet N Ω ω).card :=
  Finset.card_image_of_injective _ (add_right_injective x)

lemma restr_nonneg {S : Finset (ZMod N)} {H : ZMod N → ℝ} (h : ∀ x, 0 ≤ H x) (x : ZMod N) :
    0 ≤ restr S H x := by unfold restr; split_ifs <;> simp [h x]

lemma restr_le {S : Finset (ZMod N)} {H : ZMod N → ℝ} (h : ∀ x, 0 ≤ H x) (x : ZMod N) :
    restr S H x ≤ H x := by unfold restr; split_ifs <;> simp [h x]

lemma restr_of_mem {S : Finset (ZMod N)} {H : ZMod N → ℝ} {x : ZMod N} (h : x ∈ S) :
    restr S H x = H x := by unfold restr; simp [h]

lemma restr_of_not_mem {S : Finset (ZMod N)} {H : ZMod N → ℝ} {x : ZMod N} (h : x ∉ S) :
    restr S H x = 0 := by unfold restr; simp [h]

lemma sum_restr (S : Finset (ZMod N)) (H : ZMod N → ℝ) :
    ∑ x, restr S H x = ∑ x ∈ S, H x := by
  unfold restr
  rw [← Finset.sum_filter]
  congr 1; ext x; simp

/-- The child pair of a removal: cells `x₀ + C` and `y₀ + C`, weights restricted to them. -/
noncomputable def childPair (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ}
    (hne : Ω'.Nonempty)
    (h0 : 0 < ω') (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω') (x₀ y₀ : ZMod N) :
    CellPair Creg N where
  C_pos := P.C_pos
  Ω := Ω'
  ω := ω'
  xB := x₀
  yB := y₀
  H₁ := restr (cell Ω' ω' x₀) P.H₁
  H₂ := restr (cell Ω' ω' y₀) P.H₂
  nonempty := hne
  ω_pos := h0
  ω_le := h1
  regular := hreg
  H₁_mem := fun x => ⟨restr_nonneg (fun x => (P.H₁_mem x).1) x,
    (restr_le (fun x => (P.H₁_mem x).1) x).trans (P.H₁_mem x).2⟩
  H₂_mem := fun x => ⟨restr_nonneg (fun x => (P.H₂_mem x).1) x,
    (restr_le (fun x => (P.H₂_mem x).1) x).trans (P.H₂_mem x).2⟩
  H₁_supp := fun _ hx => restr_of_not_mem hx
  H₂_supp := fun _ hx => restr_of_not_mem hx

/-- The round of one removal step: children indexed by the centers `y_B + ν`, `ν ∈ B`. -/
noncomputable def stepRound (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ}
    (hne : Ω'.Nonempty) (h0 : 0 < ω') (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω')
    (x₀ : ZMod N) : Round Creg N where
  ι := ↥(bohrSet N P.Ω P.ω)
  fin := inferInstance
  b := fun _ => ((bohrSet N Ω' ω').card : ℝ) / ((bohrSet N P.Ω P.ω).card : ℝ) ^ 2
  b_nonneg := fun _ => by positivity
  child := fun ν => childPair P hne h0 h1 hreg x₀ (P.yB + ν)
  σ := fun _ => 0
  σ_nonneg := fun _ => le_rfl

lemma sum_cell_le (Ω : Finset (ZMod N)) (ω : ℝ) (c : ZMod N) {F : ZMod N → ℝ}
    (hF : ∀ x, 0 ≤ F x) :
    ∑ ν ∈ bohrSet N Ω ω, F (c + ν) ≤ ∑ x, F x := by
  have : ∑ ν ∈ bohrSet N Ω ω, F (c + ν) = ∑ y ∈ (bohrSet N Ω ω).image (c + ·), F y :=
    (Finset.sum_image (fun a _ b _ h => add_left_cancel h)).symm
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hF x


lemma card_bohr_pos (Ω : Finset (ZMod N)) {ω : ℝ} (h : 0 < ω) :
    (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω h.le

lemma sum_restr_cell (Ω' : Finset (ZMod N)) {ω' : ℝ} (h0 : 0 < ω') (x₀ : ZMod N)
    (H : ZMod N → ℝ) :
    ∑ x, restr (cell Ω' ω' x₀) H x = ((bohrSet N Ω' ω').card : ℝ) * avg (cell Ω' ω' x₀) H := by
  rw [sum_restr]
  unfold avg
  rw [card_cell]
  have := (card_bohr_pos Ω' h0).ne'
  field_simp

lemma avg_restr_cell₁ (P : CellPair Creg N) (S : Finset (ZMod N)) :
    avg P.cell₁ (restr S P.H₁) = ((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ * ∑ x, restr S P.H₁ x := by
  unfold avg
  rw [show P.cell₁.card = (bohrSet N P.Ω P.ω).card from card_cell _ _ _]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  unfold restr; split_ifs <;> simp [P.H₁_supp x hx]

lemma avg_restr_cell₂ (P : CellPair Creg N) (S : Finset (ZMod N)) :
    avg P.cell₂ (restr S P.H₂) = ((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ * ∑ x, restr S P.H₂ x := by
  unfold avg
  rw [show P.cell₂.card = (bohrSet N P.Ω P.ω).card from card_cell _ _ _]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  unfold restr; split_ifs <;> simp [P.H₂_supp x hx]

lemma childPair_u (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ} (hne : Ω'.Nonempty)
    (h0 : 0 < ω') (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω') (x₀ y₀ : ZMod N) :
    (childPair P hne h0 h1 hreg x₀ y₀).u = avg (cell Ω' ω' x₀) P.H₁ := by
  unfold CellPair.u
  change avg (cell Ω' ω' x₀) (restr (cell Ω' ω' x₀) P.H₁) = _
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun x hx => restr_of_mem hx

lemma childPair_v (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ} (hne : Ω'.Nonempty)
    (h0 : 0 < ω') (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω') (x₀ y₀ : ZMod N) :
    (childPair P hne h0 h1 hreg x₀ y₀).v = avg (cell Ω' ω' y₀) P.H₂ := by
  unfold CellPair.v
  change avg (cell Ω' ω' y₀) (restr (cell Ω' ω' y₀) P.H₂) = _
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun x hx => restr_of_mem hx

/-- The second means of the children average to at most `v` (zero extension). -/
lemma sum_child_v (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ} (h0 : 0 < ω') :
    ∑ ν ∈ bohrSet N P.Ω P.ω, avg (cell Ω' ω' (P.yB + ν)) P.H₂ ≤
      ((bohrSet N P.Ω P.ω).card : ℝ) * P.v := by
  have hC := card_bohr_pos Ω' h0
  have hB := card_bohr_pos P.Ω P.ω_pos
  have h2 : ∀ ν, avg (cell Ω' ω' (P.yB + ν)) P.H₂ =
      ((bohrSet N Ω' ω').card : ℝ)⁻¹ * ∑ t ∈ bohrSet N Ω' ω', P.H₂ (P.yB + ν + t) := by
    intro ν
    rw [W55B.Measure.avg_cell]
    rfl
  simp_rw [h2]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ y, P.H₂ y = ((bohrSet N P.Ω P.ω).card : ℝ) * P.v := by
    have : ∑ y, P.H₂ y = ∑ y ∈ P.cell₂, P.H₂ y :=
      (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => P.H₂_supp x hx).symm
    rw [this]
    unfold CellPair.v avg
    rw [show P.cell₂.card = (bohrSet N P.Ω P.ω).card from card_cell _ _ _]
    field_simp
  calc ((bohrSet N Ω' ω').card : ℝ)⁻¹ * ∑ t ∈ bohrSet N Ω' ω', ∑ ν ∈ bohrSet N P.Ω P.ω,
        P.H₂ (P.yB + ν + t)
      ≤ ((bohrSet N Ω' ω').card : ℝ)⁻¹ * ∑ _t ∈ bohrSet N Ω' ω',
          ((bohrSet N P.Ω P.ω).card : ℝ) * P.v := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
        rw [← hsum]
        have := sum_cell_le P.Ω P.ω (P.yB + t) (F := P.H₂) (fun x => (P.H₂_mem x).1)
        calc ∑ ν ∈ bohrSet N P.Ω P.ω, P.H₂ (P.yB + ν + t)
            = ∑ ν ∈ bohrSet N P.Ω P.ω, P.H₂ (P.yB + t + ν) :=
              Finset.sum_congr rfl fun ν _ => by rw [add_right_comm, add_assoc]
          _ ≤ _ := this
    _ = ((bohrSet N P.Ω P.ω).card : ℝ) * P.v := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp


/-- The integrated removed weight against `a`, as a function of the second sample. -/
def Fs (P : CellPair Creg N) (a : ZMod N → ℝ) (S : Finset (ZMod N)) (y : ZMod N) : ℝ :=
  ∑ x, restr S P.H₁ x * P.H₂ y * a (x + y)

lemma childPair_I (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ} (hne : Ω'.Nonempty)
    (h0 : 0 < ω') (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω') (x₀ y₀ : ZMod N)
    (a : ZMod N → ℝ) :
    (childPair P hne h0 h1 hreg x₀ y₀).I a =
      ((bohrSet N Ω' ω').card : ℝ)⁻¹ * avg (cell Ω' ω' y₀) (Fs P a (cell Ω' ω' x₀)) := by
  unfold CellPair.I
  change avg (cell Ω' ω' x₀) (fun x => avg (cell Ω' ω' y₀) (fun y =>
    restr (cell Ω' ω' x₀) P.H₁ x * restr (cell Ω' ω' y₀) P.H₂ y * a (x + y))) = _
  have h1' : ∀ x, avg (cell Ω' ω' y₀) (fun y =>
      restr (cell Ω' ω' x₀) P.H₁ x * restr (cell Ω' ω' y₀) P.H₂ y * a (x + y)) =
      avg (cell Ω' ω' y₀) (fun y => restr (cell Ω' ω' x₀) P.H₁ x * P.H₂ y * a (x + y)) := by
    intro x
    unfold avg
    congr 1
    exact Finset.sum_congr rfl fun y hy => by beta_reduce; rw [restr_of_mem hy]
  simp_rw [h1']
  rw [avg_comm, ← avg_const_mul']
  congr 1; funext y
  unfold avg Fs
  rw [card_cell]
  congr 1
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
    rw [restr_of_not_mem hx]; ring

lemma reweight_I_diff (P : CellPair Creg N) (S : Finset (ZMod N)) (a : ZMod N → ℝ)
    (h₁ : ∀ x, 0 ≤ P.H₁ x - restr S P.H₁ x ∧ P.H₁ x - restr S P.H₁ x ≤ P.H₁ x)
    (h₂ : ∀ y, 0 ≤ P.H₂ y ∧ P.H₂ y ≤ P.H₂ y) :
    P.I a - (P.reweight (fun x => P.H₁ x - restr S P.H₁ x) P.H₂ h₁ h₂).I a =
      ((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ * avg P.cell₂ (Fs P a S) := by
  unfold CellPair.I
  change avg P.cell₁ (fun x => avg P.cell₂ fun y => P.H₁ x * P.H₂ y * a (x + y)) -
    avg P.cell₁ (fun x => avg P.cell₂ fun y =>
      (P.H₁ x - restr S P.H₁ x) * P.H₂ y * a (x + y)) = _
  rw [avg_sub']
  have e1 : ∀ x, avg P.cell₂ (fun y => P.H₁ x * P.H₂ y * a (x + y)) -
      avg P.cell₂ (fun y => (P.H₁ x - restr S P.H₁ x) * P.H₂ y * a (x + y)) =
      avg P.cell₂ (fun y => restr S P.H₁ x * P.H₂ y * a (x + y)) := by
    intro x
    rw [avg_sub']
    congr 1; funext y; ring
  simp_rw [e1]
  rw [avg_comm, ← avg_const_mul']
  congr 1; funext y
  unfold avg Fs
  rw [show P.cell₁.card = (bohrSet N P.Ω P.ω).card from card_cell _ _ _]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [show restr S P.H₁ x = 0 by unfold restr; split_ifs <;> simp [P.H₁_supp x hx]]; ring


/-- The pair after removing the restriction of the first weight to `S`. -/
noncomputable def remPair (P : CellPair Creg N) (S : Finset (ZMod N)) : CellPair Creg N :=
  P.reweight (fun x => P.H₁ x - restr S P.H₁ x) P.H₂
    (fun x => ⟨sub_nonneg.2 (restr_le (fun x => (P.H₁_mem x).1) x),
      sub_le_self _ (restr_nonneg (fun x => (P.H₁_mem x).1) x)⟩)
    (fun y => ⟨(P.H₂_mem y).1, le_rfl⟩)

lemma remPair_I (P : CellPair Creg N) (S : Finset (ZMod N)) (a : ZMod N → ℝ) :
    P.I a - (remPair P S).I a =
      ((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ * avg P.cell₂ (Fs P a S) :=
  reweight_I_diff P S a _ _

lemma remPair_v (P : CellPair Creg N) (S : Finset (ZMod N)) : (remPair P S).v = P.v := rfl

lemma remPair_u (P : CellPair Creg N) (S : Finset (ZMod N)) :
    (remPair P S).u = P.u - avg P.cell₁ (restr S P.H₁) := by
  unfold CellPair.u
  change avg P.cell₁ (fun x => P.H₁ x - restr S P.H₁ x) = _
  rw [← avg_sub']

lemma avg_restr_le_u (P : CellPair Creg N) (S : Finset (ZMod N)) :
    avg P.cell₁ (restr S P.H₁) ≤ P.u :=
  Facts.avg_mono _ fun x => restr_le (fun x => (P.H₁_mem x).1) x

lemma avg_restr_eq (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ} (h0 : 0 < ω')
    (x₀ : ZMod N) :
    avg P.cell₁ (restr (cell Ω' ω' x₀) P.H₁) =
      ((bohrSet N Ω' ω').card : ℝ) / (bohrSet N P.Ω P.ω).card * avg (cell Ω' ω' x₀) P.H₁ := by
  rw [avg_restr_cell₁, sum_restr_cell Ω' h0]
  ring

lemma step_potential (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ} (hne : Ω'.Nonempty)
    (h0 : 0 < ω') (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω') (x₀ : ZMod N)
    (hu0 : 0 < P.u) (hv0 : 0 < P.v) (hviol : Kc * P.u < avg (cell Ω' ω' x₀) P.H₁) :
    2 * ∑ ν, (stepRound P hne h0 h1 hreg x₀).b ν * ((stepRound P hne h0 h1 hreg x₀).child ν).Phi +
      (remPair P (cell Ω' ω' x₀)).Phi ≤ P.Phi := by
  classical
  set B := bohrSet N P.Ω P.ω with hB
  set C := bohrSet N Ω' ω' with hC
  set u₁ := avg (cell Ω' ω' x₀) P.H₁ with hu₁
  have hnB := card_bohr_pos P.Ω P.ω_pos
  have hnC := card_bohr_pos Ω' h0
  have hu₁0 : 0 < u₁ := lt_of_le_of_lt (by nlinarith [one_le_Kc]) hviol
  have hBne : B.Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet _ P.ω_pos.le⟩
  set b : ℝ := (C.card : ℝ) / B.card with hb
  have hb0 : 0 < b := by positivity
  have hbu : b * u₁ ≤ P.u := by
    have := avg_restr_le_u P (cell Ω' ω' x₀)
    rwa [avg_restr_eq P h0] at this
  have hdrop := removal_step_potential_drop (θ := CellPair.theta) (K := Kc) (u := P.u) (u₁ := u₁)
    (v := P.v) (b := b) (by unfold CellPair.theta; norm_num) (by unfold CellPair.theta; norm_num)
    Kc_gt one_le_Kc hu0 hviol hv0 hb0 hbu
  -- the children
  have hsum : ∑ ν, (stepRound P hne h0 h1 hreg x₀).b ν *
      ((stepRound P hne h0 h1 hreg x₀).child ν).Phi =
      b * ∑ ν : ↥B, (B.card : ℝ)⁻¹ *
        (u₁ * avg (cell Ω' ω' (P.yB + ν)) P.H₂) ^ ((1 : ℝ) / 4) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (ν : ↥B) _ => ?_
    change (C.card : ℝ) / (B.card : ℝ) ^ 2 *
        ((childPair P hne h0 h1 hreg x₀ (P.yB + ν)).u *
          (childPair P hne h0 h1 hreg x₀ (P.yB + ν)).v) ^ CellPair.theta = _
    rw [childPair_u, childPair_v]
    change _ = b * ((B.card : ℝ)⁻¹ * (u₁ * avg (cell Ω' ω' (P.yB + ν)) P.H₂) ^ ((1 : ℝ) / 4))
    rw [hb]
    have : (C.card : ℝ) / (B.card : ℝ) ^ 2 = (C.card : ℝ) / B.card * (B.card : ℝ)⁻¹ := by
      field_simp
    change (C.card : ℝ) / (B.card : ℝ) ^ 2 * (u₁ * avg (cell Ω' ω' (P.yB + ν)) P.H₂) ^
      ((1 : ℝ) / 4) = _
    rw [this]; ring
  have : Nonempty ↥B := ⟨⟨0, BohrRegular.zero_mem_bohrSet _ P.ω_pos.le⟩⟩
  have hne' : (Finset.univ : Finset ↥B).Nonempty := Finset.univ_nonempty
  have key := expect_rpow_quarter_le (Finset.univ : Finset ↥B) hne'
    (fun _ => (B.card : ℝ)⁻¹) (fun _ => u₁)
    (fun ν => avg (cell Ω' ω' (P.yB + ν)) P.H₂)
    (fun _ _ => by positivity) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp)
    (fun _ _ => hu₁0.le)
    (fun ν _ => Facts.avg_nonneg _ fun x => (P.H₂_mem x).1)
    (u₀ := u₁) (v₀ := P.v)
    (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      refine le_of_eq ?_
      field_simp)
    (by
      have h := sum_child_v P h0 (Ω' := Ω')
      have h2 : ∑ ν : ↥B, (B.card : ℝ)⁻¹ * avg (cell Ω' ω' (P.yB + ν)) P.H₂ =
          (B.card : ℝ)⁻¹ * ∑ ν ∈ B, avg (cell Ω' ω' (P.yB + ν)) P.H₂ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_coe_sort B (fun ν => avg (cell Ω' ω' (P.yB + ν)) P.H₂)
      change ∑ ν : ↥B, (B.card : ℝ)⁻¹ * avg (cell Ω' ω' (P.yB + ν)) P.H₂ ≤ P.v
      rw [h2]
      calc (B.card : ℝ)⁻¹ * ∑ ν ∈ B, avg (cell Ω' ω' (P.yB + ν)) P.H₂
          ≤ (B.card : ℝ)⁻¹ * ((B.card : ℝ) * P.v) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = P.v := by field_simp)
  have hΦ₁ : (remPair P (cell Ω' ω' x₀)).Phi =
      ((P.u - b * u₁) * P.v) ^ ((1 : ℝ) / 4) := by
    unfold CellPair.Phi
    rw [remPair_u, remPair_v, avg_restr_eq P h0]
    rfl
  have hΦ : P.Phi = (P.u * P.v) ^ ((1 : ℝ) / 4) := rfl
  rw [hΦ₁, hΦ, hsum]
  change _ ≤ (P.u * P.v) ^ ((1 : ℝ) / 4) at hdrop ⊢
  have hbk : b * ∑ ν : ↥B, (B.card : ℝ)⁻¹ * (u₁ * avg (cell Ω' ω' (P.yB + ν)) P.H₂) ^ ((1 : ℝ) / 4)
      ≤ b * (u₁ * P.v) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left key hb0.le
  have hdrop' : ((P.u - b * u₁) * P.v) ^ ((1 : ℝ) / 4) + 2 * (b * (u₁ * P.v) ^ ((1 : ℝ) / 4)) ≤
      (P.u * P.v) ^ ((1 : ℝ) / 4) := by
    have : CellPair.theta = (1 : ℝ) / 4 := rfl
    rw [this] at hdrop
    exact hdrop
  linarith


lemma Fs_bound (P : CellPair Creg N) {a : ZMod N → ℝ} {M : ℝ} (ha : ∀ z, |a z| ≤ M)
    {Ω' : Finset (ZMod N)} {ω' : ℝ} (x₀ : ZMod N) (y : ZMod N) :
    |Fs P a (cell Ω' ω' x₀) y| ≤ M * (bohrSet N Ω' ω').card := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha 0)
  unfold Fs
  calc |∑ x, restr (cell Ω' ω' x₀) P.H₁ x * P.H₂ y * a (x + y)|
      ≤ ∑ x, |restr (cell Ω' ω' x₀) P.H₁ x * P.H₂ y * a (x + y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, restr (cell Ω' ω' x₀) P.H₁ x * M := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_mul,
          abs_of_nonneg (restr_nonneg (S := cell Ω' ω' x₀) (fun x => (P.H₁_mem x).1) x),
          abs_of_nonneg (P.H₂_mem y).1]
        have h1 := (P.H₂_mem y).2
        have h2 := restr_nonneg (S := cell Ω' ω' x₀) (fun x => (P.H₁_mem x).1) x
        have h3 := ha (x + y)
        calc restr (cell Ω' ω' x₀) P.H₁ x * P.H₂ y * |a (x + y)|
            ≤ restr (cell Ω' ω' x₀) P.H₁ x * 1 * M := by gcongr
          _ = _ := by ring
    _ = (∑ x, restr (cell Ω' ω' x₀) P.H₁ x) * M := by rw [Finset.sum_mul]
    _ ≤ (bohrSet N Ω' ω').card * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        rw [sum_restr, ← card_cell Ω' ω' x₀]
        calc ∑ x ∈ cell Ω' ω' x₀, P.H₁ x ≤ ∑ _x ∈ cell Ω' ω' x₀, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => (P.H₁_mem x).2
          _ = _ := by simp
    _ = _ := by ring

lemma step_err (par : Par) (P : CellPair Creg N) {a : ZMod N → ℝ}
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b)
    {Ω' : Finset (ZMod N)} {ω' : ℝ} (hne : Ω'.Nonempty) (h0 : 0 < ω') (h1 : ω' ≤ 1)
    (hreg : IsRegularBohr Creg N Ω' ω')
    (hsub : bohrSet N Ω' ω' ⊆ bohrSet N P.Ω (1 / (Creg * P.Ω.card) * par.ζ / 100 * P.ω))
    (x₀ : ZMod N) :
    |(P.I a - (remPair P (cell Ω' ω' x₀)).I a) -
      ∑ ν, (stepRound P hne h0 h1 hreg x₀).b ν * ((stepRound P hne h0 h1 hreg x₀).child ν).I a| ≤
      ((bohrSet N Ω' ω').card : ℝ) / (bohrSet N P.Ω P.ω).card *
        (4 * (par.ζ / 100) * (3 * Real.exp par.b)) := by
  classical
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  set B := bohrSet N P.Ω P.ω with hB
  set C := bohrSet N Ω' ω' with hC
  set G := Fs P a (cell Ω' ω' x₀) with hG
  have hnB := card_bohr_pos P.Ω P.ω_pos
  have hnC := card_bohr_pos Ω' h0
  have hBne : B.Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet _ P.ω_pos.le⟩
  have hCne : C.Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet _ h0.le⟩
  set gB : ZMod N → ℝ := fun ν => G (P.yB + ν) with hgB
  have hgbd : ∀ ν, |gB ν| ≤ 3 * Real.exp par.b * C.card := fun ν => Fs_bound P ha x₀ _
  have hR : P.I a - (remPair P (cell Ω' ω' x₀)).I a = (B.card : ℝ)⁻¹ * avg B gB := by
    rw [remPair_I]
    unfold CellPair.cell₂
    rw [W55B.Measure.avg_cell]
  have hSig : ∑ ν, (stepRound P hne h0 h1 hreg x₀).b ν *
      ((stepRound P hne h0 h1 hreg x₀).child ν).I a =
      (B.card : ℝ)⁻¹ * avg C (fun t => avg B (fun ν => gB (ν + t))) := by
    rw [← avg_comm B C]
    have e1 : ∑ ν, (stepRound P hne h0 h1 hreg x₀).b ν *
        ((stepRound P hne h0 h1 hreg x₀).child ν).I a =
        ∑ ν ∈ B, (C.card : ℝ) / (B.card : ℝ) ^ 2 *
          (childPair P hne h0 h1 hreg x₀ (P.yB + ν)).I a :=
      Finset.sum_coe_sort B (fun ν => (C.card : ℝ) / (B.card : ℝ) ^ 2 *
          (childPair P hne h0 h1 hreg x₀ (P.yB + ν)).I a)
    rw [e1]
    unfold avg
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [childPair_I, W55B.Measure.avg_cell]
    have e2 : avg C (fun t => G (P.yB + ν + t)) = avg C (fun t => gB (ν + t)) := by
      unfold avg; congr 1
      exact Finset.sum_congr rfl fun t _ => by simp only [hgB, add_assoc]
    rw [e2]
    unfold avg
    field_simp
    rfl
  rw [hR, hSig, ← mul_sub]
  have hdiff : avg B gB - avg C (fun t => avg B (fun ν => gB (ν + t))) =
      avg C (fun t => avg B gB - avg B (fun ν => gB (ν + t))) := by
    rw [← avg_sub', avg_const' hCne]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 hnB)]
  have hb : |avg C (fun t => avg B gB - avg B (fun ν => gB (ν + t)))| ≤
      4 * (par.ζ / 100) * (3 * Real.exp par.b * C.card) := by
    refine (abs_avg_le' C _).trans ?_
    calc avg C (fun t => |avg B gB - avg B (fun ν => gB (ν + t))|)
        ≤ avg C (fun _ => 4 * (par.ζ / 100) * (3 * Real.exp par.b * C.card)) := by
          refine avg_mono_on fun t ht => ?_
          rw [abs_sub_comm]
          refine shift_regular P.nonempty P.ω_pos P.ω_le P.regular (t := par.ζ / 100)
            (by positivity) (by linarith) ?_ gB hgbd
          refine BohrRegular.bohrSet_mono P.Ω (le_of_eq (by ring)) (hsub ht)
      _ = _ := avg_const' hCne _
  calc (B.card : ℝ)⁻¹ * |avg C (fun t => avg B gB - avg B (fun ν => gB (ν + t)))|
      ≤ (B.card : ℝ)⁻¹ * (4 * (par.ζ / 100) * (3 * Real.exp par.b * C.card)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp


lemma step_drop (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ} (h0 : 0 < ω') (x₀ : ZMod N)
    (hu0 : 0 < P.u) (hv0 : 0 < P.v) (hviol : Kc * P.u < avg (cell Ω' ω' x₀) P.H₁) :
    (remPair P (cell Ω' ω' x₀)).Phi +
      2 * (((bohrSet N Ω' ω').card : ℝ) / (bohrSet N P.Ω P.ω).card *
        (avg (cell Ω' ω' x₀) P.H₁ * P.v) ^ CellPair.theta) ≤ P.Phi := by
  have hnB := card_bohr_pos P.Ω P.ω_pos
  have hnC := card_bohr_pos Ω' h0
  set u₁ := avg (cell Ω' ω' x₀) P.H₁ with hu₁
  have hu₁0 : 0 < u₁ := lt_of_le_of_lt (by nlinarith [one_le_Kc]) hviol
  set b : ℝ := ((bohrSet N Ω' ω').card : ℝ) / (bohrSet N P.Ω P.ω).card with hb
  have hb0 : 0 < b := by positivity
  have hbu : b * u₁ ≤ P.u := by
    have := avg_restr_le_u P (cell Ω' ω' x₀)
    rwa [avg_restr_eq P h0] at this
  have hdrop := removal_step_potential_drop (θ := CellPair.theta) (K := Kc) (u := P.u) (u₁ := u₁)
    (v := P.v) (b := b) (by unfold CellPair.theta; norm_num) (by unfold CellPair.theta; norm_num)
    Kc_gt one_le_Kc hu0 hviol hv0 hb0 hbu
  have hΦ₁ : (remPair P (cell Ω' ω' x₀)).Phi = ((P.u - b * u₁) * P.v) ^ CellPair.theta := by
    unfold CellPair.Phi
    rw [remPair_u, remPair_v, avg_restr_eq P h0]
  have hΦ : P.Phi = (P.u * P.v) ^ CellPair.theta := rfl
  rw [hΦ₁, hΦ]
  exact hdrop

lemma step_I (par : Par) (P : CellPair Creg N) {a : ZMod N → ℝ}
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b) (hu : par.κ ≤ P.u) (hv : par.κ ≤ P.v)
    {Ω' : Finset (ZMod N)} {ω' : ℝ} (hne : Ω'.Nonempty) (h0 : 0 < ω') (h1 : ω' ≤ 1)
    (hreg : IsRegularBohr Creg N Ω' ω')
    (hsub : bohrSet N Ω' ω' ⊆ bohrSet N P.Ω (1 / (Creg * P.Ω.card) * par.ζ / 100 * P.ω))
    (x₀ : ZMod N) (hviol : Kc * P.u < avg (cell Ω' ω' x₀) P.H₁) :
    P.I a - (remPair P (cell Ω' ω' x₀)).I a ≤
      ∑ ν, (stepRound P hne h0 h1 hreg x₀).b ν * ((stepRound P hne h0 h1 hreg x₀).child ν).I a +
        par.η / 10 * (P.Phi - (remPair P (cell Ω' ω' x₀)).Phi) := by
  have hκ := par.hκ0
  have hζ0 := par.hζ0
  have hη0 := par.hη0
  have hu0 : 0 < P.u := lt_of_lt_of_le hκ hu
  have hv0 : 0 < P.v := lt_of_lt_of_le hκ hv
  have herr := step_err par P ha hne h0 h1 hreg hsub x₀
  have hdrop := step_drop P h0 x₀ hu0 hv0 hviol
  have hnB := card_bohr_pos P.Ω P.ω_pos
  have hnC := card_bohr_pos Ω' h0
  set u₁ := avg (cell Ω' ω' x₀) P.H₁ with hu₁
  set b : ℝ := ((bohrSet N Ω' ω').card : ℝ) / (bohrSet N P.Ω P.ω).card with hb
  have hb0 : 0 < b := by positivity
  set x : ℝ := (u₁ * P.v) ^ CellPair.theta with hx
  have hu₁κ : par.κ ≤ u₁ := by nlinarith [one_le_Kc]
  have hθ0 : 0 ≤ CellPair.theta := by unfold CellPair.theta; norm_num
  -- lower bound for the potential drop
  have hy : par.κ ^ (2 * CellPair.theta) ≤ x := by
    have h1 : par.κ * par.κ ≤ u₁ * P.v := mul_le_mul hu₁κ hv hκ.le (hκ.le.trans hu₁κ)
    have h2 : (par.κ * par.κ) ^ CellPair.theta ≤ x := Real.rpow_le_rpow (by positivity) h1 hθ0
    have h3 : (par.κ * par.κ) ^ CellPair.theta = par.κ ^ (2 * CellPair.theta) := by
      rw [Real.mul_rpow hκ.le hκ.le, ← Real.rpow_add hκ]
      congr 1; ring
    rwa [h3] at h2
  have hy0 : 0 < par.κ ^ (2 * CellPair.theta) := Real.rpow_pos_of_pos hκ _
  have hE : Real.exp par.b * par.ζ ≤ c3 * par.η * par.κ ^ (2 * CellPair.theta) := by
    have h1 := mul_le_mul_of_nonneg_right par.hζη hy0.le
    have h2 : par.κ ^ (-(2 * CellPair.theta)) * par.κ ^ (2 * CellPair.theta) = 1 := by
      rw [Real.rpow_neg hκ.le]; exact inv_mul_cancel₀ hy0.ne'
    calc Real.exp par.b * par.ζ
        = Real.exp par.b * par.κ ^ (-(2 * CellPair.theta)) * par.ζ *
            par.κ ^ (2 * CellPair.theta) := by
          calc _ = Real.exp par.b * par.ζ * (par.κ ^ (-(2 * CellPair.theta)) *
                par.κ ^ (2 * CellPair.theta)) := by rw [h2]; ring
            _ = _ := by ring
      _ ≤ _ := h1
  have hc3 : c3 = 1 / 10000 := rfl
  have hE' : Real.exp par.b * par.ζ ≤ par.η * x / 10000 := by
    have : c3 * par.η * par.κ ^ (2 * CellPair.theta) ≤ par.η * x / 10000 := by
      rw [hc3]
      have := mul_le_mul_of_nonneg_left hy hη0.le
      nlinarith
    exact hE.trans this
  have h3 : b * (Real.exp par.b * par.ζ) ≤ b * (par.η * x / 10000) :=
    mul_le_mul_of_nonneg_left hE' hb0.le
  have hΦ : 2 * (b * x) ≤ P.Phi - (remPair P (cell Ω' ω' x₀)).Phi := by
    change _ ≤ _ at hdrop
    linarith
  have h4 : par.η / 10 * (2 * (b * x)) ≤ par.η / 10 * (P.Phi - (remPair P (cell Ω' ω' x₀)).Phi) :=
    mul_le_mul_of_nonneg_left hΦ (by positivity)
  have hbx : 0 ≤ b * x :=
    mul_nonneg hb0.le (Real.rpow_nonneg (mul_nonneg (hκ.le.trans hu₁κ) hv0.le) _)
  have h5 : b * (4 * (par.ζ / 100) * (3 * Real.exp par.b)) ≤ par.η / 10 * (2 * (b * x)) := by
    nlinarith [mul_nonneg hη0.le hbx]
  have := (abs_le.1 herr).2
  linarith


lemma remPair_H₁ (P : CellPair Creg N) (S : Finset (ZMod N)) (x : ZMod N) :
    P.H₁ x - (remPair P S).H₁ x = restr S P.H₁ x := by
  change P.H₁ x - (P.H₁ x - restr S P.H₁ x) = _
  ring

lemma step_L (par : Par) (A W : ℝ) (P : CellPair Creg N)
    {Ω' : Finset (ZMod N)} {ω' : ℝ} (hperm : PermittedAt par A W P.Ω P.ω Ω' ω')
    (hne : Ω'.Nonempty) (h0 : 0 < ω') (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω')
    (x₀ : ZMod N) (hu₁ : par.κ ≤ avg (cell Ω' ω' x₀) P.H₁) (z : ZMod N) :
    ∑ ν, (stepRound P hne h0 h1 hreg x₀).b ν * ((stepRound P hne h0 h1 hreg x₀).child ν).Lam z ≤
      par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 * ∑ x,
        (P.H₁ x - (remPair P (cell Ω' ω' x₀)).H₁ x) *
          (if z - x - P.yB ∈ bohrPlus Creg P.Ω P.ω then 1 else 0)) := by
  classical
  have hκ := par.hκ0
  have hnB := card_bohr_pos P.Ω P.ω_pos
  have hnC := card_bohr_pos Ω' h0
  have hsingle := single_bound par A W P.nonempty P.ω_pos P.yB (xk := x₀)
    (restr (cell Ω' ω' x₀) P.H₁) hperm (fun x => restr_nonneg (fun x => (P.H₁_mem x).1) x)
    (fun x hx => restr_of_not_mem hx)
    (by
      rw [sum_restr_cell Ω' h0]
      exact mul_comm par.κ _ ▸ mul_le_mul_of_nonneg_left hu₁ hnC.le) z
  have hX : ∑ ν, (stepRound P hne h0 h1 hreg x₀).b ν *
      ((stepRound P hne h0 h1 hreg x₀).child ν).Lam z =
      ((bohrSet N Ω' ω').card / (bohrSet N P.Ω P.ω).card : ℝ) *
      avg (cell P.Ω P.ω P.yB) (fun yc => conv (conv (pointMass (x₀ + yc))
        (unifMeas (bohrPlus Creg Ω' ω'))) (unifMeas (bohrPlus Creg Ω' ω')) z) := by
    have e1 : ∑ ν, (stepRound P hne h0 h1 hreg x₀).b ν *
        ((stepRound P hne h0 h1 hreg x₀).child ν).Lam z =
        ∑ ν ∈ bohrSet N P.Ω P.ω, ((bohrSet N Ω' ω').card : ℝ) / ((bohrSet N P.Ω P.ω).card : ℝ) ^ 2 *
          conv (conv (pointMass (x₀ + (P.yB + ν))) (unifMeas (bohrPlus Creg Ω' ω')))
            (unifMeas (bohrPlus Creg Ω' ω')) z :=
      Finset.sum_coe_sort (bohrSet N P.Ω P.ω) (fun ν => ((bohrSet N Ω' ω').card : ℝ) /
        ((bohrSet N P.Ω P.ω).card : ℝ) ^ 2 *
          conv (conv (pointMass (x₀ + (P.yB + ν))) (unifMeas (bohrPlus Creg Ω' ω')))
            (unifMeas (bohrPlus Creg Ω' ω')) z)
    rw [e1, W55B.Measure.avg_cell]
    unfold avg
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    field_simp
  rw [hX]
  simp_rw [remPair_H₁]
  rw [inv_mul_eq_div, le_div_iff₀ hκ]
  linarith


/-- One removal step on the first side (paper, "Removing concentrations"). -/
theorem removal_step (par : Par) (A W : ℝ) (P : CellPair Creg N) {a : ZMod N → ℝ}
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b) (hu : par.κ ≤ P.u) (hv : par.κ ≤ P.v)
    {Ω' : Finset (ZMod N)} {ω' : ℝ} (hperm : PermittedAt par A W P.Ω P.ω Ω' ω') {x₀ : ZMod N}
    (hviol : Kc * P.u < avg (cell Ω' ω' x₀) P.H₁) :
    ∃ (r : Round Creg N) (P₁ : CellPair Creg N),
      P₁.Ω = P.Ω ∧ P₁.ω = P.ω ∧ P₁.xB = P.xB ∧ P₁.yB = P.yB ∧
      (∀ x, 0 ≤ P₁.H₁ x ∧ P₁.H₁ x ≤ P.H₁ x) ∧ (∀ y, P₁.H₂ y = P.H₂ y) ∧
      (∀ x, P₁.H₁ x ≠ 0 → P.H₁ x ≠ 0) ∧ (∃ x, P.H₁ x ≠ 0 ∧ P₁.H₁ x = 0) ∧
      (∀ z, r.σ z = 0) ∧
      (∀ ν, ∃ Ω'' ω'', PermittedAt par A W P.Ω P.ω Ω'' ω'' ∧
        (r.child ν).Ω = Ω'' ∧ (r.child ν).ω = ω'') ∧
      P.I a - P₁.I a ≤ ∑ ν, r.b ν * (r.child ν).I a + par.η / 10 * (P.Phi - P₁.Phi) ∧
      2 * ∑ ν, r.b ν * (r.child ν).Phi + P₁.Phi ≤ P.Phi ∧
      ∀ z, ∑ ν, r.b ν * (r.child ν).Lam z ≤ par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 *
        ∑ x, (P.H₁ x - P₁.H₁ x) * (if z - x - P.yB ∈ bohrPlus Creg P.Ω P.ω then 1 else 0)) := by
  classical
  have hperm' := hperm
  obtain ⟨hne, h0, h1, hreg, hsub, hplus, hrank, hwid⟩ := hperm'
  have hκ := par.hκ0
  have hu0 : 0 < P.u := lt_of_lt_of_le hκ hu
  have hv0 : 0 < P.v := lt_of_lt_of_le hκ hv
  have hu₁κ : par.κ ≤ avg (cell Ω' ω' x₀) P.H₁ := by nlinarith [one_le_Kc]
  have hnC := card_bohr_pos Ω' h0
  have hu₁0 : 0 < avg (cell Ω' ω' x₀) P.H₁ := lt_of_lt_of_le hκ hu₁κ
  refine ⟨stepRound P hne h0 h1 hreg x₀, remPair P (cell Ω' ω' x₀), rfl, rfl, rfl, rfl,
    fun x => ⟨sub_nonneg.2 (restr_le (fun x => (P.H₁_mem x).1) x),
      sub_le_self _ (restr_nonneg (fun x => (P.H₁_mem x).1) x)⟩, fun y => rfl, ?_, ?_,
    fun z => rfl, fun ν => ⟨Ω', ω', hperm, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx hx0
    apply hx
    change P.H₁ x - restr (cell Ω' ω' x₀) P.H₁ x = 0
    have h1 := restr_nonneg (S := cell Ω' ω' x₀) (fun x => (P.H₁_mem x).1) x
    have h2 := restr_le (S := cell Ω' ω' x₀) (fun x => (P.H₁_mem x).1) x
    rw [hx0] at h2 ⊢
    linarith
  · by_contra hcon
    push Not at hcon
    have hz : ∀ x ∈ cell Ω' ω' x₀, P.H₁ x = 0 := by
      intro x hx
      by_contra hne0
      have := hcon x hne0
      apply this
      change P.H₁ x - restr (cell Ω' ω' x₀) P.H₁ x = 0
      rw [restr_of_mem hx]; ring
    have hsum0 : ∑ x ∈ cell Ω' ω' x₀, P.H₁ x = 0 := Finset.sum_eq_zero hz
    have : avg (cell Ω' ω' x₀) P.H₁ = 0 := by unfold avg; rw [hsum0]; ring
    linarith
  · exact step_I par P ha hu hv hne h0 h1 hreg hsub x₀ hviol
  · have h := step_potential P hne h0 h1 hreg x₀ hu0 hv0 hviol
    exact h
  · intro z
    exact step_L par A W P hperm hne h0 h1 hreg x₀ hu₁κ z

end W56A

end BasecaseSetup
end MultilinearJumps

end
