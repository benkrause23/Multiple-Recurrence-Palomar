module

public import MultipleRecurrence.Basecase.RemovalStep

/-! # The removal round

`removal_round`: iterating the single removal step (`removal_step`, first side, and `removal_step₂`,
second side, obtained by swapping the two cells) until `u < κ`, `v < κ` or no concentration remains
(`NoConc`). The iteration is a strong induction on the support size of the weights (`mu`); the
invariant `RemovalOut` records the integral error (telescoping against the potential drop), the
potential, and the measure bound in the form `Lbound`, which is summed over the disjoint removed
weights and bounded by `8/κ · Λ_B` through the counting lemma (`side_sum_le`). Helpers live in
`W56A`. -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]
namespace W56A
open W55B.Measure
set_option linter.unusedSectionVars false

/-- Swap the sides of every child of a round. -/
noncomputable def swapChildren (r : Round Creg N) : Round Creg N :=
  { r with child := fun ν => swapPair (r.child ν) }

lemma swapChildren_I (r : Round Creg N) (a : ZMod N → ℝ) :
    ∑ ν, (swapChildren r).b ν * ((swapChildren r).child ν).I a = ∑ ν, r.b ν * (r.child ν).I a :=
  Finset.sum_congr rfl fun ν _ => by
    change r.b ν * (swapPair (r.child ν)).I a = _
    rw [swapPair_I]

lemma swapChildren_Phi (r : Round Creg N) :
    ∑ ν, (swapChildren r).b ν * ((swapChildren r).child ν).Phi = ∑ ν, r.b ν * (r.child ν).Phi :=
  Finset.sum_congr rfl fun ν _ => by
    change r.b ν * (swapPair (r.child ν)).Phi = _
    rw [swapPair_Phi]

lemma swapChildren_Lam (r : Round Creg N) (z : ZMod N) :
    ∑ ν, (swapChildren r).b ν * ((swapChildren r).child ν).Lam z =
      ∑ ν, r.b ν * (r.child ν).Lam z :=
  Finset.sum_congr rfl fun ν _ => by
    change r.b ν * (swapPair (r.child ν)).Lam z = _
    rw [swapPair_Lam]

/-- One removal step on the second side, by swapping the two sides of the pair. -/
theorem removal_step₂ (par : Par) (A W : ℝ) (P : CellPair Creg N) {a : ZMod N → ℝ}
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b) (hu : par.κ ≤ P.u) (hv : par.κ ≤ P.v)
    {Ω' : Finset (ZMod N)} {ω' : ℝ} (hperm : PermittedAt par A W P.Ω P.ω Ω' ω') {y₀ : ZMod N}
    (hviol : Kc * P.v < avg (cell Ω' ω' y₀) P.H₂) :
    ∃ (r : Round Creg N) (P₁ : CellPair Creg N),
      P₁.Ω = P.Ω ∧ P₁.ω = P.ω ∧ P₁.xB = P.xB ∧ P₁.yB = P.yB ∧
      (∀ y, 0 ≤ P₁.H₂ y ∧ P₁.H₂ y ≤ P.H₂ y) ∧ (∀ x, P₁.H₁ x = P.H₁ x) ∧
      (∀ y, P₁.H₂ y ≠ 0 → P.H₂ y ≠ 0) ∧ (∃ y, P.H₂ y ≠ 0 ∧ P₁.H₂ y = 0) ∧
      (∀ z, r.σ z = 0) ∧
      (∀ ν, ∃ Ω'' ω'', PermittedAt par A W P.Ω P.ω Ω'' ω'' ∧
        (r.child ν).Ω = Ω'' ∧ (r.child ν).ω = ω'') ∧
      P.I a - P₁.I a ≤ ∑ ν, r.b ν * (r.child ν).I a + par.η / 10 * (P.Phi - P₁.Phi) ∧
      2 * ∑ ν, r.b ν * (r.child ν).Phi + P₁.Phi ≤ P.Phi ∧
      ∀ z, ∑ ν, r.b ν * (r.child ν).Lam z ≤ par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 *
        ∑ y, (P.H₂ y - P₁.H₂ y) * (if z - y - P.xB ∈ bohrPlus Creg P.Ω P.ω then 1 else 0)) := by
  obtain ⟨r, Q, hΩ, hω, hxB, hyB, hH₁, hH₂, hs1, hs2, hσ, hch, hI, hΦ, hL⟩ :=
    removal_step par A W (swapPair P) ha (a := a) hv hu hperm (x₀ := y₀) hviol
  refine ⟨swapChildren r, swapPair Q, hΩ, hω, hyB, hxB, hH₁, hH₂, hs1, hs2, hσ, hch, ?_, ?_, ?_⟩
  · rw [swapChildren_I, swapPair_I Q a, swapPair_Phi Q]
    rw [swapPair_I P a, swapPair_Phi P] at hI
    exact hI
  · rw [swapChildren_Phi, swapPair_Phi Q]
    rw [swapPair_Phi P] at hΦ
    exact hΦ
  · intro z
    rw [swapChildren_Lam]
    exact hL z


/-- The cutoff indicator on the first side. -/
noncomputable def rho₁ (P : CellPair Creg N) (z x : ZMod N) : ℝ :=
  if z - x - P.yB ∈ bohrPlus Creg P.Ω P.ω then 1 else 0

/-- The cutoff indicator on the second side. -/
noncomputable def rho₂ (P : CellPair Creg N) (z y : ZMod N) : ℝ :=
  if z - y - P.xB ∈ bohrPlus Creg P.Ω P.ω then 1 else 0

/-- The measure bound carried by the removal phase. -/
noncomputable def Lbound (par : Par) (P P' : CellPair Creg N) (z : ZMod N) : ℝ :=
  par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 *
    (∑ x, (P.H₁ x - P'.H₁ x) * rho₁ P z x + ∑ y, (P.H₂ y - P'.H₂ y) * rho₂ P z y))

/-- The support size of a pair, the termination measure. -/
noncomputable def mu (P : CellPair Creg N) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun x => P.H₁ x ≠ 0)).card + (Finset.univ.filter (fun y => P.H₂ y ≠ 0)).card

/-- Output of the removal phase started at `P`. -/
def RemovalOut (par : Par) (A W : ℝ) (a : ZMod N → ℝ) (P : CellPair Creg N) : Prop :=
  ∃ (rr : Round Creg N) (P' : CellPair Creg N),
    P'.Ω = P.Ω ∧ P'.ω = P.ω ∧ P'.xB = P.xB ∧ P'.yB = P.yB ∧
    (∀ x, P'.H₁ x ≤ P.H₁ x) ∧ (∀ y, P'.H₂ y ≤ P.H₂ y) ∧ (∀ z, rr.σ z = 0) ∧
    (∀ ν, ∃ Ω' ω', PermittedAt par A W P.Ω P.ω Ω' ω' ∧
      (rr.child ν).Ω = Ω' ∧ (rr.child ν).ω = ω') ∧
    P.I a - P'.I a ≤ ∑ ν, rr.b ν * (rr.child ν).I a + par.η / 10 * (P.Phi - P'.Phi) ∧
    2 * ∑ ν, rr.b ν * (rr.child ν).Phi + P'.Phi ≤ P.Phi ∧
    (∀ z, ∑ ν, rr.b ν * (rr.child ν).Lam z ≤ Lbound par P P' z) ∧
    (P'.u < par.κ ∨ P'.v < par.κ ∨ NoConc par A W P')

/-- A single step, in the uniform format. -/
def StepOut (par : Par) (A W : ℝ) (a : ZMod N → ℝ) (P : CellPair Creg N) (r : Round Creg N)
    (P₁ : CellPair Creg N) : Prop :=
  P₁.Ω = P.Ω ∧ P₁.ω = P.ω ∧ P₁.xB = P.xB ∧ P₁.yB = P.yB ∧
  (∀ x, P₁.H₁ x ≤ P.H₁ x) ∧ (∀ y, P₁.H₂ y ≤ P.H₂ y) ∧ (∀ z, r.σ z = 0) ∧
  (∀ ν, ∃ Ω' ω', PermittedAt par A W P.Ω P.ω Ω' ω' ∧
    (r.child ν).Ω = Ω' ∧ (r.child ν).ω = ω') ∧
  P.I a - P₁.I a ≤ ∑ ν, r.b ν * (r.child ν).I a + par.η / 10 * (P.Phi - P₁.Phi) ∧
  2 * ∑ ν, r.b ν * (r.child ν).Phi + P₁.Phi ≤ P.Phi ∧
  (∀ z, ∑ ν, r.b ν * (r.child ν).Lam z ≤ Lbound par P P₁ z) ∧ mu P₁ < mu P

lemma mu_lt {P P₁ : CellPair Creg N} (h₁ : ∀ x, P₁.H₁ x ≠ 0 → P.H₁ x ≠ 0)
    (h₂ : ∀ y, P₁.H₂ y ≠ 0 → P.H₂ y ≠ 0)
    (h : (∃ x, P.H₁ x ≠ 0 ∧ P₁.H₁ x = 0) ∨ (∃ y, P.H₂ y ≠ 0 ∧ P₁.H₂ y = 0)) :
    mu P₁ < mu P := by
  classical
  unfold mu
  have s₁ : Finset.univ.filter (fun x => P₁.H₁ x ≠ 0) ⊆ Finset.univ.filter (fun x => P.H₁ x ≠ 0) :=
    fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact h₁ x hx
  have s₂ : Finset.univ.filter (fun y => P₁.H₂ y ≠ 0) ⊆ Finset.univ.filter (fun y => P.H₂ y ≠ 0) :=
    fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact h₂ y hy
  rcases h with ⟨x, hx, hx'⟩ | ⟨y, hy, hy'⟩
  · have : (Finset.univ.filter (fun x => P₁.H₁ x ≠ 0)).card <
        (Finset.univ.filter (fun x => P.H₁ x ≠ 0)).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset s₁).2 ⟨x, by simp [hx], by simp [hx']⟩)
    have := Finset.card_le_card s₂
    omega
  · have : (Finset.univ.filter (fun y => P₁.H₂ y ≠ 0)).card <
        (Finset.univ.filter (fun y => P.H₂ y ≠ 0)).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset s₂).2 ⟨y, by simp [hy], by simp [hy']⟩)
    have := Finset.card_le_card s₁
    omega

lemma stepOut₁ (par : Par) (A W : ℝ) (P : CellPair Creg N) {a : ZMod N → ℝ}
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b) (hu : par.κ ≤ P.u) (hv : par.κ ≤ P.v)
    {Ω' : Finset (ZMod N)} {ω' : ℝ} (hperm : PermittedAt par A W P.Ω P.ω Ω' ω') {x₀ : ZMod N}
    (hviol : Kc * P.u < avg (cell Ω' ω' x₀) P.H₁) :
    ∃ (r : Round Creg N) (P₁ : CellPair Creg N), StepOut par A W a P r P₁ := by
  obtain ⟨r, P₁, hΩ, hω, hxB, hyB, hH₁, hH₂, hs1, hs2, hσ, hch, hI, hΦ, hL⟩ :=
    removal_step par A W P ha hu hv hperm hviol
  refine ⟨r, P₁, hΩ, hω, hxB, hyB, fun x => (hH₁ x).2, fun y => (hH₂ y).le, hσ, hch, hI, hΦ,
    ?_, mu_lt hs1 (fun y hy => by rwa [hH₂ y] at hy) (Or.inl hs2)⟩
  intro z
  refine (hL z).trans (le_of_eq ?_)
  unfold Lbound
  have : ∑ y, (P.H₂ y - P₁.H₂ y) * rho₂ P z y = 0 :=
    Finset.sum_eq_zero fun y _ => by rw [hH₂ y]; ring
  rw [this, add_zero]
  rfl

lemma stepOut₂ (par : Par) (A W : ℝ) (P : CellPair Creg N) {a : ZMod N → ℝ}
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b) (hu : par.κ ≤ P.u) (hv : par.κ ≤ P.v)
    {Ω' : Finset (ZMod N)} {ω' : ℝ} (hperm : PermittedAt par A W P.Ω P.ω Ω' ω') {y₀ : ZMod N}
    (hviol : Kc * P.v < avg (cell Ω' ω' y₀) P.H₂) :
    ∃ (r : Round Creg N) (P₁ : CellPair Creg N), StepOut par A W a P r P₁ := by
  obtain ⟨r, P₁, hΩ, hω, hxB, hyB, hH₂, hH₁, hs1, hs2, hσ, hch, hI, hΦ, hL⟩ :=
    removal_step₂ par A W P ha hu hv hperm hviol
  refine ⟨r, P₁, hΩ, hω, hxB, hyB, fun x => (hH₁ x).le, fun y => (hH₂ y).2, hσ, hch, hI, hΦ,
    ?_, mu_lt (fun x hx => by rwa [hH₁ x] at hx) hs1 (Or.inr hs2)⟩
  intro z
  refine (hL z).trans (le_of_eq ?_)
  unfold Lbound
  have : ∑ x, (P.H₁ x - P₁.H₁ x) * rho₁ P z x = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hH₁ x]; ring
  rw [this, zero_add]
  rfl


lemma Lbound_add (par : Par) {P P₁ P' : CellPair Creg N} (hΩ : P₁.Ω = P.Ω) (hω : P₁.ω = P.ω)
    (hxB : P₁.xB = P.xB) (hyB : P₁.yB = P.yB) (z : ZMod N) :
    Lbound par P P₁ z + Lbound par P₁ P' z = Lbound par P P' z := by
  have r1 : ∀ x, rho₁ P₁ z x = rho₁ P z x := fun x => by unfold rho₁; rw [hΩ, hω, hyB]
  have r2 : ∀ y, rho₂ P₁ z y = rho₂ P z y := fun y => by unfold rho₂; rw [hΩ, hω, hxB]
  have hs1 : ∑ x, (P.H₁ x - P₁.H₁ x) * rho₁ P z x + ∑ x, (P₁.H₁ x - P'.H₁ x) * rho₁ P z x =
      ∑ x, (P.H₁ x - P'.H₁ x) * rho₁ P z x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hs2 : ∑ y, (P.H₂ y - P₁.H₂ y) * rho₂ P z y + ∑ y, (P₁.H₂ y - P'.H₂ y) * rho₂ P z y =
      ∑ y, (P.H₂ y - P'.H₂ y) * rho₂ P z y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold Lbound
  simp only [r1, r2, hΩ, hω]
  rw [← hs1, ← hs2]
  ring

lemma removal_combine (par : Par) (A W : ℝ) (a : ZMod N → ℝ) (P : CellPair Creg N)
    (r : Round Creg N) (P₁ : CellPair Creg N) (hs : StepOut par A W a P r P₁)
    (ho : RemovalOut par A W a P₁) : RemovalOut par A W a P := by
  obtain ⟨hΩ, hω, hxB, hyB, hH₁, hH₂, hσ, hch, hI, hΦ, hL, -⟩ := hs
  obtain ⟨rr, P', hΩ', hω', hxB', hyB', hH₁', hH₂', hσ', hch', hI', hΦ', hL', hlast⟩ := ho
  have e1 : ∑ ν : (r.append rr).ι, (r.append rr).b ν * ((r.append rr).child ν).I a =
      ∑ ν, r.b ν * (r.child ν).I a + ∑ ν, rr.b ν * (rr.child ν).I a :=
    Fintype.sum_sum_type (fun ν : r.ι ⊕ rr.ι => (Sum.elim r.b rr.b) ν *
      ((Sum.elim r.child rr.child) ν).I a)
  have e2 : ∑ ν : (r.append rr).ι, (r.append rr).b ν * ((r.append rr).child ν).Phi =
      ∑ ν, r.b ν * (r.child ν).Phi + ∑ ν, rr.b ν * (rr.child ν).Phi :=
    Fintype.sum_sum_type (fun ν : r.ι ⊕ rr.ι => (Sum.elim r.b rr.b) ν *
      ((Sum.elim r.child rr.child) ν).Phi)
  have e3 : ∀ z, ∑ ν : (r.append rr).ι, (r.append rr).b ν * ((r.append rr).child ν).Lam z =
      ∑ ν, r.b ν * (r.child ν).Lam z + ∑ ν, rr.b ν * (rr.child ν).Lam z := fun z =>
    Fintype.sum_sum_type (fun ν : r.ι ⊕ rr.ι => (Sum.elim r.b rr.b) ν *
      ((Sum.elim r.child rr.child) ν).Lam z)
  refine ⟨r.append rr, P', hΩ'.trans hΩ, hω'.trans hω, hxB'.trans hxB, hyB'.trans hyB,
    fun x => (hH₁' x).trans (hH₁ x), fun y => (hH₂' y).trans (hH₂ y), fun z => ?_, ?_, ?_, ?_, ?_,
    hlast⟩
  · change r.σ z + rr.σ z = 0
    rw [hσ z, hσ' z]; ring
  · rintro (ν | ν)
    · exact hch ν
    · obtain ⟨Ω', ω', hp, h1, h2⟩ := hch' ν
      exact ⟨Ω', ω', by rwa [hΩ, hω] at hp, h1, h2⟩
  · rw [e1]
    linarith
  · rw [e2]
    linarith
  · intro z
    rw [e3, ← Lbound_add par hΩ hω hxB hyB z]
    linarith [hL z, hL' z]


lemma sum_stop (σ : ZMod N → ℝ) (hσ : ∀ z, 0 ≤ σ z)
    (f : (Round.stop (C := Creg) σ hσ).ι → ℝ) : ∑ ν, f ν = 0 :=
  Finset.sum_eq_zero fun ν _ => PEmpty.elim ν

theorem removal_out (par : Par) (A W : ℝ) (a : ZMod N → ℝ)
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b) :
    ∀ (n : ℕ) (P : CellPair Creg N), mu P = n → RemovalOut par A W a P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP
    by_cases hc : P.u < par.κ ∨ P.v < par.κ ∨ NoConc par A W P
    · refine ⟨Round.stop (C := Creg) (fun _ => (0 : ℝ)) (fun _ => le_rfl), P, rfl, rfl, rfl, rfl,
        fun _ => le_rfl, fun _ => le_rfl, fun _ => rfl, fun ν => PEmpty.elim ν, ?_, ?_, ?_, hc⟩
      · rw [sum_stop]
        simp
      · rw [sum_stop]
        simp
      · intro z
        rw [sum_stop]
        unfold Lbound
        simp
    · push Not at hc
      obtain ⟨hu, hv, hnc⟩ := hc
      unfold NoConc at hnc
      push Not at hnc
      obtain ⟨Ω', ω', hperm, x, hx⟩ := hnc
      by_cases h1 : Kc * P.u < avg (cell Ω' ω' x) P.H₁
      · obtain ⟨r, P₁, hs⟩ := stepOut₁ par A W P ha hu hv hperm h1
        exact removal_combine par A W a P r P₁ hs (ih (mu P₁) (hP ▸ hs.2.2.2.2.2.2.2.2.2.2.2)
          P₁ rfl)
      · obtain ⟨r, P₁, hs⟩ := stepOut₂ par A W P ha hu hv hperm (hx (not_lt.1 h1))
        exact removal_combine par A W a P r P₁ hs (ih (mu P₁) (hP ▸ hs.2.2.2.2.2.2.2.2.2.2.2)
          P₁ rfl)


lemma Phi_nonneg (P : CellPair Creg N) : 0 ≤ P.Phi := by
  unfold CellPair.Phi
  exact Real.rpow_nonneg (mul_nonneg (Facts.avg_nonneg _ fun x => (P.H₁_mem x).1)
    (Facts.avg_nonneg _ fun x => (P.H₂_mem x).1)) _

lemma side_sum_le (P : CellPair Creg N) (D : ZMod N → ℝ) (c e : ZMod N) (hD1 : ∀ x, D x ≤ 1)
    (hsupp : ∀ x, x ∉ cell P.Ω P.ω c → D x = 0) (z : ZMod N) :
    ((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 *
      ∑ x, D x * (if z - x - e ∈ bohrPlus Creg P.Ω P.ω then 1 else 0) ≤
      4 * conv (unifMeas (bohrPlus Creg P.Ω P.ω)) (unifMeas (bohrPlus Creg P.Ω P.ω))
        (z - (c + e)) := by
  classical
  have hnB := card_bohr_pos P.Ω P.ω_pos
  refine le_trans ?_ (count_bound P.nonempty P.ω_pos P.ω_le P.regular (z - (c + e)))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcellsum : ∑ x ∈ cell P.Ω P.ω c, (if z - x - e ∈ bohrPlus Creg P.Ω P.ω then (1 : ℝ) else 0) =
      ∑ b ∈ bohrSet N P.Ω P.ω,
        (if (z - (c + e)) - b ∈ bohrPlus Creg P.Ω P.ω then (1 : ℝ) else 0) := by
    unfold cell
    rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2; ring
  rw [← hcellsum]
  calc ∑ x, D x * (if z - x - e ∈ bohrPlus Creg P.Ω P.ω then (1 : ℝ) else 0)
      = ∑ x ∈ cell P.Ω P.ω c, D x * (if z - x - e ∈ bohrPlus Creg P.Ω P.ω then (1 : ℝ) else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        rw [hsupp x hx, zero_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h0 : 0 ≤ (if z - x - e ∈ bohrPlus Creg P.Ω P.ω then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        calc D x * (if z - x - e ∈ bohrPlus Creg P.Ω P.ω then (1 : ℝ) else 0)
            ≤ 1 * (if z - x - e ∈ bohrPlus Creg P.Ω P.ω then (1 : ℝ) else 0) :=
              mul_le_mul_of_nonneg_right (hD1 x) h0
          _ = _ := one_mul _

end W56A

open W56A in
/-- The removal phase: a round `rr` of removal children and the remaining pair `P'`. -/
theorem removal_round (par : Par) (A W : ℝ) (P : CellPair Creg N) {a G₁ : ZMod N → ℝ}
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b) (hae : ∀ z, a z ≤ Real.exp par.p) :
    ∃ (rr : Round Creg N) (P' : CellPair Creg N),
      P'.Ω = P.Ω ∧ P'.ω = P.ω ∧ P'.xB = P.xB ∧ P'.yB = P.yB ∧
      (∀ x, P'.H₁ x ≤ P.H₁ x) ∧ (∀ y, P'.H₂ y ≤ P.H₂ y) ∧ (∀ z, rr.σ z = 0) ∧
      (∀ ν, ∃ Ω' ω', PermittedAt par A W P.Ω P.ω Ω' ω' ∧
        (rr.child ν).Ω = Ω' ∧ (rr.child ν).ω = ω') ∧
      rr.FragI a G₁ (P.I a - P'.I a) (par.η / 10 * P.Phi) ∧
      2 * (∑ ν, rr.b ν * (rr.child ν).Phi) + P'.Phi ≤ P.Phi ∧
      rr.FragL (fun z => 8 / par.κ * P.Lam z) ∧
      (P'.u < par.κ ∨ P'.v < par.κ ∨ NoConc par A W P') := by
  have _ := hae
  obtain ⟨rr, P', hΩ, hω, hxB, hyB, hH₁, hH₂, hσ, hch, hI, hΦ, hL, hlast⟩ :=
    removal_out par A W a ha (mu P) P rfl
  have hκ := par.hκ0
  refine ⟨rr, P', hΩ, hω, hxB, hyB, hH₁, hH₂, hσ, hch, ?_, hΦ, ?_, hlast⟩
  · unfold Round.FragI
    have h0 : ∑ z, G₁ z * rr.σ z = 0 := Finset.sum_eq_zero fun z _ => by rw [hσ z, mul_zero]
    rw [h0]
    have := Phi_nonneg P'
    have := par.hη0
    nlinarith
  · intro z
    rw [hσ z, zero_add]
    refine (hL z).trans ?_
    unfold Lbound
    have hS1 := side_sum_le P (fun x => P.H₁ x - P'.H₁ x) P.xB P.yB
      (fun x => by have := (P'.H₁_mem x).1; have := (P.H₁_mem x).2; linarith)
      (fun x hx => by rw [P.H₁_supp x hx]; have := (P'.H₁_mem x).1; have := hH₁ x
                      rw [P.H₁_supp x hx] at this; linarith) z
    have hS2 := side_sum_le P (fun y => P.H₂ y - P'.H₂ y) P.yB P.xB
      (fun y => by have := (P'.H₂_mem y).1; have := (P.H₂_mem y).2; linarith)
      (fun y hy => by rw [P.H₂_supp y hy]; have := (P'.H₂_mem y).1; have := hH₂ y
                      rw [P.H₂_supp y hy] at this; linarith) z
    rw [add_comm P.yB P.xB] at hS2
    have hLam : P.Lam z = conv (unifMeas (bohrPlus Creg P.Ω P.ω))
        (unifMeas (bohrPlus Creg P.Ω P.ω)) (z - (P.xB + P.yB)) := W55B.Measure.Lam_eq P z
    change par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 *
      (∑ x, (P.H₁ x - P'.H₁ x) * rho₁ P z x + ∑ y, (P.H₂ y - P'.H₂ y) * rho₂ P z y)) ≤
      8 / par.κ * P.Lam z
    rw [hLam]
    have key : par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 *
        (∑ x, (P.H₁ x - P'.H₁ x) * rho₁ P z x + ∑ y, (P.H₂ y - P'.H₂ y) * rho₂ P z y)) =
        par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 * ∑ x, (P.H₁ x - P'.H₁ x) *
          rho₁ P z x) + par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 *
          ∑ y, (P.H₂ y - P'.H₂ y) * rho₂ P z y) := by ring
    rw [key]
    have h1 : par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 * ∑ x, (P.H₁ x - P'.H₁ x) *
        rho₁ P z x) ≤ par.κ⁻¹ * (4 * conv (unifMeas (bohrPlus Creg P.Ω P.ω))
          (unifMeas (bohrPlus Creg P.Ω P.ω)) (z - (P.xB + P.yB))) :=
      mul_le_mul_of_nonneg_left hS1 (inv_nonneg.2 hκ.le)
    have h2 : par.κ⁻¹ * (((bohrSet N P.Ω P.ω).card : ℝ)⁻¹ ^ 2 * ∑ y, (P.H₂ y - P'.H₂ y) *
        rho₂ P z y) ≤ par.κ⁻¹ * (4 * conv (unifMeas (bohrPlus Creg P.Ω P.ω))
          (unifMeas (bohrPlus Creg P.Ω P.ω)) (z - (P.xB + P.yB))) :=
      mul_le_mul_of_nonneg_left hS2 (inv_nonneg.2 hκ.le)
    have heq : par.κ⁻¹ * (4 * conv (unifMeas (bohrPlus Creg P.Ω P.ω))
        (unifMeas (bohrPlus Creg P.Ω P.ω)) (z - (P.xB + P.yB))) +
        par.κ⁻¹ * (4 * conv (unifMeas (bohrPlus Creg P.Ω P.ω))
        (unifMeas (bohrPlus Creg P.Ω P.ω)) (z - (P.xB + P.yB))) =
        8 / par.κ * conv (unifMeas (bohrPlus Creg P.Ω P.ω))
        (unifMeas (bohrPlus Creg P.Ω P.ω)) (z - (P.xB + P.yB)) := by
      field_simp
      ring
    linarith

end BasecaseSetup
end MultilinearJumps

end
