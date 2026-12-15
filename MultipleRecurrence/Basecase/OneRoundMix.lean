module

public import MultipleRecurrence.Basecase.OneRoundSecond
public import MultipleRecurrence.Analysis.LocalizePotential

/-! # One round: the mixture over the centers

At a pair `P` with concentrations removed (`Ctx`), the round is the uniform mixture over the
centers `(x₀, y₀) ∈ cell₁ × cell₂` of the rounds of `center_round`.  The fragments of the mixture
are those of `FragI.mix`, `FragP.mix`, `FragL.mix`, the localization identity converts `P.I a` to
the center average, and `potential_accounting` and the measure bounds give the rest. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
namespace W61A

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Averages over the centers as sums with the weights `1/(|c₁||c₂|)`. -/
lemma sum_centers (c₁ c₂ : Finset (ZMod N)) (G : ZMod N → ZMod N → ℝ) :
    ∑ i ∈ c₁ ×ˢ c₂, ((c₁.card : ℝ) * c₂.card)⁻¹ * G i.1 i.2 =
      avg c₁ (fun x => avg c₂ (fun y => G x y)) := by
  rw [Finset.sum_product]
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, mul_inv, mul_assoc]

omit [NeZero N] in
lemma sum_centers_sort (c₁ c₂ : Finset (ZMod N)) (G : ZMod N → ZMod N → ℝ) :
    ∑ t : ↥(c₁ ×ˢ c₂), ((c₁.card : ℝ) * c₂.card)⁻¹ * G t.1.1 t.1.2 =
      avg c₁ (fun x => avg c₂ (fun y => G x y)) :=
  (Finset.sum_coe_sort (c₁ ×ˢ c₂) (fun i => ((c₁.card : ℝ) * c₂.card)⁻¹ * G i.1 i.2)).trans
    (sum_centers c₁ c₂ G)

omit [NeZero N] in
lemma sum_centers_one {c₁ c₂ : Finset (ZMod N)} (h₁ : c₁.Nonempty) (h₂ : c₂.Nonempty) :
    ∑ _t : ↥(c₁ ×ˢ c₂), ((c₁.card : ℝ) * c₂.card)⁻¹ = 1 := by
  have := sum_centers_sort c₁ c₂ (fun _ _ => 1)
  simp only [mul_one] at this
  rw [this, W55B.First.avg_const h₂, W55B.First.avg_const h₁]

lemma fragI_shift {r : Round Creg N} {a G₁ : ZMod N → ℝ} {I I' e d : ℝ} (h : r.FragI a G₁ I e)
    (hI : I' ≤ I + d) : r.FragI a G₁ I' (e + d) := by
  unfold Round.FragI at *
  linarith

lemma dropFactor_facts (par : Par) : 0 < dropFactor par ∧ dropFactor par ≤ 1 / 20 := by
  obtain ⟨-, hc20, hc21⟩ := W58B.par_facts par
  have h1 : 1 ≤ (1 + Real.sqrt (Kc / c0)) ^ 2 := by
    have := Real.sqrt_nonneg (Kc / c0)
    nlinarith
  unfold dropFactor
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma cell₁_nonempty (P : CellPair Creg N) : P.cell₁.Nonempty :=
  (W59A.bohr_ne P.Ω P.ω_pos.le).image _

lemma cell₂_nonempty (P : CellPair Creg N) : P.cell₂.Nonempty :=
  (W59A.bohr_ne P.Ω P.ω_pos.le).image _

variable {par : Par} {A W Dmax Wmax : ℝ} {f g : ZMod N → ℝ} {r : ℕ} {P : CellPair Creg N}

/-- The mixture over the centers at a pair with concentrations removed. -/
lemma main_case (hc : Ctx par A W Dmax Wmax f g r P) :
    ∃ (rd : Round Creg N) (Q : ℝ),
      rd.FragI (truncA f g par.ε par.b) (tailG g par.b) (P.I (truncA f g par.ε par.b))
        (par.η / 10 * P.Phi + 20 * Real.exp par.b * par.ζ) ∧
      rd.FragP Q ∧
      (∀ S₁ ΦB : ℝ, 0 ≤ S₁ → 2 * S₁ + P.Phi ≤ ΦB → S₁ + Q ≤ (1 - dropFactor par / 2) * ΦB) ∧
      rd.FragL (fun z => 20 * P.Lam z) ∧ ∀ ν, Adm A W (r + 1) (rd.child ν) := by
  classical
  obtain ⟨hA0, hD1, hD, hLg, hW3⟩ := hc.facts
  obtain ⟨ωL, hL⟩ := exists_dilAt par P.nonempty P.ω_pos P.ω_le
  obtain ⟨hL0, hLle, -, -⟩ := dil_data par P.nonempty P.ω_pos P.ω_le hL hD
  have hL1 : ωL ≤ 1 := hLle.trans P.ω_le
  obtain ⟨ωS, hS⟩ := exists_dilAt par P.nonempty hL0 hL1
  obtain ⟨hS0, hSle, -, -⟩ := dil_data par P.nonempty hL0 hL1 hS hD
  obtain ⟨ωS', hS'⟩ := exists_dilAt par P.nonempty hS0 (hSle.trans hL1)
  choose rdt Ωt ωt pot hout using fun x₀ y₀ => center_round hc hL hS hS' x₀ y₀
  have hc₁ne : P.cell₁.Nonempty := cell₁_nonempty P
  have hc₂ne : P.cell₂.Nonempty := cell₂_nonempty P
  have hw : ∀ _t : ↥(P.cell₁ ×ˢ P.cell₂), 0 ≤ ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ :=
    fun _ => by positivity
  have hw1 : ∑ _t : ↥(P.cell₁ ×ˢ P.cell₂), ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ = 1 :=
    sum_centers_one hc₁ne hc₂ne
  -- the potential sum
  have hxs : ∑ t : ↥(P.cell₁ ×ˢ P.cell₂), ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ *
      xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2 ≤ P.Phi := by
    have hLne := W59A.bohr_ne P.Ω hL0.le
    have hw1' : ∑ i ∈ P.cell₁ ×ˢ P.cell₂, ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ = 1 := by
      have := sum_centers P.cell₁ P.cell₂ (fun _ _ => 1)
      simp only [mul_one] at this
      rw [this, W55B.First.avg_const hc₂ne, W55B.First.avg_const hc₁ne]
    have hEU : ∑ i ∈ P.cell₁ ×ˢ P.cell₂, ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ *
        locMean P.H₁ i.1 (bohrSet N P.Ω ωL) ≤ P.u := by
      rw [sum_centers P.cell₁ P.cell₂ (fun x _ => locMean P.H₁ x (bohrSet N P.Ω ωL))]
      simp only [W55B.First.avg_const hc₂ne]
      exact (avg_locMean_pair P hLne).1
    have hEW : ∑ i ∈ P.cell₁ ×ˢ P.cell₂, ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ *
        locMean P.H₂ i.2 (bohrSet N P.Ω ωL) ≤ P.v := by
      rw [sum_centers P.cell₁ P.cell₂ (fun _ y => locMean P.H₂ y (bohrSet N P.Ω ωL))]
      simp only [W55B.First.avg_const hc₁ne]
      exact (avg_locMean_pair P hLne).2
    have h := expect_rpow_quarter_le (P.cell₁ ×ˢ P.cell₂) (hc₁ne.product hc₂ne)
      (fun _ => ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹)
      (fun i => locMean P.H₁ i.1 (bohrSet N P.Ω ωL)) (fun i => locMean P.H₂ i.2 (bohrSet N P.Ω ωL))
      (fun _ _ => by positivity) hw1'
      (fun i _ => locMean_nonneg (fun x => (P.H₁_mem x).1) _ _)
      (fun i _ => locMean_nonneg (fun x => (P.H₂_mem x).1) _ _) hEU hEW
    exact (Finset.sum_coe_sort (P.cell₁ ×ˢ P.cell₂) (fun i => ((P.cell₁.card : ℝ) *
      P.cell₂.card)⁻¹ * xpot P (bohrSet N P.Ω ωL) i.1 i.2)).trans_le h
  -- the mixture
  let rdT : ↥(P.cell₁ ×ˢ P.cell₂) → Round Creg N := fun t => rdt t.1.1 t.1.2
  have hI := Round.FragI.mix (w := fun _ => ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹) (hw := hw)
    (r := rdT) (a := truncA f g par.ε par.b) (G₁ := tailG g par.b)
    (I := fun t => locI P (truncA f g par.ε par.b) (bohrSet N P.Ω ωL) (bohrSet N P.Ω ωS)
      t.1.1 t.1.2)
    (e := fun t => par.η / 10 * xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2 +
      10 * Real.exp par.b * par.ζ) (fun t => (hout t.1.1 t.1.2).fragI)
  have hlocid := localization_identity par P (truncA_abs par hc.hf0 hc.hf hc.hg0) hL hS
  have hsI := sum_centers_sort P.cell₁ P.cell₂ (fun x y =>
    locI P (truncA f g par.ε par.b) (bohrSet N P.Ω ωL) (bohrSet N P.Ω ωS) x y)
  have he : ∑ t : ↥(P.cell₁ ×ˢ P.cell₂), ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ *
      (par.η / 10 * xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2 + 10 * Real.exp par.b * par.ζ) =
      par.η / 10 * ∑ t : ↥(P.cell₁ ×ˢ P.cell₂), ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ *
        xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2 + 10 * Real.exp par.b * par.ζ := by
    have : ∀ t : ↥(P.cell₁ ×ˢ P.cell₂), ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ *
        (par.η / 10 * xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2 + 10 * Real.exp par.b * par.ζ) =
        par.η / 10 * (((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ *
          xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2) +
          10 * Real.exp par.b * par.ζ * ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ :=
      fun t => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one]
  have hbdI := abs_le.1 hlocid
  have hI' := fragI_shift hI (I' := P.I (truncA f g par.ε par.b)) (d := 10 * Real.exp par.b * par.ζ)
    (by rw [hsI]; linarith [hbdI.1])
  have hη := par.hη0
  -- the potential
  have hcls : ∀ t : ↥(P.cell₁ ×ˢ P.cell₂), pot t.1.1 t.1.2 = 0 ∨
      (pot t.1.1 t.1.2 ≤ xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2 ∧
        xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2 ≤ P.Phi / 2) ∨
      pot t.1.1 t.1.2 ≤ (1 - dropFactor par) * xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2 :=
    fun t => (hout t.1.1 t.1.2).cls
  have hP := Round.FragP.mix (w := fun _ => ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹) (hw := hw)
    (r := rdT) (x := fun t => pot t.1.1 t.1.2) (fun t => (hout t.1.1 t.1.2).fragP)
  -- the measures
  have hL' := Round.FragL.mix (w := fun _ => ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹) (hw := hw)
    (r := rdT) (l := fun t z => centerNu (bohrSet N P.Ω ωS) t.1.1 t.1.2 z +
      conv (conv (centerNu (bohrSet N P.Ω ωS) t.1.1 t.1.2)
        (unifMeas (bohrPlus Creg (Ωt t.1.1 t.1.2) (ωt t.1.1 t.1.2))))
        (unifMeas (bohrPlus Creg (Ωt t.1.1 t.1.2) (ωt t.1.1 t.1.2))) z)
    (fun t => (hout t.1.1 t.1.2).fragL)
  refine ⟨Round.mix _ hw rdT, ∑ t : ↥(P.cell₁ ×ˢ P.cell₂), ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ *
    pot t.1.1 t.1.2, ?_, hP, ?_, ?_, ?_⟩
  · refine fragI_mono hI' ?_
    rw [he]
    nlinarith
  · intro S₁ ΦB hS₁ hS
    have hΦ0 : 0 ≤ P.Phi := W56A.Phi_nonneg P
    obtain ⟨hd0, hd1⟩ := dropFactor_facts par
    have hc1 : dropFactor par ≤ 1 := by linarith
    exact potential_accounting (T := ↥(P.cell₁ ×ˢ P.cell₂)) (Φ' := P.Phi) (S₁ := S₁) (ΦB := ΦB)
      (c := dropFactor par)
      (fun _ => ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹)
      (fun t => xpot P (bohrSet N P.Ω ωL) t.1.1 t.1.2) (fun t => pot t.1.1 t.1.2) hw hw1
      (fun t => xpot_nonneg P _ _ _) hxs hd0 hc1 hcls hΦ0 hS₁ hS
  · have hbd : ∀ z, ∑ t : ↥(P.cell₁ ×ˢ P.cell₂), ((P.cell₁.card : ℝ) * P.cell₂.card)⁻¹ *
        (centerNu (bohrSet N P.Ω ωS) t.1.1 t.1.2 z +
        conv (conv (centerNu (bohrSet N P.Ω ωS) t.1.1 t.1.2)
          (unifMeas (bohrPlus Creg (Ωt t.1.1 t.1.2) (ωt t.1.1 t.1.2))))
          (unifMeas (bohrPlus Creg (Ωt t.1.1 t.1.2) (ωt t.1.1 t.1.2))) z) ≤ 20 * P.Lam z := by
      intro z
      have h1 := terminal_measure_bound par P hL hS z
      have h2 := return_measure_bound (A := A) (W := W) par P hL hS Ωt ωt
        (fun x₀ y₀ => (hout x₀ y₀).perm) z
      have e1 := sum_centers_sort P.cell₁ P.cell₂ (fun x y =>
        centerNu (bohrSet N P.Ω ωS) x y z)
      have e2 := sum_centers_sort P.cell₁ P.cell₂ (fun x y =>
        conv (conv (centerNu (bohrSet N P.Ω ωS) x y)
          (unifMeas (bohrPlus Creg (Ωt x y) (ωt x y))))
          (unifMeas (bohrPlus Creg (Ωt x y) (ωt x y))) z)
      simp only [mul_add, Finset.sum_add_distrib]
      rw [e1, e2]
      linarith
    exact fragL_mono hL' hbd
  · rintro ⟨t, ν⟩
    exact (hout t.1.1 t.1.2).adm ν

end W61A
end BasecaseSetup
end MultilinearJumps

end
