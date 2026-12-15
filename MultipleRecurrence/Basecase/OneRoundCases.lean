module

public import MultipleRecurrence.Basecase.OneRoundCenter

/-! # One round: the terminal and the small-mean classes at a center

At a center `(x₀, y₀)`: if the local means are both large and the localized convolution is close to
one, the pair stops (`first_alternative`); if one local mean is small, the pair returns with a small
dilate of `S` (`return_round`, `return_potential_le`, `small_pot`). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
namespace W61A

variable {N : ℕ} [NeZero N]
variable {par : Par} {A W Dmax Wmax : ℝ} {f g : ZMod N → ℝ} {r : ℕ} {P : CellPair Creg N}

/-- Class A: the first alternative, the pair stops with the measure `centerNu`. -/
lemma center_terminal (hc : Ctx par A W Dmax Wmax f g r P) {ωL ωS ωS' : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) (hS' : DilAt par P.Ω ωS ωS')
    (x₀ y₀ : ZMod N)
    (hu₀ : c0 * par.κ ≤ locMean P.H₁ x₀ (bohrSet N P.Ω ωL))
    (hv₀ : c0 * par.κ ≤ locMean P.H₂ y₀ (bohrSet N P.Ω ωL))
    (hclose : ((bohrSet N P.Ω ωS).card : ℝ)⁻¹ ^ 2 * ∑ s ∈ bohrSet N P.Ω ωS,
      ∑ s' ∈ bohrSet N P.Ω ωS,
      |((bohrSet N P.Ω ωL).card : ℝ)⁻¹ * ∑ x, (locW P.H₁ x₀ (bohrSet N P.Ω ωL) x /
          locMean P.H₁ x₀ (bohrSet N P.Ω ωL)) *
        (locW P.H₂ y₀ (bohrSet N P.Ω ωL) (s + s' - x) /
          locMean P.H₂ y₀ (bohrSet N P.Ω ωL)) - 1| ^ (2 * par.j) ≤ par.δ ^ (2 * par.j)) :
    ∃ (rd : Round Creg N) (Ωc : Finset (ZMod N)) (ωc pot : ℝ),
      CenterOut par A W r P f g ωL ωS x₀ y₀ rd Ωc ωc pot := by
  obtain ⟨hA0, hD1, hD, hLg, hW3⟩ := hc.facts
  obtain ⟨hL0, hLle, hL1, hS0, hSL, hS1, hSreg, -, -, -, hSinv⟩ := dil_chain hc hL hS
  have hLne := W59A.bohr_ne P.Ω hL0.le
  have hSne := W59A.bohr_ne P.Ω hS0.le
  obtain ⟨hpS, hpS'⟩ := hc.permitted_dil hL hS hS'
  have htor : ∀ z, avg (bohrSet N P.Ω ωS) (fun s => f (z + s) - g (z + s)) ≤ par.η / 100 :=
    hc.htor P.Ω ωS P.nonempty hS0 hS1 hSreg hD
      (hSinv.trans (by have := hc.hr₂; unfold Lg at *; linarith))
  have key := first_alternative par P hc.hf0 hc.hf hc.hg0 _ _ hLne hSne x₀ y₀ hu₀ hv₀ htor hclose
  have hζ := par.hζ0
  have hexp := Real.exp_pos par.b
  refine ⟨Round.stop (centerNu (bohrSet N P.Ω ωS) x₀ y₀) (centerNu_nonneg _ x₀ y₀), P.Ω, ωS', 0,
    ⟨hpS, ?_, stop_fragP _ _, Or.inl rfl, ?_, fun ν => PEmpty.elim ν⟩⟩
  · refine Round.FragI.stop _ _ _ _ ?_
    rw [sum_centerNu]
    unfold xpot
    have := mul_pos hexp hζ
    linarith
  · exact stop_fragL _ _ fun z => le_add_of_nonneg_right
      (conv_nonneg (fun w => conv_nonneg (centerNu_nonneg _ x₀ y₀) (unifMeas_nonneg _) w)
        (unifMeas_nonneg _) z)

/-- Class B: a small local mean, the pair returns with a small dilate of `S`. -/
lemma center_small (hc : Ctx par A W Dmax Wmax f g r P) {ωL ωS ωS' : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) (hS' : DilAt par P.Ω ωS ωS')
    (x₀ y₀ : ZMod N)
    (hsmall : locMean P.H₁ x₀ (bohrSet N P.Ω ωL) < c0 * P.u ∨
      locMean P.H₂ y₀ (bohrSet N P.Ω ωL) < c0 * P.v) :
    ∃ (rd : Round Creg N) (Ωc : Finset (ZMod N)) (ωc pot : ℝ),
      CenterOut par A W r P f g ωL ωS x₀ y₀ rd Ωc ωc pot := by
  obtain ⟨hpS, hpS'⟩ := hc.permitted_dil hL hS hS'
  have hKu := locMean_le_K hc.hnc (hc.permitted_L hL) x₀ y₀
  obtain ⟨rd, hσ, hchild, hI, hP, hLF⟩ := return_round par P
    (truncA_abs par hc.hf0 hc.hf hc.hg0) hL hS x₀ y₀ P.Ω ωS' hpS (tailG g par.b)
  have hu0 : 0 ≤ P.u := SmallAux.avg_nonneg fun x => (P.H₁_mem x).1
  have hv0 : 0 ≤ P.v := SmallAux.avg_nonneg fun x => (P.H₂_mem x).1
  have hpot := return_potential_le par P hL hS x₀ y₀ P.Ω ωS' hpS
  refine ⟨rd, P.Ω, ωS', _, ⟨hpS, fragI_mono hI ?_, hP, Or.inr (Or.inl ⟨hpot, ?_⟩),
    fragL_mono hLF fun z => le_add_of_nonneg_left (centerNu_nonneg _ x₀ y₀ z),
    fun ν => adm_succ hc.hP hpS' (hchild ν).1 (hchild ν).2⟩⟩
  · have := xpot_nonneg P (bohrSet N P.Ω ωL) x₀ y₀
    have := par.hη0
    nlinarith
  · have hm := small_pot hu0 hv0 (locMean_nonneg (fun x => (P.H₁_mem x).1) x₀ _)
      (locMean_nonneg (fun x => (P.H₂_mem x).1) y₀ _) (by
        rcases hsmall with h | h
        · exact Or.inl ⟨h, hKu.2⟩
        · exact Or.inr ⟨h, hKu.1⟩)
    exact hm

end W61A
end BasecaseSetup
end MultilinearJumps

end
