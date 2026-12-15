module

public import MultipleRecurrence.Analysis.BasecaseSetup

/-! # Round combinators and fragments

Fragment algebra of the
rounds: `Round.stop`, `Round.append`, `Round.mix`, and the fragment forms `FragI/FragP/FragL` of
(stepI), (stepP), (stepL). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]

noncomputable def Creg : ℝ := 400

namespace Round
variable {C : ℝ}

/-- A round with no children and stopping measure `σ`. -/
def stop (σ : ZMod N → ℝ) (hσ : ∀ z, 0 ≤ σ z) : Round C N where
  ι := PEmpty
  fin := inferInstance
  b := PEmpty.elim
  b_nonneg := fun v => v.elim
  child := PEmpty.elim
  σ := σ
  σ_nonneg := hσ

/-- Disjoint union of two rounds. -/
def append (r₁ r₂ : Round C N) : Round C N where
  ι := r₁.ι ⊕ r₂.ι
  fin := inferInstance
  b := Sum.elim r₁.b r₂.b
  b_nonneg := by rintro (ν | ν); exacts [r₁.b_nonneg ν, r₂.b_nonneg ν]
  child := Sum.elim r₁.child r₂.child
  σ := fun z => r₁.σ z + r₂.σ z
  σ_nonneg := fun z => add_nonneg (r₁.σ_nonneg z) (r₂.σ_nonneg z)

/-- A finite mixture of rounds with nonnegative weights ("random choices ... sum over all
outcomes with their probabilities as coefficients"). -/
def mix {T : Type} [Fintype T] (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (r : T → Round C N) :
    Round C N where
  ι := Σ t, (r t).ι
  fin := inferInstance
  b := fun x => w x.1 * (r x.1).b x.2
  b_nonneg := fun x => mul_nonneg (hw x.1) ((r x.1).b_nonneg x.2)
  child := fun x => (r x.1).child x.2
  σ := fun z => ∑ t, w t * (r t).σ z
  σ_nonneg := fun z => Finset.sum_nonneg fun t _ => mul_nonneg (hw t) ((r t).σ_nonneg z)

/-- Fragment form of (stepI): `I₀ ≤ ∑ b I_ν + e + 2 ∫ G₁ dσ`. -/
def FragI (r : Round C N) (a G₁ : ZMod N → ℝ) (I₀ e : ℝ) : Prop :=
  I₀ ≤ ∑ ν, r.b ν * (r.child ν).I a + e + 2 * ∑ z, G₁ z * r.σ z

/-- Fragment form of (stepP). -/
def FragP (r : Round C N) (pot : ℝ) : Prop := ∑ ν, r.b ν * (r.child ν).Phi ≤ pot

/-- Fragment form of (stepL). -/
def FragL (r : Round C N) (lam : ZMod N → ℝ) : Prop :=
  ∀ z, r.σ z + ∑ ν, r.b ν * (r.child ν).Lam z ≤ lam z

theorem stepI_iff (r : Round C N) (P : CellPair C N) (a G₁ : ZMod N → ℝ) (η : ℝ) :
    r.StepI P a G₁ η ↔ r.FragI a G₁ (P.I a) (η * P.Phi) := Iff.rfl
theorem stepP_iff (r : Round C N) (P : CellPair C N) (γ : ℝ) :
    r.StepP P γ ↔ r.FragP ((1 - γ) * P.Phi) := Iff.rfl
theorem stepL_iff (r : Round C N) (P : CellPair C N) (c : ℝ) :
    r.StepL P c ↔ r.FragL (fun z => c * P.Lam z) := Iff.rfl


end Round

end BasecaseSetup
end MultilinearJumps
