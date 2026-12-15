module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import MultipleRecurrence.Basecase.Local

/-! # Fragment algebra

`append`, `mix` and `stop` preserve the fragment forms `FragI/FragP/FragL`. -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]

namespace Round
variable {C : ℝ}

theorem FragI.append {r₁ r₂ : Round C N} {a G₁ : ZMod N → ℝ} {I₁ I₂ e₁ e₂ : ℝ}
    (h₁ : r₁.FragI a G₁ I₁ e₁) (h₂ : r₂.FragI a G₁ I₂ e₂) :
    (r₁.append r₂).FragI a G₁ (I₁ + I₂) (e₁ + e₂) := by
  unfold FragI at *
  have e1 : ∑ ν : (r₁.append r₂).ι, (r₁.append r₂).b ν * ((r₁.append r₂).child ν).I a
      = ∑ ν, r₁.b ν * (r₁.child ν).I a + ∑ ν, r₂.b ν * (r₂.child ν).I a :=
    Fintype.sum_sum_type (fun ν : r₁.ι ⊕ r₂.ι => (Sum.elim r₁.b r₂.b) ν *
      ((Sum.elim r₁.child r₂.child) ν).I a)
  have e2 : ∑ z, G₁ z * (r₁.append r₂).σ z = ∑ z, G₁ z * r₁.σ z + ∑ z, G₁ z * r₂.σ z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => mul_add _ _ _
  rw [e1, e2]
  linarith

theorem FragP.append {r₁ r₂ : Round C N} {x₁ x₂ : ℝ}
    (h₁ : r₁.FragP x₁) (h₂ : r₂.FragP x₂) : (r₁.append r₂).FragP (x₁ + x₂) := by
  unfold FragP at *
  have e1 : ∑ ν : (r₁.append r₂).ι, (r₁.append r₂).b ν * ((r₁.append r₂).child ν).Phi
      = ∑ ν, r₁.b ν * (r₁.child ν).Phi + ∑ ν, r₂.b ν * (r₂.child ν).Phi :=
    Fintype.sum_sum_type (fun ν : r₁.ι ⊕ r₂.ι => (Sum.elim r₁.b r₂.b) ν *
      ((Sum.elim r₁.child r₂.child) ν).Phi)
  rw [e1]
  linarith

theorem FragL.append {r₁ r₂ : Round C N} {l₁ l₂ : ZMod N → ℝ}
    (h₁ : r₁.FragL l₁) (h₂ : r₂.FragL l₂) : (r₁.append r₂).FragL (fun z => l₁ z + l₂ z) := by
  intro z
  have h1 := h₁ z
  have h2 := h₂ z
  have e1 : ∑ ν : (r₁.append r₂).ι, (r₁.append r₂).b ν * ((r₁.append r₂).child ν).Lam z
      = ∑ ν, r₁.b ν * (r₁.child ν).Lam z + ∑ ν, r₂.b ν * (r₂.child ν).Lam z :=
    Fintype.sum_sum_type (fun ν : r₁.ι ⊕ r₂.ι => (Sum.elim r₁.b r₂.b) ν *
      ((Sum.elim r₁.child r₂.child) ν).Lam z)
  change r₁.σ z + r₂.σ z + _ ≤ _
  rw [e1]
  linarith

theorem FragI.mix {T : Type} [Fintype T] {w : T → ℝ} {hw : ∀ t, 0 ≤ w t} {r : T → Round C N}
    {a G₁ : ZMod N → ℝ} {I e : T → ℝ} (h : ∀ t, (r t).FragI a G₁ (I t) (e t)) :
    (Round.mix w hw r).FragI a G₁ (∑ t, w t * I t) (∑ t, w t * e t) := by
  have e1 : ∑ ν : (Round.mix w hw r).ι, (Round.mix w hw r).b ν *
        ((Round.mix w hw r).child ν).I a
      = ∑ t, w t * ∑ ν, (r t).b ν * ((r t).child ν).I a := by
    refine Fintype.sum_sigma (fun x : Σ t, (r t).ι => w x.1 * (r x.1).b x.2 *
      ((r x.1).child x.2).I a) |>.trans ?_
    exact Finset.sum_congr rfl fun t _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  have e2 : ∑ z, G₁ z * (Round.mix w hw r).σ z = ∑ t, w t * ∑ z, G₁ z * (r t).σ z := by
    change ∑ z, G₁ z * ∑ t, w t * (r t).σ z = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact Finset.sum_congr rfl fun z _ => by ring
  unfold FragI
  rw [e1, e2]
  have : ∀ t, w t * I t ≤ w t * (∑ ν, (r t).b ν * ((r t).child ν).I a + e t +
      2 * ∑ z, G₁ z * (r t).σ z) := fun t => mul_le_mul_of_nonneg_left (h t) (hw t)
  have h3 := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => this t)
  refine h3.trans (le_of_eq ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem FragP.mix {T : Type} [Fintype T] {w : T → ℝ} {hw : ∀ t, 0 ≤ w t} {r : T → Round C N}
    {x : T → ℝ} (h : ∀ t, (r t).FragP (x t)) :
    (Round.mix w hw r).FragP (∑ t, w t * x t) := by
  have e1 : ∑ ν : (Round.mix w hw r).ι, (Round.mix w hw r).b ν *
        ((Round.mix w hw r).child ν).Phi
      = ∑ t, w t * ∑ ν, (r t).b ν * ((r t).child ν).Phi := by
    refine Fintype.sum_sigma (fun x : Σ t, (r t).ι => w x.1 * (r x.1).b x.2 *
      ((r x.1).child x.2).Phi) |>.trans ?_
    exact Finset.sum_congr rfl fun t _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  unfold FragP
  rw [e1]
  exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (hw t)

theorem FragL.mix {T : Type} [Fintype T] {w : T → ℝ} {hw : ∀ t, 0 ≤ w t} {r : T → Round C N}
    {l : T → ZMod N → ℝ} (h : ∀ t, (r t).FragL (l t)) :
    (Round.mix w hw r).FragL (fun z => ∑ t, w t * l t z) := by
  intro z
  have e1 : ∑ ν : (Round.mix w hw r).ι, (Round.mix w hw r).b ν *
        ((Round.mix w hw r).child ν).Lam z
      = ∑ t, w t * ∑ ν, (r t).b ν * ((r t).child ν).Lam z := by
    refine Fintype.sum_sigma (fun x : Σ t, (r t).ι => w x.1 * (r x.1).b x.2 *
      ((r x.1).child x.2).Lam z) |>.trans ?_
    exact Finset.sum_congr rfl fun t _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  change ∑ t, w t * (r t).σ z + _ ≤ _
  rw [e1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h t z) (hw t)

theorem FragI.stop (σ : ZMod N → ℝ) (hσ : ∀ z, 0 ≤ σ z) (a G₁ : ZMod N → ℝ) {I₀ e : ℝ}
    (h : I₀ ≤ e + 2 * ∑ z, G₁ z * σ z) : (Round.stop (C := C) σ hσ).FragI a G₁ I₀ e := by
  unfold FragI
  have : ∑ ν : (Round.stop (C := C) σ hσ).ι, (Round.stop (C := C) σ hσ).b ν *
      ((Round.stop (C := C) σ hσ).child ν).I a = 0 :=
    Finset.sum_eq_zero fun ν _ => PEmpty.elim ν
  rw [this]
  change I₀ ≤ 0 + e + 2 * ∑ z, G₁ z * σ z
  linarith

end Round

end BasecaseSetup
end MultilinearJumps

end
