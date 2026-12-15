module

public import MultipleRecurrence.Nilseq.Basic

/-!
# Property N4 layer: the motion certificate

Definitions of `cert:motion`: the point of the nilmanifold attached to an `AMap`, observables, probe,
boxes, hypotheses `MotionHyp` and conclusion `MotionConcl`, the pointwise multigraded subalgebra
`MGSub.pointwise` and `MGSub.ofGraded`, `AdaptedBasis`, `condMean`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

section Motion
open scoped BigOperators

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

/-- the point `q(v)Γ` of the nilmanifold, `v ∈ ℤ³`. -/
noncomputable def AMap.point (q : AMap D.filtration) (v : Var → ℤ) : D.Space :=
  QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v
    (D.filtration.realification.polynomialOrbitOfLog q.log
      ((D.filtration.realification.mem_adaptedSubmodule _ _).mp q.coord.property)))

/-- observables `F : [0,1] × G/Γ → ℂ`, one-bounded and Lipschitz with constant `K`
(for the sup metric on `ℝ × G/Γ`, restricted to `[0,1] × G/Γ`). -/
def ObsRegular (K : ℝ) (F : ℝ → D.Space → ℂ) : Prop :=
  (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖F u x‖ ≤ 1) ∧
  letI := D.metricSpace
  LipschitzOnWith (Real.toNNReal K) (Function.uncurry F) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)

/-- `cert:probe`: `v ↦ F_{v mod r}(v₀/S, q(v)Γ)`. -/
noncomputable def probe (r S : ℕ) (F : (Var → ZMod r) → ℝ → D.Space → ℂ) (q : AMap D.filtration)
    (v : Var → ℤ) : ℂ :=
  F (fun i => (v i : ZMod r)) ((v 0 : ℝ) / S) (q.point D v)

/-- the box `I₀ × [1,N₁] × [1,N₂]`, `I₀ = [a₀, a₀ + ℓ₀)`. -/
noncomputable def motionBox (a₀ : ℤ) (ℓ₀ : ℕ) (N : Fin 2 → ℕ) : Finset (Var → ℤ) :=
  translatedIntegerBox ![a₀, 1, 1] ![ℓ₀, N 0, N 1]

/-- the sides `A = (S, T₀, T₀)` -/
def sides (S T₀ : ℕ) : Var → ℝ := ![(S : ℝ), T₀, T₀]

/-- hypotheses of `cert:motion` (source lines 255–270), with parameter `t`. -/
structure MotionHyp (t : ℝ) (q : AMap D.filtration) (S T₀ : ℕ) (a₀ : ℤ) (ℓ₀ r : ℕ)
    (F : (Var → ZMod r) → ℝ → D.Space → ℂ) (N : Fin 2 → Fin 2 → ℕ) : Prop where
  two_le : 2 ≤ t
  geometry : D.GeometryComplexityLE t
  normalized : q.Normalized
  S_pos : 0 < S
  T_pos : 0 < T₀
  interval : 0 ≤ a₀ ∧ a₀ + ℓ₀ ≤ S
  interval_long : Real.exp (-t) * S ≤ ℓ₀
  r_pos : 1 ≤ r
  r_le : (r : ℝ) ≤ Real.exp t
  obs : ∀ ω, ObsRegular D (Real.exp t) (F ω)
  N_range : ∀ b i, T₀ ≤ N b i ∧ N b i ≤ 2 * T₀
  difference : Real.exp (-t) ≤
    ‖(𝔼 v ∈ motionBox a₀ ℓ₀ (N 0), probe D r S F q v) - 𝔼 v ∈ motionBox a₀ ℓ₀ (N 1), probe D r S F q v‖

/-- conclusion of `cert:motion`: a splitting `q = E Φ R` into a multigraded rational `U` of controlled
height at `A = (S,T₀,T₀)` with visible time size `≥ B⁻¹`. -/
def MotionConcl (B : ℝ) (q : AMap D.filtration) (S T₀ : ℕ) : Prop :=
  ∃ (m : ℕ) (U : MGSub D.filtration) (Sp : Splitting D.basis (sides S T₀) B m U q),
    0 < m ∧ (m : ℝ) ≤ B ∧ U.HeightLE D.basis (Real.log B) ∧
    ∃ E' : AMap D.filtration, Sp.E.IsTau D.basis U E' ∧ B⁻¹ ≤ E'.visible D.basis (sides S T₀)

/-! #### the six sub-nodes of `cert:motion` -/

/-- the multigraded algebra `V = ⊕_α v^α 𝔥_{|α|}` attached to a family of subspaces `G_j`
(`G_j = 𝔥_j`); `V_0 = 0`. -/
noncomputable def MGSub.pointwise {F : NilpotentLieFiltration L s} (G : ℕ → Submodule ℚ L)
    (hle : ∀ j, G j ≤ F.layer j)
    (hlie : ∀ {i j : ℕ} {x y : L}, x ∈ G i → y ∈ G j → ⁅x, y⁆ ∈ G (i + j)) : MGSub F where
  U α := if α = 0 then ⊥ else G (deg α)
  le_layer α := by
    by_cases h : α = 0
    · simp [h]
    · simpa [h] using hle (deg α)
  zero_eq := by simp
  lie_mem := by
    intro α β x y hx hy
    by_cases ha : α = 0
    · simp only [ha, ite_true, Submodule.mem_bot] at hx
      subst hx
      simp
    · by_cases hb : β = 0
      · simp only [hb, ite_true, Submodule.mem_bot] at hy
        subst hy
        simp
      · have hab : α + β ≠ 0 := fun h => ha (add_eq_zero.mp h).1
        simp only [ha, hb, hab, ite_false] at hx hy ⊢
        have hd : deg (α + β) = deg α + deg β := map_add _ _ _
        rw [hd]
        exact hlie hx hy

variable {D}

/-- adapted declared basis -/
def AdaptedBasis (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ) : Prop :=
  ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})

/-- the conditional mean of `f(q(v)Γ)` over a box and a residue class `ω₀ mod r`. -/
noncomputable def condMean (r : ℕ) (ω₀ : Var → ZMod r) (f : D.Space → ℂ) (q : AMap D.filtration)
    (box : Finset (Var → ℤ)) : ℂ :=
  𝔼 v ∈ box.filter (fun v => (fun i => (v i : ZMod r)) = ω₀), f (q.point D v)

open NilpotentLieFiltration in
/-- `V_W = ⊕_α v^α 𝔥_{|α|}` for a graded subalgebra `W ≤ 𝔫`, `𝔥_j = {X ∈ 𝔤_j : X mod 𝔤_{j+1} ∈ W_j}`
(source lines 277–279). -/
noncomputable def MGSub.ofGraded (F : NilpotentLieFiltration L s)
    (W : LieSubalgebra ℚ F.AssociatedGraded) : MGSub F :=
  MGSub.pointwise (F.gradedRefiltrationLayer W) (F.gradedRefiltrationLayer_le W)
    (fun hx hy => F.gradedRefiltrationLayer_lie_mem W hx hy)

end Motion

end MultilinearJumps.Nilseq
