module

public import MultipleRecurrence.Nilseq.Motion

/-!
# Property N4 layer: the quotient by the last layer

The graded subalgebra `H₁`, its filtration, the quotient `H₁ / 𝔥_s`, the reduction map `Π = PiMap`,
the pullback `MGSub.pullbackPi`, `AMap.val`, and the controlledness predicate `PiControlled`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

/-! #### quotient by the last layer (sub-nodes 4-6) -/

section Quot
open scoped BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

noncomputable abbrev H1 : LieSubalgebra ℚ L := F.gradedRefiltrationSubalgebra W
noncomputable abbrev FH : NilpotentLieFiltration (H1 F W) (s + 1) := F.gradedRefiltration W
abbrev Hq := ↥(H1 F W) ⧸ (FH F W).layerIdeal (s + 1)
noncomputable abbrev FHq : NilpotentLieFiltration (Hq F W) s := (FH F W).quotientTop

noncomputable def H1incl : (FH F W).Group →* F.Group :=
  NilpotentLieBCHGroup.mapOfSteps (hL := (FH F W).lowerCentralSeries_eq_bot)
    (hM := F.lowerCentralSeries_eq_bot) (H1 F W).incl

/-- `V = V_W` as an `MGSub` (`W` graded). -/
noncomputable abbrev Vsub : MGSub F := MGSub.ofGraded F W

/-- the rational reduction map `𝔥_1 = H₁ → H₁/𝔥_s`, as a linear map -/
noncomputable def redQ : H1 F W →ₗ[ℚ] Hq F W :=
  (lieQuotientMap ((FH F W).layerIdeal (s + 1))).toLinearMap

/-- `ℝ ⊗ H₁ ↪ ℝ ⊗ L` -/
noncomputable def inclR : ℝ ⊗[ℚ] H1 F W →ₗ[ℝ] ℝ ⊗[ℚ] L :=
  (H1 F W).incl.toLinearMap.baseChange ℝ

/-- `ℝ ⊗ H₁ → ℝ ⊗ (H₁/𝔥_s)` -/
noncomputable def redR : ℝ ⊗[ℚ] H1 F W →ₗ[ℝ] ℝ ⊗[ℚ] Hq F W := (redQ F W).baseChange ℝ

/-- `ḡ` is a coefficientwise reduction of `g`: the `α`-coefficient of `log g` lies in `ℝ ⊗ H₁` (this is
the case on `exp V`) and that of `log ḡ` is its image modulo `𝔥_s`.  (Source lines 289-290.) -/
def PiRel (g : AMap F) (gb : AMap (FHq F W)) : Prop :=
  ∀ α, ∃ x : ℝ ⊗[ℚ] H1 F W, inclR F W x = coefficients g.log α ∧ coefficients gb.log α = redR F W x

/-- `Π : V → ā` of source lines 289-290: coefficientwise reduction of `exp V ⊆ 𝒜(F)` modulo `𝔥_s`
(the map `𝔥_1 → 𝔥_1/𝔥_s`).  Concrete definition: the (unique, by injectivity of `inclR` and
`AMap.ext`) `ḡ` with `PiRel g ḡ` when it exists, and `1` otherwise (junk off `exp V`); the
characterization is `PiMap_rel` / `PiMap_coefficient`. -/
noncomputable def PiMap (g : AMap F) : AMap (FHq F W) :=
  open Classical in if h : ∃ gb, PiRel F W g gb then h.choose else 1

/-- `U = Π⁻¹ Ū ⊆ V`: `U_α = {x ∈ V_α : x ∈ H₁, x mod 𝔥_s ∈ Ū_α}` (concrete). -/
noncomputable def MGSub.pullbackPi (Ubar : MGSub (FHq F W)) : MGSub F where
  U α := (Vsub F W).U α ⊓ ((Ubar.U α).comap (redQ F W)).map (H1 F W).incl.toLinearMap
  le_layer α := inf_le_left.trans ((Vsub F W).le_layer α)
  zero_eq := by rw [(Vsub F W).zero_eq]; exact bot_inf_eq _
  lie_mem := by
    intro α β x y hx hy
    refine ⟨(Vsub F W).lie_mem hx.1 hy.1, ?_⟩
    obtain ⟨x', hx', rfl⟩ := hx.2
    obtain ⟨y', hy', rfl⟩ := hy.2
    refine ⟨⁅x', y'⁆, ?_, rfl⟩
    change redQ F W ⁅x', y'⁆ ∈ Ubar.U (α + β)
    have : redQ F W ⁅x', y'⁆ = ⁅redQ F W x', redQ F W y'⁆ :=
      (lieQuotientMap ((FH F W).layerIdeal (s + 1))).map_lie x' y'
    rw [this]
    exact Ubar.lie_mem hx' hy'

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)

/-- the real group element `q(v)` (not modulo `Γ`) -/
noncomputable def AMap.val (q : AMap D.filtration) (v : Var → ℤ) : D.RealGroup :=
  D.filtration.realification.polynomialOrbitEval (fun _ : Var => 1) v
    (D.filtration.realification.polynomialOrbitOfLog q.log
      ((D.filtration.realification.mem_adaptedSubmodule _ _).mp q.coord.property))

/-- `Π` is controlled with respect to the bases `b`, `b̄` at parameter `t`:
(i) the coefficients of `Π g` are bounded by those of `g` (the `Θ` of the source is a polynomial of
controlled coefficients); and (ii) there is a *controlled lift* `ḡ ↦ g ∈ exp V` with `Π g = ḡ`, obtained
coefficientwise by one rational linear section of `𝔥_1 → 𝔥_1/𝔥_s` (source line 301, "lift the outside
factors ... as before"): it preserves normalization, transfers slowness at a cost `e^t`, and transfers
a common denominator `m̄` to the common denominator `K m̄` with one fixed `K ≤ e^t`. -/
def PiControlled {ι ιb : Type*} [Fintype ι] [Fintype ιb] (b : Module.Basis ι ℚ L)
    (bbar : Module.Basis ιb ℚ (Hq F W)) (t : ℝ) : Prop :=
  (∀ (g : AMap F), g.InExp (Vsub F W) → ∀ α j,
    |(PiMap F W g).coef bbar α j| ≤ Real.exp t * ∑ i, |g.coef b α i|) ∧
  ∃ lift : AMap (FHq F W) → AMap F,
    (∀ gb, gb.Normalized →
      (lift gb).InExp (Vsub F W) ∧ (lift gb).Normalized ∧ PiMap F W (lift gb) = gb) ∧
    (∀ (A : Var → ℝ) (B : ℝ) gb, gb.Normalized → gb.IsSlow bbar A B →
      (lift gb).IsSlow b A (Real.exp t * B)) ∧
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ Real.exp t ∧
      ∀ (mb : ℕ) gb, gb.Normalized → gb.IsRational bbar mb → (lift gb).IsRational b (K * mb)

end Quot

end MultilinearJumps.Nilseq
