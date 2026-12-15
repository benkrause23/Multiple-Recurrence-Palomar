module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MultipleRecurrence.Nilseq.SymMain
public import MultipleRecurrence.Nilseq.TauQuant
public import MultipleRecurrence.Nilseq.CompatGroup
public import MultipleRecurrence.Nilseq.SplitSymbolCore
public import MultipleRecurrence.Nilseq.SplitSymbolLift

/-! # Property N4 layer: `motion_split_symbol`

`NS/cert:motion#split-symbol`.  The symbol factorization of the residue class (`symbol_core`)
is lifted to a full-map splitting (`lift_core`), and `E` is replaced by its normal representative
`τ_U(E)` (`exists_unique_tau`, `tau_slow`), the discarded factor being absorbed into the middle
one.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace W62B

theorem inExp_of_inExpTo {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {U : MGSub F} {g : AMap F}
    (h : CompatAux.InExpTo U s g) : g.InExp U := by
  intro α
  by_cases hα : deg α ≤ s
  · exact h α hα
  · rw [ClosureAux.coefficients_log_eq_zero g α (not_le.mp hα)]
    exact Submodule.zero_mem _

open TauAux in
theorem budget (t : ℝ) (ht : 2 ≤ t) (s c₁ C₂ Cτ N₀ : ℕ) (hC₂ : 2 ≤ C₂) (hCτ : 2 ≤ Cτ)
    (hN₀ : 2 ≤ N₀)
    (hbud : (t + ((2 + c₁ : ℕ) : ℝ)) ^ c₁ + ((3 * s + 4 : ℕ) : ℝ) * t + ((6 * s + 9 : ℕ) : ℝ) ≤
      bd N₀ t) (P₁ P : ℝ) (N₁ N₂ : ℕ) (hP₁d : P₁ = (t + 2 + c₁) ^ c₁)
    (hPd : P = P₁ + s * (3 * t + 6)) (hN₁d : N₁ = N₀ * C₂ + N₀ + C₂)
    (hN₂d : N₂ = N₁ * Cτ + N₁ + Cτ) :
    P₁ + 4 * t + 6 ≤ bd N₂ t ∧ P₁ ≤ bd N₂ t ∧ P ≤ bd N₂ t ∧ (P + 1 + 2) ^ C₂ ≤ bd N₂ t ∧
      bd Cτ ((P + 1 + 2) ^ C₂) ≤ bd N₂ t := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hP₁ : (t + ((2 + c₁ : ℕ) : ℝ)) ^ c₁ = P₁ := by rw [hP₁d]; push_cast; ring_nf
  have hP₁0 : 0 ≤ P₁ := by rw [hP₁d]; positivity
  have hR : P₁ + 4 * t + 6 ≤ bd N₀ t ∧ P + 3 ≤ bd N₀ t := by
    rw [hP₁] at hbud
    push_cast at hbud
    constructor
    · nlinarith
    · rw [hPd]; nlinarith
  have hN₁ : N₀ ≤ N₁ := by rw [hN₁d]; nlinarith
  have hN₂ : N₁ ≤ N₂ := by rw [hN₂d]; nlinarith
  have hN₁2 : 1 ≤ N₁ := by omega
  have hN₀1 : 1 ≤ N₀ := by omega
  have hC₂1 : 1 ≤ C₂ := by omega
  have hCτ1 : 1 ≤ Cτ := by omega
  have hmono : ∀ x, x ≤ bd N₀ t → x ≤ bd N₂ t := fun x hx =>
    hx.trans (bd_mono_C ht0 hN₀1 (hN₁.trans hN₂))
  have hp3 : P + 3 ≤ bd N₀ t := hR.2
  have hP0 : 0 ≤ P + 3 := by
    have : 0 ≤ P := by rw [hPd]; exact add_nonneg hP₁0 (mul_nonneg hs0 (by linarith))
    linarith
  have hpB : (P + 1 + 2) ^ C₂ ≤ bd N₁ t := by
    have h1 : (P + 1 + 2) ^ C₂ ≤ bd C₂ (P + 3) := by
      unfold bd
      have : P + 1 + 2 = P + 3 := by ring
      rw [this]
      exact pow_le_pow_left₀ hP0 (by linarith [(Nat.cast_nonneg C₂ : (0 : ℝ) ≤ C₂)]) _
    calc _ ≤ bd C₂ (P + 3) := h1
      _ ≤ bd C₂ (bd N₀ t) := bd_mono_q hP0 hp3
      _ ≤ bd N₁ t := by rw [hN₁d]; exact bd_comp ht0 hN₀1 hC₂1
  have hpB0 : 0 ≤ (P + 1 + 2) ^ C₂ := pow_nonneg (by linarith) _
  refine ⟨hmono _ hR.1, hmono _ (by have := hR.1; linarith), hmono _ (by linarith), ?_, ?_⟩
  · exact hpB.trans (bd_mono_C ht0 hN₁2 hN₂)
  · calc _ ≤ bd Cτ (bd N₁ t) := bd_mono_q hpB0 hpB
      _ ≤ bd N₂ t := by rw [hN₂d]; exact bd_comp ht0 hN₁2 hCτ1

end W62B

open W62B

/-- `NS/cert:motion#split-symbol`. Adapted declared basis `w`. -/
theorem motion_split_symbol (s : ℕ) (hs : 1 ≤ s) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ) (hw : AdaptedBasis D w) (t : ℝ),
      2 ≤ t → D.GeometryComplexityLE t →
      ∀ (q : AMap D.filtration), q.Normalized → ∀ (S T₀ : ℕ) (a' : ℤ) (ℓ' r : ℕ),
      1 ≤ r → (r : ℝ) ≤ Real.exp t → Real.exp (-3 * t) / 200 * S ≤ ℓ' → ℓ' ≤ S →
      ∀ (ω₀ : Var → ZMod r) (η : L →ₗ[ℚ] ℚ), (∀ i, rationalLogHeight (η (D.basis i)) ≤ t) →
      ∀ (Fχ : D.Space → ℂ) (ρ : ℝ) (N : Fin 2 → ℕ), Real.exp (-t) ≤ ρ →
      (∀ i, T₀ ≤ N i ∧ N i ≤ 2 * T₀) →
      ObsRegular D (Real.exp t) (fun _ => Fχ) →
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
          Fχ (z • x) = CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x) →
      ρ / 2 ≤ ‖condMean r ω₀ Fχ q (motionBox a' ℓ' N)‖ →
      Real.exp ((t + C) ^ C) ≤ T₀ → Real.exp ((t + C) ^ C) ≤ S →
      ∃ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (m : ℕ)
        (Sp : Splitting D.basis (sides S T₀) (Real.exp ((t + C) ^ C)) m (MGSub.ofGraded D.filtration W) q),
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hw) w W.toSubmodule ∧
        (∃ v : Fin d → D.filtration.AssociatedGraded, Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
          ∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hw).repr (v i) j) ≤ (t + C) ^ C) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((t + C) ^ C) ∧
        (∀ α, deg α = s → ∀ x ∈ (MGSub.ofGraded D.filtration W).U α, η x = 0) ∧
        Sp.E.IsTau D.basis (MGSub.ofGraded D.filtration W) Sp.E := by
  obtain ⟨c₁, hc₁, hcore⟩ := symbol_core s hs
  obtain ⟨C₂, hC₂, hlift⟩ := lift_core s
  obtain ⟨Cτ, hCτ, htau⟩ := tau_slow s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨N₀, hN₀, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C (2 + c₁)) ^ c₁ + Polynomial.C (3 * s + 4) * X + Polynomial.C (6 * s + 9))
  obtain ⟨N₁, hN₁d⟩ : ∃ N₁, N₁ = N₀ * C₂ + N₀ + C₂ := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = N₁ * Cτ + N₁ + Cτ := ⟨_, rfl⟩
  refine ⟨C, by omega, ?_⟩
  intro L _ _ d _ _ _ _ D w hw t ht hgeo q hqn S T₀ a' ℓ' r hr hrt hℓ hℓS ω₀ η hη Fχ ρ N hρ hN hobs
    hvert hmean hT hS
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hb : (t + ((2 + c₁ : ℕ) : ℝ)) ^ c₁ + ((3 * s + 4 : ℕ) : ℝ) * t + ((6 * s + 9 : ℕ) : ℝ) ≤
      TauAux.bd N₀ t := by
    have := hbudget t ht0
    simpa [X, Polynomial.eval₂_pow, TauAux.bd] using this
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := budget t ht s c₁ C₂ Cτ N₀ (by omega) hCτ hN₀ hb
    ((t + 2 + c₁) ^ c₁) (((t + 2 + c₁) ^ c₁) + s * (3 * t + 6)) N₁ C rfl rfl hN₁d hCd
  obtain ⟨l, W, u, hl, hlP, hu, hW, hh, hfr, hfac⟩ := hcore D w hw t ht hgeo q S T₀ a' ℓ' r hr hrt hℓ
    ω₀ η hη Fχ ρ N hρ hN hobs hvert hmean ((Real.exp_le_exp.mpr hb1).trans hT)
    ((Real.exp_le_exp.mpr hb1).trans hS)
  set P₁ : ℝ := (t + 2 + c₁) ^ c₁ with hP₁d
  set P : ℝ := P₁ + s * (3 * t + 6) with hPd
  have hP₁t : t + 2 ≤ P₁ := TauAux.le_bd' (q := t + 2) (by linarith) (by omega)
  have hsP : (0 : ℝ) ≤ s * (3 * t + 6) := by positivity
  have hP₁P : P₁ ≤ P := by linarith
  have htP : t ≤ P := by linarith
  have hsides : ∀ i, Real.exp ((P + 1 + 2) ^ C₂) ≤ sides S T₀ i := by
    intro i
    have h1 : Real.exp ((P + 1 + 2) ^ C₂) ≤ Real.exp ((t + C) ^ C) := Real.exp_le_exp.mpr hb4
    fin_cases i
    · exact h1.trans hS
    · exact h1.trans hT
    · exact h1.trans hT
  have hApos : ∀ i, 0 < sides S T₀ i := fun i => lt_of_lt_of_le (Real.exp_pos _) (hsides i)
  obtain ⟨m, E, Φ, R, hm, hmB, hprod, hEn, hRn, hEs, hΦ, hRr⟩ := hlift D w hw t ht hgeo q hqn P htP
    l W u hl hlP hu hW (fun i j => (hh i j).trans hP₁P) (sides S T₀) hsides hfac
  have hpB0 : 0 ≤ (P + 1 + 2) ^ C₂ := pow_nonneg (by linarith) _
  have hpBt : P ≤ (P + 1 + 2) ^ C₂ :=
    (by linarith : P ≤ P + 1 + 2).trans (le_self_pow₀ (by linarith) (by omega))
  have hbc : BasisControlled D.basis ((P + 1 + 2) ^ C₂) :=
    ⟨by rw [Fintype.card_fin]; exact hgeo.1.trans (htP.trans hpBt),
     fun i j k => ((hgeo.2.2.1 i j k).trans htP).trans hpBt⟩
  obtain ⟨E', hτ⟩ := (exists_unique_tau D.basis (MGSub.ofGraded D.filtration W) E hEn).exists
  have hEs' := htau D.filtration D.basis ((P + 1 + 2) ^ C₂) hpB0 hbc (MGSub.ofGraded D.filtration W)
    (sides S T₀) hApos E E' hEn hEs hτ
  have hvan : TauAux.Vanish 0 E' := TauAux.vanish_of_isTau_left D.basis _ hEn hτ
  obtain ⟨hperp, D', hD'U, hED⟩ := hτ
  have hΦ' : (D' * Φ).InExp (MGSub.ofGraded D.filtration W) :=
    inExp_of_inExpTo ((CompatAux.inExp_inExpTo hD'U s).mul (CompatAux.inExp_inExpTo hΦ s))
  have hheight : ∀ i j, rationalLogHeight
      ((D.filtration.associatedGradedBasis D.basis w hw).repr (u i) j) ≤ (t + C) ^ C :=
    fun i j => (hh i j).trans hb2
  refine ⟨W, m, ⟨E', D' * Φ, R, ?_, (TauAux.normalized_iff_vanish E').mpr hvan, hRn,
    TauAux.isSlow_mono_bound hApos hEs' (Real.exp_le_exp.mpr hb5), hΦ', hRr⟩,
    hW, ⟨u, hu, hheight⟩, hm, hmB.trans (Real.exp_le_exp.mpr ?_), ?_, ?_⟩
  · rw [← hprod, hED, mul_assoc E' D' Φ]
  · exact hb4
  · intro α hα x hx
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [TauAux.deg_zero] at hα
      omega
    have hU : (MGSub.ofGraded D.filtration W).U α = D.filtration.gradedRefiltrationLayer W (deg α) := by
      simp [MGSub.ofGraded, MGSub.pointwise, hα0]
    rw [hU, hα] at hx
    exact NilpotentLieFiltration.frequency_zero_on_refiltered_top D.filtration D.basis w hw W η hfr x hx
  · exact ⟨hperp, 1, inExp_of_inExpTo CompatAux.inExpTo_one, (mul_one E').symm⟩

end MultilinearJumps.Nilseq

end
