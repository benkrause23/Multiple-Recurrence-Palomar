module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MultipleRecurrence.Nilseq.SymMain
public import MultipleRecurrence.Nilseq.TauQuant
public import MultipleRecurrence.Nilseq.SplitSymbolBox

/-! # Property N4 layer: `motion_split_symbol`, the symbol factorization of a residue class

The symbol of `q` on the box `I' × [1,N₁] × [1,N₂]` restricted to a residue class `ω₀ mod r`:
the library step-drop theorem (`exists_translated_step_drop`) applied to the pullback of the probe
niltest along `x ↦ r x + v*`, then transported back to the symbol of `q` itself by
`scalarAffinePullback_transition_factorization` (translation preserves symbols, dilation by `r`
costs a denominator `r^s` and a slow bound factor `(S/ℓ')^s`).
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace W62B

theorem exp_six_ge : (400 : ℝ) ≤ Real.exp 6 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) h3 6
  norm_num at this
  linarith

theorem exp_two_ge : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]; nlinarith

/-- elementary box estimates -/
theorem box_len_bounds {r : ℕ} {len : ℝ} {n : ℕ} {t E1 : ℝ} (hr : 1 ≤ r)
    (hrt : (r : ℝ) ≤ Real.exp t) (hE1 : 1 ≤ E1) (hlen : 2 * Real.exp t * E1 ≤ len)
    (hn : len / r - 1 ≤ n) : E1 ≤ n ∧ len / (2 * r) ≤ n := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have h2r : 2 * (r : ℝ) * E1 ≤ len := by
    have : 2 * (r : ℝ) * E1 ≤ 2 * Real.exp t * E1 := by gcongr
    linarith
  have h3 : 2 * E1 ≤ len / r := by
    rw [le_div_iff₀ hrr]; linarith
  have h5 : 2 ≤ len / r := by linarith
  refine ⟨by linarith, ?_⟩
  have : len / (2 * r) = (len / r) / 2 := by field_simp
  rw [this]; linarith

/-- the symbol of `q` factors at sides `(S,T₀,T₀)` inside a graded subalgebra `W` (library step drop on
the residue-class pullback, then transported back). -/
theorem symbol_core (s : ℕ) (hs : 1 ≤ s) : ∃ c : ℕ, 2 ≤ c ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ) (hw : AdaptedBasis D w) (t : ℝ),
      2 ≤ t → D.GeometryComplexityLE t →
      ∀ (q : AMap D.filtration) (S T₀ : ℕ) (a' : ℤ) (ℓ' r : ℕ),
      1 ≤ r → (r : ℝ) ≤ Real.exp t → Real.exp (-3 * t) / 200 * S ≤ ℓ' →
      ∀ (ω₀ : Var → ZMod r) (η : L →ₗ[ℚ] ℚ), (∀ i, rationalLogHeight (η (D.basis i)) ≤ t) →
      ∀ (Fχ : D.Space → ℂ) (ρ : ℝ) (N : Fin 2 → ℕ), Real.exp (-t) ≤ ρ →
      (∀ i, T₀ ≤ N i ∧ N i ≤ 2 * T₀) →
      ObsRegular D (Real.exp t) (fun _ => Fχ) →
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
          Fχ (z • x) = CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x) →
      ρ / 2 ≤ ‖condMean r ω₀ Fχ q (motionBox a' ℓ' N)‖ →
      Real.exp ((t + 2 + c) ^ c + 4 * t + 6) ≤ T₀ → Real.exp ((t + 2 + c) ^ c + 4 * t + 6) ≤ S →
      ∃ (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (u : Fin d → D.filtration.AssociatedGraded),
        0 < l ∧ (l : ℝ) ≤ Real.exp ((t + 2 + c) ^ c + s * (3 * t + 6)) ∧
        Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hw) w W.toSubmodule ∧
        (∀ i j, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hw).repr (u i) j) ≤
          (t + 2 + c) ^ c) ∧
        (∀ x ∈ W, basisGradeProjection (D.filtration.associatedGradedBasis D.basis w hw) w s x = x →
          D.filtration.gradedFrequency D.basis w hw η x = 0) ∧
        D.filtration.SymbolFactorizationIn D.basis w hw (sides S T₀)
          (D.filtration.realPolynomialSymbolHom D.basis w hw (fun _ => 1) q)
          ((t + 2 + c) ^ c + s * (3 * t + 6)) l W := by
  obtain ⟨c, hc, hstep⟩ := exists_translated_step_drop s hs
  refine ⟨c, hc, ?_⟩
  intro L _ _ d _ _ _ _ D w hw t ht hgeo q S T₀ a' ℓ' r hr hrt hℓ ω₀ η hη Fχ ρ N hρ hN hobs hvert
    hmean hT hS
  obtain ⟨vs, n, hn, hbox⟩ := filter_box_eq r hr ω₀ ![a', 1, 1] ![ℓ', N 0, N 1]
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hr0' : r ≠ 0 := by omega
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set P₁ : ℝ := (t + 2 + c) ^ c with hP₁
  have hP₁0 : 0 ≤ P₁ := by positivity
  have hE1 : 1 ≤ Real.exp P₁ := Real.one_le_exp hP₁0
  have ht0 : 0 ≤ t := by linarith
  have hexp_t : 1 ≤ Real.exp t := Real.one_le_exp ht0
  -- lengths
  have hlen : ∀ i, 2 * Real.exp t * Real.exp P₁ ≤ ((![ℓ', N 0, N 1] i : ℕ) : ℝ) := by
    have h6 := exp_six_ge
    have hS' : Real.exp (P₁ + 4 * t + 6) ≤ S := by exact_mod_cast hS
    have hT' : Real.exp (P₁ + 4 * t + 6) ≤ T₀ := by exact_mod_cast hT
    intro i
    fin_cases i
    · change _ ≤ ((ℓ' : ℕ) : ℝ)
      have h1 : Real.exp (-3 * t) / 200 * Real.exp (P₁ + 4 * t + 6) ≤ ℓ' :=
        le_trans (by gcongr) hℓ
      have h2 : Real.exp (-3 * t) * Real.exp (P₁ + 4 * t + 6) = Real.exp P₁ * Real.exp t * Real.exp 6 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h3 : 0 < Real.exp P₁ * Real.exp t := by positivity
      nlinarith
    · change _ ≤ ((N 0 : ℕ) : ℝ)
      have h2 : Real.exp (P₁ + 4 * t + 6) = Real.exp P₁ * Real.exp t * Real.exp (3 * t + 6) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h4 : (2 : ℝ) ≤ Real.exp (3 * t + 6) := by
        have : Real.exp 6 ≤ Real.exp (3 * t + 6) := Real.exp_le_exp.mpr (by linarith)
        linarith [exp_six_ge]
      have h3 : 0 < Real.exp P₁ * Real.exp t := by positivity
      have hTN : (T₀ : ℝ) ≤ N 0 := by exact_mod_cast (hN 0).1
      have h5 := mul_le_mul_of_nonneg_left h4 h3.le
      rw [← h2] at h5
      nlinarith
    · change _ ≤ ((N 1 : ℕ) : ℝ)
      have h2 : Real.exp (P₁ + 4 * t + 6) = Real.exp P₁ * Real.exp t * Real.exp (3 * t + 6) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h4 : (2 : ℝ) ≤ Real.exp (3 * t + 6) := by
        have : Real.exp 6 ≤ Real.exp (3 * t + 6) := Real.exp_le_exp.mpr (by linarith)
        linarith [exp_six_ge]
      have h3 : 0 < Real.exp P₁ * Real.exp t := by positivity
      have hTN : (T₀ : ℝ) ≤ N 1 := by exact_mod_cast (hN 1).1
      have h5 := mul_le_mul_of_nonneg_left h4 h3.le
      rw [← h2] at h5
      nlinarith
  have hnb : ∀ i, Real.exp P₁ ≤ (n i : ℝ) ∧ ((![ℓ', N 0, N 1] i : ℕ) : ℝ) / (2 * r) ≤ n i :=
    fun i => box_len_bounds hr hrt hE1 (hlen i) (hn i)
  have hnpos : ∀ i, 0 < n i := fun i => by
    have h1 : (0 : ℝ) < n i := lt_of_lt_of_le (Real.exp_pos _) (hnb i).1
    exact_mod_cast h1
  -- the probe and its pullback
  set T := nilOf D t q Fχ hobs with hTdef
  set U := T.scalarAffinePullback (((r : ℤ) : ℚ)) (fun i => ((vs i : ℤ) : ℚ)) with hU
  have hUeval : ∀ x, U.eval x = Fχ (q.point D (fun i => (r : ℤ) * x i + vs i)) := fun x =>
    T.scalarAffinePullback_eval_integer (r : ℤ) vs x
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr0'
  have hmean' : 𝔼 x ∈ translatedIntegerBox (fun _ : Var => (0 : ℤ)) n, U.eval x =
      condMean r ω₀ Fχ q (motionBox a' ℓ' N) := by
    rw [translatedIntegerBox_zero]
    unfold condMean motionBox
    rw [hbox, Finset.expect_image]
    · exact Finset.expect_congr rfl (fun x _ => hUeval x)
    · intro x _ y _ hxy
      funext i
      have := congrFun hxy i
      simp only [add_left_inj] at this
      exact mul_left_cancel₀ hr0 this
  have hTc : T.ComplexityLE (t + 2) := by
    refine ⟨RationalFilteredNilmanifold.GeometryComplexityLE.mono D hgeo (by linarith), ?_⟩
    change Real.log (2 + ((1 : NNReal) : ℝ) + ((Real.toNNReal (Real.exp t) : NNReal) : ℝ)) ≤ t + 2
    rw [Real.coe_toNNReal _ (Real.exp_pos t).le, Real.log_le_iff_le_exp (by positivity)]
    have h2 : Real.exp (t + 2) = Real.exp t * Real.exp 2 := Real.exp_add _ _
    have := exp_two_ge
    push_cast
    nlinarith
  have hbias : Real.exp (-(t + 2)) ≤ ‖𝔼 x ∈ translatedIntegerBox (fun _ : Var => (0 : ℤ)) n, U.eval x‖ := by
    rw [hmean']
    have h1 : Real.exp (-(t + 2)) = Real.exp (-t) * Real.exp (-2) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg]
      have : (Real.exp 2)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) exp_two_ge
      linarith
    have h3 := Real.exp_pos (-t)
    nlinarith
  have hσ : (Fintype.card Var : ℝ) ≤ t + 2 := by simp; linarith
  have hcsf := hstep D w hw (t + 2) (by linarith) hσ U hTc η
    (fun i => (hη i).trans (by linarith)) hvert (fun _ => 0) n hnpos
    (fun i => (hnb i).1) hbias
  obtain ⟨l₁, W, u, hl₁, hl₁p, hu, hW, hh, hfr, hfac⟩ :=
    NilpotentLieFiltration.ControlledSymbolFactorization.exists_in D.filtration D.basis w hw hcsf
  have hq0 : (0 : ℝ) ≤ 3 * t + 6 := by linarith
  have hHpos : ∀ i, 0 < sides S T₀ i := by
    have hS0 : (0 : ℝ) < S := lt_of_lt_of_le (Real.exp_pos _) (by exact_mod_cast hS)
    have hT0 : (0 : ℝ) < T₀ := lt_of_lt_of_le (Real.exp_pos _) (by exact_mod_cast hT)
    intro i
    fin_cases i
    · exact hS0
    · exact hT0
    · exact hT0
  have hexpq : Real.exp (-(3 * t + 6)) ≤ Real.exp (-3 * t) / 400 := by
    have h1 : Real.exp (-(3 * t + 6)) = Real.exp (-3 * t) * (Real.exp 6)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    have h2 : (Real.exp 6)⁻¹ ≤ 400⁻¹ := inv_anti₀ (by norm_num) exp_six_ge
    rw [h1]
    have h3 := Real.exp_pos (-3 * t)
    nlinarith
  have hphys : ∀ i, Real.exp (-(3 * t + 6)) *
      (|((((1 : ℤ) : ℚ) / (r : ℚ) : ℚ) : ℝ)| * sides S T₀ i) ≤ (fun i => (n i : ℝ)) i := by
    intro i
    have habs : |((((1 : ℤ) : ℚ) / (r : ℚ) : ℚ) : ℝ)| = 1 / r := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
    rw [habs]
    have hnbi := (hnb i).2
    have hexp0 := Real.exp_pos (-(3 * t + 6))
    have hhalf : Real.exp (-(3 * t + 6)) ≤ 1 / 2 := by
      have h1 : Real.exp (-(3 * t + 6)) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-6) = (Real.exp 6)⁻¹ := Real.exp_neg 6
      have h3 : (Real.exp 6)⁻¹ ≤ 400⁻¹ := inv_anti₀ (by norm_num) exp_six_ge
      linarith
    fin_cases i
    · change Real.exp (-(3 * t + 6)) * (1 / r * (S : ℝ)) ≤ (n 0 : ℝ)
      have hn0 : (ℓ' : ℝ) / (2 * r) ≤ n 0 := hnb 0 |>.2
      have h1 : (S : ℝ) * Real.exp (-(3 * t + 6)) ≤ (ℓ' : ℝ) / 2 := by
        have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
        nlinarith
      have h2 : Real.exp (-(3 * t + 6)) * (1 / r * (S : ℝ)) = ((S : ℝ) * Real.exp (-(3 * t + 6))) / r := by
        field_simp
      rw [h2]
      calc _ ≤ ((ℓ' : ℝ) / 2) / r := by gcongr
        _ = (ℓ' : ℝ) / (2 * r) := by field_simp
        _ ≤ _ := hn0
    · change Real.exp (-(3 * t + 6)) * (1 / r * (T₀ : ℝ)) ≤ (n 1 : ℝ)
      have hn0 : (N 0 : ℝ) / (2 * r) ≤ n 1 := hnb 1 |>.2
      have hTN : (T₀ : ℝ) ≤ N 0 := by exact_mod_cast (hN 0).1
      calc _ ≤ (1 / 2) * (1 / r * (T₀ : ℝ)) := by gcongr
        _ = (T₀ : ℝ) / (2 * r) := by field_simp
        _ ≤ (N 0 : ℝ) / (2 * r) := by gcongr
        _ ≤ _ := hn0
    · change Real.exp (-(3 * t + 6)) * (1 / r * (T₀ : ℝ)) ≤ (n 2 : ℝ)
      have hn0 : (N 1 : ℝ) / (2 * r) ≤ n 2 := hnb 2 |>.2
      have hTN : (T₀ : ℝ) ≤ N 1 := by exact_mod_cast (hN 1).1
      calc _ ≤ (1 / 2) * (1 / r * (T₀ : ℝ)) := by gcongr
        _ = (T₀ : ℝ) / (2 * r) := by field_simp
        _ ≤ (N 1 : ℝ) / (2 * r) := by gcongr
        _ ≤ _ := hn0
  have htr := T.scalarAffinePullback_transition_factorization D.basis w hw ((r : ℤ) : ℚ) 1
    (fun i => ((vs i : ℤ) : ℚ)) (fun _ => 0) (fun i => -((vs i : ℤ) : ℚ) / ((r : ℤ) : ℚ)) hfac
    1 r one_ne_zero (by omega)
    (by push_cast; field_simp)
    (fun i => by push_cast; field_simp; ring)
    (fun i => by exact_mod_cast hnpos i) hHpos hq0 hphys
  have hsym := (T.scalarAffinePullback (1 : ℚ) (fun _ => 0)).symbol_eq_of_orbit_eq T
    (pullback_one_orbit D T) D.basis w hw
  rw [hsym] at htr
  refine ⟨l₁ * r ^ s, W, u, Nat.mul_pos hl₁ (Nat.pow_pos hr), ?_, hu, hW, hh, hfr, htr⟩
  push_cast
  have h1 : ((r : ℝ)) ^ s ≤ Real.exp (s * (3 * t + 6)) := by
    calc (r : ℝ) ^ s ≤ Real.exp t ^ s := pow_le_pow_left₀ hrr.le hrt s
      _ = Real.exp (s * t) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        nlinarith)
  rw [Real.exp_add]
  exact mul_le_mul hl₁p h1 (by positivity) (Real.exp_pos _).le

end W62B

end MultilinearJumps.Nilseq

end
