module

public import OAI.Combinatorics.Progressions.Linear.ShiftFailurePositiveBasis

/-! # Common positive bases that remember closeness to the given tests

Forks of `OAI.Erdos3.RationalFilteredNilmanifold.exists_common_positive_basis` and
`exists_common_model_positive_basis` with one extra conjunct: the projected test `S h` is within
`exp (-p) / 2` of the given test `T h` against the weight. -/

@[expose] public section

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators
open Module CircleFourier

namespace MultilinearJumps.RecoveryBasis

/-- Adapted from `OAI.Erdos3.RationalFilteredNilmanifold.exists_common_positive_basis`
(vendor/openai-math, Apache-2.0), with the closeness conjunct added. -/
theorem exists_common_positive_basis_close :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (H : Finset G), H.Nonempty →
      ∀ (T : G → D.Niltest (fun _ : Unit => 1)) {p delta : ℝ}, 0 ≤ p →
      Real.exp (-p) ≤ delta →
      (∀ h ∈ H, (T h).UnitIntervalValued) →
      (∀ h ∈ H, (T h).ComplexityLE p) → (∀ h ∈ H, (T h).normBound ≤ 1) →
      ∀ {N : ℕ} [NeZero N] (weight : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ n, ‖weight h n‖ ≤ Real.exp p) →
      (∀ h ∈ H, delta < (𝔼 n, weight h n * (T h).evalCyclic N (fun _ => n)).re) →
      ∃ (m : ℕ) (H' : Finset G) (eta : G → Fin m → L →ₗ[ℚ] ℚ)
        (U : G → Fin m → D.Niltest (fun _ : Unit => 1)) (S : G → D.Niltest (fun _ : Unit => 1)),
        m ≤ d ∧ H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        ∀ h ∈ H',
          (∀ j i, rationalLogHeight (eta h j (D.basis i)) ≤ (p + C) ^ C) ∧
          (∀ j, (U h j).ComplexityLE ((p + C) ^ C) ∧ (U h j).orbit = (S h).orbit ∧
            (U h j).normBound ≤ 1) ∧
          (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
            (U h j).observable (z • x) = character
              ((realifyFunctional (eta h j) z.coord : ℝ) : CircleFourier.Circle) *
                (U h j).observable x) ∧
          (∀ j, Real.exp (-((p + C) ^ C)) < ‖𝔼 n, weight h n * (U h j).evalCyclic N (fun _ => n)‖) ∧
          LinearIndependent ℚ (fun j => (eta h j).comp (D.filtration.layer s).subtype) ∧
          (S h).UnitIntervalValued ∧ (S h).ComplexityLE ((p + C) ^ C) ∧ (S h).orbit = (T h).orbit ∧
          (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s →
            (∀ j, realifyFunctional (eta h j) z.coord = 0) → ∀ x,
              (S h).observable (z • x) = (S h).observable x) ∧
          delta / 2 < (𝔼 n, weight h n * (S h).evalCyclic N (fun _ => n)).re ∧
          ‖(𝔼 n, weight h n * (T h).evalCyclic N (fun _ => n)) -
            (𝔼 n, weight h n * (S h).evalCyclic N (fun _ => n))‖ ≤ Real.exp (-p) / 2 := by
  classical
  obtain ⟨c, _, hbasis⟩ := Niltest.exists_quantitative_positive_basis
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C c) ^ c + 1)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ s d _ _ _ _ D H hH T p delta hp hdelta hT hTc hcap N _ weight hweight hviolation
  obtain ⟨hbase, hhbase⟩ := hH
  let pick (h : G) := if h ∈ H then h else hbase
  have hpick (h : G) : pick h ∈ H := by
    dsimp only [pick]
    split_ifs with hh
    · exact hh
    · exact hhbase
  have hchoices (h : G) := hbasis (T (pick h)) hp (hT _ (hpick h)) (hTc _ (hpick h))
    (hcap _ (hpick h)) (weight (pick h)) (hweight _ (hpick h))
  choose m eta U S hm hheight hU hvert hcorr hlin hS hSc hSo hinv herr using hchoices
  have hd : (d : ℝ) ≤ p := (hTc hbase hhbase).1.1
  have hpexp : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  obtain ⟨a, _, H', hsub, ha, hsame, hlarge⟩ :=
    exists_common_bounded_moduli H ⟨hbase, hhbase⟩ (fun h (_ : Unit) => m h) hp
      (fun h _ _ => ((Nat.cast_le.mpr (hm h)).trans hd).trans hpexp)
  let index (h : G) (hh : h ∈ H') : Fin (m a) ≃ Fin (m h) :=
    (finCongr (congrFun (hsame h hh) ())).symm
  let eta' (h : G) (j : Fin (m a)) : L →ₗ[ℚ] ℚ :=
    if hh : h ∈ H' then eta h (index h hh j) else 0
  let U' (h : G) (j : Fin (m a)) : D.Niltest (fun _ : Unit => 1) :=
    if hh : h ∈ H' then U h (index h hh j) else Niltest.const D (fun _ => 1) 0
  have hbud : p + (p + c) ^ c + 1 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcC : (p + c) ^ c ≤ (p + C) ^ C := by linarith
  have hpC : p + 1 ≤ (p + C) ^ C := by
    have hn : 0 ≤ (p + c) ^ c := by positivity
    linarith
  have hlarge' : Real.exp (-(p + 1)) * H.card ≤ (H'.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hlarge
  refine ⟨m a, H', eta', U', S, hm a, hsub, ⟨a, ha⟩,
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpC))
      (Nat.cast_nonneg _)).trans hlarge', ?_⟩
  intro h hh
  have hpickh : pick h = h := ite_eq_left (hsub hh)
  simp only [eta', U', dite_eq_left hh]
  refine ⟨(fun j i => (hheight h (index h hh j) i).trans hcC), ?_,
    (fun j => hvert h (index h hh j)), ?_, ?_, hS h, (hSc h).mono hcC, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hU h (index h hh j)).1.mono hcC,
      (hU h (index h hh j)).2.1.trans (hSo h).symm, (hU h (index h hh j)).2.2⟩
  · intro j
    have ht := (Real.exp_le_exp.mpr (neg_le_neg hcC)).trans_lt (hcorr h (index h hh j))
    simpa only [hpickh] using ht
  · exact (hlin h).comp (index h hh) (index h hh).injective
  · simpa only [hpickh] using hSo h
  · intro z hz hzero x
    apply hinv h z hz _ x
    intro i
    obtain ⟨j, rfl⟩ := (index h hh).surjective i
    exact hzero j
  · have he : ‖(𝔼 n, weight h n * (T h).evalCyclic N (fun _ => n)) -
        (𝔼 n, weight h n * (S h).evalCyclic N (fun _ => n))‖ ≤ Real.exp (-p) / 2 := by
      simpa only [hpickh] using herr h
    exact ⟨positive_violation_of_norm_sub_le (hviolation h (hsub hh)) he (by linarith), he⟩

/-- Adapted from `OAI.Erdos3.RationalFilteredNilmanifold.exists_common_model_positive_basis`
(vendor/openai-math, Apache-2.0), with the closeness conjunct added. -/
theorem exists_common_model_positive_basis_close (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)]
      [∀ h, TopologicalSpace (ℝ ⊗[ℚ] L h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L h)]
      [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L h)] [∀ h, T2Space (ℝ ⊗[ℚ] L h)] {d : G → ℕ}
      (D : ∀ h, RationalFilteredNilmanifold (L h) s (d h))
      (T : ∀ h, (D h).Niltest (fun _ : Unit => 1)) (H : Finset G), H.Nonempty →
      ∀ {p delta : ℝ}, 0 ≤ p → Real.exp (-p) ≤ delta → (∀ h, (T h).ComplexityLE p) →
      (∀ h ∈ H, (T h).UnitIntervalValued) →
      ∀ {N : ℕ} [NeZero N] (weight : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ n, ‖weight h n‖ ≤ Real.exp p) →
      (∀ h ∈ H, delta < (𝔼 n, weight h n * (T h).evalCyclic N (fun _ => n)).re) →
      ∃ h₀ ∈ H, ∃ E : RationalFilteredNilmanifold (L h₀) s (d h₀),
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∃ (m : ℕ) (H' : Finset G) (eta : G → Fin m → L h₀ →ₗ[ℚ] ℚ)
          (U : G → Fin m → E.Niltest (fun _ : Unit => 1)) (S : G → E.Niltest (fun _ : Unit => 1)),
          m ≤ d h₀ ∧ H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H',
            (∀ j i, rationalLogHeight (eta h j (E.basis i)) ≤ (p + C) ^ C) ∧
            (∀ j, (U h j).ComplexityLE ((p + C) ^ C) ∧ (U h j).orbit = (S h).orbit ∧
              (U h j).normBound ≤ 1) ∧
            (∀ j z, z ∈ E.filtration.realification.subgroup s → ∀ x,
              (U h j).observable (z • x) = character
                ((realifyFunctional (eta h j) z.coord : ℝ) : CircleFourier.Circle) *
                  (U h j).observable x) ∧
            (∀ j, Real.exp (-((p + C) ^ C)) <
              ‖𝔼 n, weight h n * (U h j).evalCyclic N (fun _ => n)‖) ∧
            LinearIndependent ℚ (fun j => (eta h j).comp (E.filtration.layer s).subtype) ∧
            (S h).UnitIntervalValued ∧ (S h).ComplexityLE ((p + C) ^ C) ∧
            (∀ z : E.RealGroup, z ∈ E.filtration.realification.subgroup s →
              (∀ j, realifyFunctional (eta h j) z.coord = 0) → ∀ x,
                (S h).observable (z • x) = (S h).observable x) ∧
            delta / 2 < (𝔼 n, weight h n * (S h).evalCyclic N (fun _ => n)).re ∧
            ‖(𝔼 n, weight h n * (T h).evalCyclic N (fun _ => n)) -
              (𝔼 n, weight h n * (S h).evalCyclic N (fun _ => n))‖ ≤ Real.exp (-p) / 2 := by
  classical
  obtain ⟨c, _, hmodels⟩ := exists_common_variable_dimension_niltest_model s
  obtain ⟨k, _, hbases⟩ := exists_common_positive_basis_close
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + 1 + (X + 1 + Polynomial.C c) ^ c + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + Polynomial.C k) ^ k)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ _ _ _ _ d D T H hH p delta hp hdelta hTc hT N _ weight hweight hviolation
  let T₀ : ∀ h, (D h).Niltest (fun _ : Unit => 1) := fun h =>
    if hh : h ∈ H then (T h).withUnitBound (hT h hh).norm_le_one else T h
  have hTc₀ (h) : (T₀ h).ComplexityLE (p + 1) := by
    by_cases hh : h ∈ H
    · simpa only [T₀, dite_eq_left hh] using
        (T h).withUnitBound_complexity (hT h hh).norm_le_one (hTc h)
    · simpa only [T₀, dite_eq_right hh] using (hTc h).mono (by linarith : p ≤ p + 1)
  have hT₀ (h) (hh : h ∈ H) : (T₀ h).UnitIntervalValued := by
    simp only [T₀, dite_eq_left hh]
    exact hT h hh
  have hcap₀ (h) (hh : h ∈ H) : (T₀ h).normBound ≤ 1 := by
    simp only [T₀, dite_eq_left hh]
    exact le_rfl
  have hvalue₀ (h) (hh : h ∈ H) (x : Unit → ℤ) : (T₀ h).eval x = (T h).eval x := by
    simp only [T₀, dite_eq_left hh, Niltest.withUnitBound_eval]
  let q := p + 1 + (p + 1 + c) ^ c + 2
  have hpow : 0 ≤ (p + 1 + c) ^ c := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hmodelq : (p + 1 + c) ^ c ≤ q := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := hp.trans hpq
  have hbud : q + (q + k) ^ k ≤ (p + C) ^ C := by
    simpa [Q, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by
    have hh : 0 ≤ (q + k) ^ k := by positivity
    linarith
  have hbaseC : (q + k) ^ k ≤ (p + C) ^ C := by linarith
  have hloss : (p + 1 + c) ^ c + (q + k) ^ k ≤ (p + C) ^ C := by linarith
  obtain ⟨h₀, hh₀, E, hE, H₁, P, hsub₁, hh₀', hlarge₁, hP⟩ :=
    hmodels D T₀ H hH (by linarith : 0 ≤ p + 1) hTc₀
  have hPc (h) (hh : h ∈ H₁) : (P h).ComplexityLE q := (hP h hh).1.mono hmodelq
  have hPunit (h) (hh : h ∈ H₁) : (P h).UnitIntervalValued := (hP h hh).2.2.2 (hT₀ h (hsub₁ hh))
  have hPcap (h) (hh : h ∈ H₁) : (P h).normBound ≤ 1 := by
    rw [(hP h hh).2.1]
    exact hcap₀ h (hsub₁ hh)
  have hPvalue (h) (hh : h ∈ H₁) (n : ZMod N) :
      (P h).evalCyclic N (fun _ => n) = (T h).evalCyclic N (fun _ => n) :=
    ((hP h hh).2.2.1 _).trans (hvalue₀ h (hsub₁ hh) _)
  have hPviolation (h) (hh : h ∈ H₁) :
      delta < (𝔼 n, weight h n * (P h).evalCyclic N (fun _ => n)).re := by
    simpa only [hPvalue h hh] using hviolation h (hsub₁ hh)
  obtain ⟨m, H₂, eta, U, S, hm, hsub₂, hnonempty, hlarge₂, hbasis⟩ :=
    hbases E H₁ ⟨h₀, hh₀'⟩ P hq0
      ((Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hdelta) hPunit hPc hPcap weight
      (fun h hh n => (hweight h (hsub₁ hh) n).trans (Real.exp_le_exp.mpr hpq)) hPviolation
  refine ⟨h₀, hh₀, E, hE.mono E (hmodelq.trans hqC), m, H₂, eta, U, S, hm,
    hsub₂.trans hsub₁, hnonempty, ?_, ?_⟩
  · calc
      Real.exp (-((p + C) ^ C)) * H.card ≤
          Real.exp (-((p + 1 + c) ^ c + (q + k) ^ k)) * H.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hloss)) (Nat.cast_nonneg _)
      _ = Real.exp (-((q + k) ^ k)) * (Real.exp (-((p + 1 + c) ^ c)) * H.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((q + k) ^ k)) * H₁.card :=
        mul_le_mul_of_nonneg_left hlarge₁ (Real.exp_pos _).le
      _ ≤ H₂.card := hlarge₂
  · intro h hh
    obtain ⟨hheight, hU, hvert, hcorr, hlin, hS, hSc, _, hinv, hv⟩ := hbasis h hh
    refine ⟨(fun j i => (hheight j i).trans hbaseC),
      (fun j => ⟨(hU j).1.mono hbaseC, (hU j).2⟩), hvert,
      (fun j => (Real.exp_le_exp.mpr (neg_le_neg hbaseC)).trans_lt (hcorr j)),
      hlin, hS, hSc.mono hbaseC, hinv, hv.1, ?_⟩
    have he := hv.2
    have hP : ∀ n, weight h n * (P h).evalCyclic N (fun _ => n) =
        weight h n * (T h).evalCyclic N (fun _ => n) := fun n => by
      rw [hPvalue h (hsub₂ hh) n]
    simp only [hP] at he
    exact he.trans (by
      have : Real.exp (-q) ≤ Real.exp (-p) := Real.exp_le_exp.mpr (neg_le_neg hpq)
      linarith)

end MultilinearJumps.RecoveryBasis

end
