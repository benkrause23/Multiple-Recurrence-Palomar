module

public import MultipleRecurrence.Nilseq.CompatLA2
public import MultipleRecurrence.Nilseq.CompatUnique

/-! # Compatibility of splittings: common splitting

`compat_common_splitting` ([NS] `cert:compat`): splittings of the same `q` into finitely many
`U_k` have a common splitting into the intersection, with constants independent of the number of
subalgebras.  The proof is the degree-by-degree induction of the source: at each stage the outside
factors `E, R` already satisfy `E⁻¹ q R⁻¹ ∈ exp U_k` through degree `j` for every `k`; in degree
`j + 1` the decompositions `v = a_k + y_k + w_k` coming from the splittings (the factors
`E⁻¹ E_k`, `R_k R⁻¹` lie in `exp U_k` through degree `j` by `unique_core`, so the degree `j + 1`
coefficient of the product is the sum of the coefficients modulo `U_k`) are combined by the
simultaneous step `simul_step` over at most `dim L + 1` subspaces, which is where the constant
becomes independent of the number of subalgebras.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace CompatAux

/-! ### budgets -/

/-- the tower `bd c₁ (bd c₂ (⋯ P))` -/
noncomputable def bdTower : List ℕ → ℝ → ℝ
  | [], P => P
  | c :: cs, P => TauAux.bd c (bdTower cs P)

theorem bdTower_nonneg {P : ℝ} (hP : 0 ≤ P) : ∀ cs : List ℕ, 0 ≤ bdTower cs P
  | [] => hP
  | c :: cs => by
    unfold bdTower TauAux.bd
    have := bdTower_nonneg hP cs
    positivity

theorem exists_bd_tower : ∀ (cs : List ℕ), (∀ c ∈ cs, 1 ≤ c) →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ P : ℝ, 0 ≤ P → bdTower cs P ≤ TauAux.bd C P
  | [], _ => ⟨1, le_rfl, fun P _ => by simp [bdTower, TauAux.bd]⟩
  | c :: cs, h => by
    obtain ⟨C', hC', hle⟩ := exists_bd_tower cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc : 1 ≤ c := h c (List.mem_cons_self ..)
    refine ⟨C' * c + C' + c, by nlinarith, fun P hP => ?_⟩
    calc bdTower (c :: cs) P = TauAux.bd c (bdTower cs P) := rfl
      _ ≤ TauAux.bd c (TauAux.bd C' P) := TauAux.bd_mono_q (bdTower_nonneg hP cs) (hle P hP)
      _ ≤ TauAux.bd (C' * c + C' + c) P := TauAux.bd_comp hP hC' hc

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}

/-- the degree `j+1` coefficient of a product of three maps in `exp U` through degree `j` -/
theorem coefficients_mul3_sub_mem {U : MGSub F} {j : ℕ} {g h k : AMap F} (hg : InExpTo U j g)
    (hh : InExpTo U j h) (hk : InExpTo U j k) (α : MultiIndex) (hα : deg α = j + 1) :
    coefficients (g * h * k).log α - coefficients g.log α - coefficients h.log α -
      coefficients k.log α ∈ U.real α := by
  have e1 := coefficients_mul_sub_mem hg hh α hα
  have e2 := coefficients_mul_sub_mem (hg.mul hh) hk α hα
  have : coefficients (g * h * k).log α - coefficients g.log α - coefficients h.log α -
      coefficients k.log α = (coefficients (g * h * k).log α - coefficients (g * h).log α -
        coefficients k.log α) + (coefficients (g * h).log α - coefficients g.log α -
        coefficients h.log α) := by abel
  rw [this]
  exact Submodule.add_mem _ e2 e1

end

/-- one degree `j+1` coordinate of the common-splitting step -/
theorem alpha_step (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Finite κ] [Nonempty κ]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ (U : κ → MGSub F), (∀ k, (U k).HeightLE b p) →
      ∀ (P : ℝ), p ≤ P → ∀ A : Var → ℝ, (∀ i, Real.exp ((P + C) ^ C) ≤ A i) →
      ∀ (q : AMap F), TauAux.Vanish 0 q → ∀ (m : κ → ℕ),
      (∀ k, 0 < m k ∧ (m k : ℝ) ≤ Real.exp p) →
      ∀ (_ : ∀ k, Splitting b A (Real.exp p) (m k) (U k) q) (j : ℕ) (E R : AMap F) (M : ℕ),
      E.IsSlow b A (Real.exp P) → R.IsRational b M → (M : ℝ) ≤ Real.exp P →
      TauAux.Vanish 0 E → TauAux.Vanish 0 R →
      (∀ k, InExpTo (U k) j (E⁻¹ * q * R⁻¹)) → ∀ α, deg α = j + 1 →
      ∃ (e f : ℝ ⊗[ℚ] L) (m' : ℕ), 0 < m' ∧ (m' : ℝ) ≤ Real.exp ((P + C) ^ C) ∧
        (∀ i, |(b.baseChange ℝ).repr e i| ≤ Real.exp ((P + C) ^ C) / monomialScale A α) ∧
        ((fun i => (b.baseChange ℝ).repr f i) ∈ realDenominatorGrid m') ∧
        e ∈ F.realification.layer (deg α) ∧ f ∈ F.realification.layer (deg α) ∧
        ∀ k, coefficients (E⁻¹ * q * R⁻¹).log α - e - f ∈ (U k).real α := by
  obtain ⟨C₁, hC₁, hslow⟩ := slow_product_closure s 2
  obtain ⟨C₂, hC₂, hrat⟩ := rational_product_closure s 2
  obtain ⟨C₃, hC₃, hU⟩ := unique_core s
  obtain ⟨C₄, hC₄, hsim⟩ := simul_step
  set C₅ : ℕ := C₁ + C₂ with hC₅
  obtain ⟨Ca, hCa, hbda⟩ := exists_bd_tower [C₃, C₅, 2] (by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega)
  obtain ⟨Cb, hCb, hbdb⟩ := exists_bd_tower [C₄, C₅, 2] (by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega)
  refine ⟨Ca + Cb + 2, by omega, ?_⟩
  intro L ι κ _ _ _ _ _ F b p hp hb U hUh P hpP A hA q hq m hm Sp j E R M hEs hRr hMP hE0 hR0
    hΨ α hα
  classical
  have : FiniteDimensional ℚ L := Module.Finite.of_basis b
  have hn : (Fintype.card ι : ℝ) ≤ p := hb.1
  have hP0 : 0 ≤ P := hp.trans hpP
  set Q₀ : ℝ := TauAux.bd 2 P with hQ₀
  set P₁ : ℝ := TauAux.bd C₅ Q₀ with hP₁
  have hPQ : P ≤ Q₀ := TauAux.le_bd' hP0 (by omega)
  have hQ0 : 0 ≤ Q₀ := hP0.trans hPQ
  have hQP₁ : Q₀ ≤ P₁ := TauAux.le_bd' hQ0 (by omega)
  have hP₁0 : 0 ≤ P₁ := hQ0.trans hQP₁
  have hb₀ : BasisControlled b Q₀ := TauAux.basisControlled_mono hb (hpP.trans hPQ)
  have hb₁ : BasisControlled b P₁ := TauAux.basisControlled_mono hb₀ hQP₁
  set P₃ : ℝ := TauAux.bd C₄ P₁ with hP₃
  have hP₃C : P₃ ≤ TauAux.bd (Ca + Cb + 2) P := by
    have h1 : bdTower [C₄, C₅, 2] P ≤ TauAux.bd Cb P := hbdb P hP0
    have h2 : TauAux.bd Cb P ≤ TauAux.bd (Ca + Cb + 2) P :=
      TauAux.bd_mono_C hP0 (by omega) (by omega)
    exact h1.trans h2
  have hPt : TauAux.bd C₃ P₁ ≤ TauAux.bd (Ca + Cb + 2) P := by
    have h1 : bdTower [C₃, C₅, 2] P ≤ TauAux.bd Ca P := hbda P hP0
    have h2 : TauAux.bd Ca P ≤ TauAux.bd (Ca + Cb + 2) P :=
      TauAux.bd_mono_C hP0 (by omega) (by omega)
    exact h1.trans h2
  have hA' : ∀ i, Real.exp (TauAux.bd (Ca + Cb + 2) P) ≤ A i := hA
  have hA₃ : ∀ i, Real.exp (TauAux.bd C₃ P₁) ≤ A i := fun i =>
    (Real.exp_le_exp.mpr hPt).trans (hA' i)
  have hA₄ : ∀ i, Real.exp (TauAux.bd C₄ P₁) ≤ A i := fun i =>
    (Real.exp_le_exp.mpr hP₃C).trans (hA' i)
  have hApos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le (Real.exp_pos _) (hA₃ i)
  -- the small subfamily of subspaces in degree `α`
  obtain ⟨T, hTne, hTcard, hTinf⟩ := exists_small_subfamily_ne (fun k => (U k).U α)
  rw [Module.finrank_eq_card_basis b] at hTcard
  obtain ⟨k₀, hk₀⟩ := hTne
  set t₀ : T := ⟨k₀, hk₀⟩ with ht₀
  -- a common denominator
  set l : ℕ := M * ∏ t : T, m t.1 with hl
  have hl0 : 0 < l := Nat.mul_pos hRr.1 (Finset.prod_pos fun t _ => (hm t.1).1)
  have hcardT : (Fintype.card T : ℝ) ≤ P + 1 := by
    rw [Fintype.card_coe]
    have : (T.card : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by exact_mod_cast hTcard
    linarith
  have hlQ : (l : ℝ) ≤ Real.exp Q₀ := by
    rw [hl]
    push_cast
    have h1 : ∏ t : T, (m t.1 : ℝ) ≤ (Real.exp p) ^ Fintype.card T := by
      calc ∏ t : T, (m t.1 : ℝ) ≤ ∏ _t : T, Real.exp p :=
            Finset.prod_le_prod₀ (fun t _ => Nat.cast_nonneg _) fun t _ => (hm t.1).2
        _ = (Real.exp p) ^ Fintype.card T := by simp
    calc (M : ℝ) * ∏ t : T, (m t.1 : ℝ) ≤ Real.exp P * (Real.exp p) ^ Fintype.card T :=
          mul_le_mul hMP h1 (Finset.prod_nonneg fun t _ => Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (P + (Fintype.card T : ℝ) * p) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp Q₀ := by
          apply Real.exp_le_exp.mpr
          rw [hQ₀]; unfold TauAux.bd; push_cast
          nlinarith [mul_le_mul hcardT hpP hp (by linarith)]
  obtain ⟨M₀, hM₀0, hM₀le, hlM₀, hMrat⟩ := hrat F b Q₀ hQ0 hb₀ l hl0 hlQ
  have hP₁exp : ∀ {B : ℝ}, B ≤ P₁ → Real.exp B ≤ Real.exp P₁ := fun h => Real.exp_le_exp.mpr h
  have hC₁P : TauAux.bd C₁ Q₀ ≤ P₁ := TauAux.bd_mono_C hQ0 (by omega) (by omega)
  have hC₂P : TauAux.bd C₂ Q₀ ≤ P₁ := TauAux.bd_mono_C hQ0 (by omega) (by omega)
  have hExpQ : Real.exp p ≤ Real.exp Q₀ := Real.exp_le_exp.mpr (hpP.trans hPQ)
  have hExpPQ : Real.exp P ≤ Real.exp Q₀ := Real.exp_le_exp.mpr hPQ
  have hEsQ : E.IsSlow b A (Real.exp Q₀) := TauAux.isSlow_mono_bound hApos hEs hExpPQ
  have hVan : ∀ k, TauAux.Vanish 0 (Sp k).E := fun k =>
    (TauAux.normalized_iff_vanish _).mp (Sp k).E_norm
  have hVanR : ∀ k, TauAux.Vanish 0 (Sp k).R := fun k =>
    (TauAux.normalized_iff_vanish _).mp (Sp k).R_norm
  -- the slow ratios
  have hX : ∀ t : T, (E⁻¹ * (Sp t.1).E).IsSlow b A (Real.exp P₁) := by
    intro t
    have hEk : (Sp t.1).E.IsSlow b A (Real.exp Q₀) :=
      TauAux.isSlow_mono_bound hApos (Sp t.1).slow hExpQ
    have := hslow F b Q₀ hQ0 hb₀ A hApos [E⁻¹, (Sp t.1).E] (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (AMap.isSlow_inv b A _ _).mpr hEsQ
      · exact hEk)
    have h2 : (E⁻¹ * (Sp t.1).E).IsSlow b A (Real.exp (TauAux.bd C₁ Q₀)) := by
      simpa [TauAux.bd] using this
    exact TauAux.isSlow_mono_bound hApos h2 (hP₁exp hC₁P)
  -- the rational ratios
  have hY : ∀ t : T, ((Sp t.1).R * R⁻¹).IsRational b M₀ := by
    intro t
    have hdvd1 : m t.1 ∣ l := by
      rw [hl]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun t' : T => m t'.1) (Finset.mem_univ t)) _
    have hdvd2 : M ∣ l := by rw [hl]; exact dvd_mul_right _ _
    have := hMrat [(Sp t.1).R, R⁻¹] (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact isRational_of_dvd (Sp t.1).rat hdvd1 hl0
      · exact isRational_inv (isRational_of_dvd hRr hdvd2 hl0))
    simpa using this
  have hM₀P : (M₀ : ℝ) ≤ Real.exp P₁ := by
    refine hM₀le.trans (hP₁exp ?_)
    simpa [TauAux.bd] using hC₂P
  -- membership of the ratios in `exp U` through degree `j`
  have hEq : ∀ k, E⁻¹ * q * R⁻¹ =
      (E⁻¹ * (Sp k).E) * (Sp k).Φ * ((Sp k).R * R⁻¹) := by
    intro k
    conv_lhs => rw [← (Sp k).mul_eq]
    group
  have hKXY : ∀ t : T, InExpTo (U t.1) j (E⁻¹ * (Sp t.1).E) ∧
      InExpTo (U t.1) j ((Sp t.1).R * R⁻¹) := by
    intro t
    exact hU F b P₁ hP₁0 hb₁ (U t.1)
      (HeightLE.mono_p (hUh t.1) (hpP.trans (hPQ.trans hQP₁))) A hA₃ j _ _
      (E⁻¹ * q * R⁻¹) (Sp t.1).Φ M₀ (TauAux.vanish_mul (vanish_inv hE0) (hVan t.1))
      (TauAux.vanish_mul (hVanR t.1) (vanish_inv hR0)) (hX t) (hY t) hM₀P (hΨ t.1)
      (inExp_inExpTo (Sp t.1).mid j) (fun β _ => by rw [hEq t.1])
  set v : ℝ ⊗[ℚ] L := coefficients (E⁻¹ * q * R⁻¹).log α with hv
  set a : T → ℝ ⊗[ℚ] L := fun t => coefficients (E⁻¹ * (Sp t.1).E).log α with ha
  set y : T → ℝ ⊗[ℚ] L := fun t => coefficients ((Sp t.1).R * R⁻¹).log α with hy
  have hdec : ∀ t : T, v - a t - y t ∈ ((U t.1).U α).baseChange ℝ := by
    intro t
    obtain ⟨h1, h2⟩ := hKXY t
    have h3 := coefficients_mul3_sub_mem h1 (inExp_inExpTo (Sp t.1).mid j) h2 α hα
    rw [← hEq t.1] at h3
    have h4 := (Sp t.1).mid α
    have : v - a t - y t = (coefficients (E⁻¹ * q * R⁻¹).log α -
        coefficients (E⁻¹ * (Sp t.1).E).log α - coefficients (Sp t.1).Φ.log α -
        coefficients ((Sp t.1).R * R⁻¹).log α) + coefficients (Sp t.1).Φ.log α := by
      simp only [hv, ha, hy]; abel
    rw [this]
    exact Submodule.add_mem _ h3 h4
  have hθ : Real.exp ((P₁ + C₄) ^ C₄) ≤ monomialScale A α :=
    le_monomialScale (Real.one_le_exp (by linarith [TauAux.one_le_bd hP₁0 (show 1 ≤ C₄ by omega)])) hA₄ (by omega)
  have hP1ge : P + 1 ≤ P₁ := by
    have : P + 1 ≤ Q₀ := by rw [hQ₀]; unfold TauAux.bd; push_cast; nlinarith
    linarith
  obtain ⟨e, f, m', hm'0, hm'le, he, hf, hef⟩ := hsim b P₁ hP₁0 hb₁ (hcardT.trans hP1ge)
    (fun t : T => (U t.1).U α)
    (fun t => (HeightLE.mono_p (hUh t.1) (hpP.trans (hPQ.trans hQP₁))) α) M₀ hM₀0 hM₀P
    (monomialScale A α) hθ v a y (fun t i => hX t α i) (fun t => isRational_slice (hY t) α) hdec
  have hP₃le : Real.exp ((P₁ + C₄) ^ C₄) ≤ Real.exp ((P + ↑(Ca + Cb + 2)) ^ (Ca + Cb + 2)) :=
    Real.exp_le_exp.mpr hP₃C
  have hlay : ∀ (w : ℝ ⊗[ℚ] L) (u : ℝ ⊗[ℚ] L), w - u ∈ ((U t₀.1).U α).baseChange ℝ →
      u ∈ F.realification.layer (deg α) → w ∈ F.realification.layer (deg α) := by
    intro w u hwu hu
    have h1 : w - u ∈ F.realification.layer (deg α) := TauAux.real_le_layer (U t₀.1) α hwu
    have := Submodule.add_mem _ h1 hu
    simpa using this
  refine ⟨e, f, m', hm'0, hm'le.trans hP₃le, fun i => (he i).trans ?_, hf, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right hP₃le (monomialScale_pos A hApos α).le
  · exact hlay e (a t₀) (hef t₀).1 (TauAux.coefficients_log_mem _ α)
  · exact hlay f (y t₀) (hef t₀).2 (TauAux.coefficients_log_mem _ α)
  · intro k
    have hmem : v - e - f ∈ (⨅ t : T, (U t.1).U α).baseChange ℝ := by
      refine real_iInf b hp hb (fun t : T => (U t.1).U α) (fun t => hUh t.1 α) (fun t => ?_)
      have h1 := hdec t
      have h2 := (hef t).1
      have h3 := (hef t).2
      have : v - e - f = (v - a t - y t) - (e - a t) - (f - y t) := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3
    have hinf : (⨅ t : T, (U t.1).U α) = ⨅ k ∈ T, (U k).U α := (iInf_subtype' (p := fun k => k ∈ T) (f := fun k _ => (U k).U α)).symm
    rw [hinf, hTinf] at hmem
    exact Submodule.baseChange_mono ℝ (iInf_le (fun k => (U k).U α) k) hmem

section Slices
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι]

/-- the coefficient family `β ↦ c β` on degree `n`, extended by zero -/
noncomputable def sliceFamily (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L) (β : MultiIndex) : ℝ ⊗[ℚ] L :=
  if deg β = n then c β else 0

theorem sliceFamily_layer (n : ℕ) {c : MultiIndex → ℝ ⊗[ℚ] L}
    (hc : ∀ β, deg β = n → c β ∈ F.realification.layer (deg β)) (β : MultiIndex) :
    sliceFamily n c β ∈ F.realification.layer (deg β) := by
  unfold sliceFamily
  split_ifs with h
  · exact hc β h
  · exact Submodule.zero_mem _

theorem coefficients_sliceFamily (n : ℕ) (c : MultiIndex → ℝ ⊗[ℚ] L)
    (hc : ∀ β, deg β = n → c β ∈ F.realification.layer (deg β)) (β : MultiIndex) :
    coefficients (TauAux.sliceA (F := F) n (sliceFamily n c) (sliceFamily_layer n hc)).log β =
      if deg β = n then c β else 0 := by
  rw [TauAux.coefficients_sliceA]
  unfold sliceFamily
  by_cases h : deg β = n <;> simp [h]

end Slices

/-- one stage of the common splitting: correct the coefficients of degree `j+1` -/
theorem common_step (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Finite κ] [Nonempty κ]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ (U : κ → MGSub F), (∀ k, (U k).HeightLE b p) →
      ∀ (P : ℝ), p ≤ P → ∀ A : Var → ℝ, (∀ i, Real.exp ((P + C) ^ C) ≤ A i) →
      ∀ (q : AMap F), TauAux.Vanish 0 q → ∀ (m : κ → ℕ),
      (∀ k, 0 < m k ∧ (m k : ℝ) ≤ Real.exp p) →
      ∀ (_ : ∀ k, Splitting b A (Real.exp p) (m k) (U k) q) (j : ℕ), j < s →
      ∀ (E R : AMap F) (M : ℕ),
      E.IsSlow b A (Real.exp P) → R.IsRational b M → (M : ℝ) ≤ Real.exp P →
      TauAux.Vanish 0 E → TauAux.Vanish 0 R →
      (∀ k, InExpTo (U k) j (E⁻¹ * q * R⁻¹)) →
      ∃ (E' R' : AMap F) (M' : ℕ), TauAux.Vanish 0 E' ∧ TauAux.Vanish 0 R' ∧
        E'.IsSlow b A (Real.exp ((P + C) ^ C)) ∧ R'.IsRational b M' ∧
        (M' : ℝ) ≤ Real.exp ((P + C) ^ C) ∧ ∀ k, InExpTo (U k) (j + 1) (E'⁻¹ * q * R'⁻¹) := by
  obtain ⟨Cα, hCα, hα⟩ := alpha_step s
  obtain ⟨C₁, hC₁, hslow⟩ := slow_product_closure s 2
  obtain ⟨C₂, hC₂, hrat⟩ := rational_product_closure s 2
  set C₅ : ℕ := C₁ + C₂ with hC₅
  set N₀ : ℕ := (s + 1) ^ 3 with hN₀
  obtain ⟨Cc, hCc, hbdc⟩ := exists_bd_tower [C₅, N₀ + 2, Cα] (by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega)
  refine ⟨Cc + Cα + 2, by omega, ?_⟩
  intro L ι κ _ _ _ _ _ F b p hp hb U hUh P hpP A hA q hq m hm Sp j hj E R M hEs hRr hMP hE0 hR0 hΨ
  classical
  have hP0 : 0 ≤ P := hp.trans hpP
  set Pα : ℝ := TauAux.bd Cα P with hPα
  have hPPα : P ≤ Pα := TauAux.le_bd' hP0 (by omega)
  have hPα0 : 0 ≤ Pα := hP0.trans hPPα
  have hAα : ∀ i, Real.exp ((P + Cα) ^ Cα) ≤ A i := fun i =>
    (Real.exp_le_exp.mpr (TauAux.bd_mono_C hP0 (by omega) (by omega))).trans (hA i)
  have hApos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le (Real.exp_pos _) (hAα i)
  have hVanΨ : TauAux.Vanish 0 (E⁻¹ * q * R⁻¹) :=
    TauAux.vanish_mul (TauAux.vanish_mul (vanish_inv hE0) hq) (vanish_inv hR0)
  -- the degree `j+1` corrections
  have hall : ∀ β : MultiIndex, ∃ (e f : ℝ ⊗[ℚ] L) (m' : ℕ), deg β = j + 1 →
      (0 < m' ∧ (m' : ℝ) ≤ Real.exp Pα ∧
        (∀ i, |(b.baseChange ℝ).repr e i| ≤ Real.exp Pα / monomialScale A β) ∧
        ((fun i => (b.baseChange ℝ).repr f i) ∈ realDenominatorGrid m') ∧
        e ∈ F.realification.layer (deg β) ∧ f ∈ F.realification.layer (deg β) ∧
        ∀ k, coefficients (E⁻¹ * q * R⁻¹).log β - e - f ∈ (U k).real β) := by
    intro β
    by_cases h : deg β = j + 1
    · obtain ⟨e, f, m', h1, h2, h3, h4, h5, h6, h7⟩ := hα F b p hp hb U hUh P hpP A hAα q hq m hm
        Sp j E R M hEs hRr hMP hE0 hR0 hΨ β h
      exact ⟨e, f, m', fun _ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    · exact ⟨0, 0, 1, fun h' => absurd h' h⟩
  choose e f mm hspec using hall
  have hel : ∀ β, deg β = j + 1 → e β ∈ F.realification.layer (deg β) := fun β h =>
    (hspec β h).2.2.2.2.1
  have hfl : ∀ β, deg β = j + 1 → f β ∈ F.realification.layer (deg β) := fun β h =>
    (hspec β h).2.2.2.2.2.1
  set E₁ : AMap F := TauAux.sliceA (F := F) (j + 1) (sliceFamily (j + 1) e)
    (sliceFamily_layer (j + 1) hel) with hE₁
  set R₁ : AMap F := TauAux.sliceA (F := F) (j + 1) (sliceFamily (j + 1) f)
    (sliceFamily_layer (j + 1) hfl) with hR₁
  have hE₁c : ∀ β, coefficients E₁.log β = if deg β = j + 1 then e β else 0 :=
    coefficients_sliceFamily (j + 1) e hel
  have hR₁c : ∀ β, coefficients R₁.log β = if deg β = j + 1 then f β else 0 :=
    coefficients_sliceFamily (j + 1) f hfl
  have hE₁v : TauAux.Vanish j E₁ := fun β hβ => by
    have hne : deg β ≠ j + 1 := by omega
    simp [hE₁c, hne]
  have hR₁v : TauAux.Vanish j R₁ := fun β hβ => by
    have hne : deg β ≠ j + 1 := by omega
    simp [hR₁c, hne]
  have hE₁s : E₁.IsSlow b A (Real.exp Pα) := by
    intro β i
    unfold AMap.coef
    rw [hE₁c]
    by_cases h : deg β = j + 1
    · simp only [h, ↓reduceIte]
      exact (hspec β h).2.2.1 i
    · simp only [h, ↓reduceIte, map_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]
      exact div_nonneg (Real.exp_nonneg _) (monomialScale_pos A hApos β).le
  -- a common denominator for `R₁`
  set Bα : Finset MultiIndex := (idxBox s).filter (fun β => deg β = j + 1) with hBα
  have hmemB : ∀ β, deg β = j + 1 → β ∈ Bα := fun β h =>
    Finset.mem_filter.mpr ⟨ClosureAux.mem_idxBox_of_deg_le (by omega), h⟩
  set Ms : ℕ := ∏ β ∈ Bα, mm β with hMs
  have hMs0 : 0 < Ms := Finset.prod_pos fun β hβ => (hspec β (Finset.mem_filter.mp hβ).2).1
  have hdvd : ∀ β, deg β = j + 1 → mm β ∣ Ms := fun β h =>
    Finset.dvd_prod_of_mem _ (hmemB β h)
  have hcardB : (Bα.card : ℝ) ≤ N₀ := by
    have h1 : Bα.card ≤ (idxBox s).card := Finset.card_filter_le _ _
    have h2 := ClosureAux.card_idxBox_le s
    exact_mod_cast h1.trans h2
  have hMsle : (Ms : ℝ) ≤ Real.exp (N₀ * Pα) := by
    rw [hMs]
    push_cast
    calc ∏ β ∈ Bα, (mm β : ℝ) ≤ ∏ _β ∈ Bα, Real.exp Pα :=
          Finset.prod_le_prod₀ (fun β _ => Nat.cast_nonneg _)
            fun β hβ => (hspec β (Finset.mem_filter.mp hβ).2).2.1
      _ = Real.exp (Bα.card * Pα) := by rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp (N₀ * Pα) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcardB hPα0)
  have hR₁r : R₁.IsRational b Ms := by
    have hz : ∀ β, ∃ n : ι → ℤ, deg β = j + 1 →
        (fun i => (n i : ℝ)) = (Ms : ℝ) • (fun i => (b.baseChange ℝ).repr (f β) i) := by
      intro β
      by_cases h : deg β = j + 1
      · obtain ⟨n, hn⟩ := realDenominatorGrid_subset_of_dvd (hspec β h).1 (hdvd β h)
          (hspec β h).2.2.2.1
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose n hn using hz
    refine ⟨hMs0, fun z => if deg z.1 = j + 1 then n z.1 z.2 else 0, ?_⟩
    funext ⟨β, i⟩
    unfold AMap.coef
    simp only [hR₁c]
    by_cases h : deg β = j + 1
    · have := congrFun (hn β h) i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.smul_apply, smul_eq_mul, h, ↓reduceIte]
      exact this
    · simp [h]
  -- the new factors
  set Q₄ : ℝ := TauAux.bd (N₀ + 2) Pα with hQ₄
  have hPαQ₄ : Pα ≤ Q₄ := TauAux.le_bd' hPα0 (by omega)
  have hQ₄0 : 0 ≤ Q₄ := hPα0.trans hPαQ₄
  have hbα : BasisControlled b Pα := TauAux.basisControlled_mono hb (hpP.trans hPPα)
  have hb₄ : BasisControlled b Q₄ := TauAux.basisControlled_mono hbα hPαQ₄
  have hExpPα : Real.exp P ≤ Real.exp Pα := Real.exp_le_exp.mpr hPPα
  have hE'slow : (E * E₁).IsSlow b A (Real.exp (TauAux.bd C₁ Pα)) := by
    have := hslow F b Pα hPα0 hbα A hApos [E, E₁] (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact TauAux.isSlow_mono_bound hApos hEs hExpPα
      · exact hE₁s)
    simpa [TauAux.bd] using this
  have hl'0 : 0 < Ms * M := Nat.mul_pos hMs0 hRr.1
  have hl'Q : ((Ms * M : ℕ) : ℝ) ≤ Real.exp Q₄ := by
    push_cast
    calc (Ms : ℝ) * M ≤ Real.exp (N₀ * Pα) * Real.exp P :=
          mul_le_mul hMsle hMP (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (N₀ * Pα + P) := (Real.exp_add _ _).symm
      _ ≤ Real.exp Q₄ := by
          apply Real.exp_le_exp.mpr
          have hx : (1 : ℝ) ≤ Pα + ((N₀ + 2 : ℕ) : ℝ) := by
            push_cast; linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
          have h1 : (Pα + ((N₀ + 2 : ℕ) : ℝ)) ^ 2 ≤ (Pα + ((N₀ + 2 : ℕ) : ℝ)) ^ (N₀ + 2) :=
            pow_le_pow_right₀ hx (by omega)
          have h2 : (N₀ : ℝ) * Pα + P ≤ (Pα + ((N₀ + 2 : ℕ) : ℝ)) ^ 2 := by
            push_cast
            nlinarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
          exact h2.trans h1
  obtain ⟨M', hM'0, hM'le, hl'M', hM'rat⟩ := hrat F b Q₄ hQ₄0 hb₄ (Ms * M) hl'0 hl'Q
  have hR'rat : (R₁ * R).IsRational b M' := by
    have := hM'rat [R₁, R] (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact isRational_of_dvd hR₁r (dvd_mul_right Ms M) hl'0
      · exact isRational_of_dvd hRr (dvd_mul_left M Ms) hl'0)
    simpa using this
  have hfin : TauAux.bd C₅ Q₄ ≤ TauAux.bd (Cc + Cα + 2) P := by
    have h1 : bdTower [C₅, N₀ + 2, Cα] P ≤ TauAux.bd Cc P := hbdc P hP0
    exact h1.trans (TauAux.bd_mono_C hP0 (by omega) (by omega))
  have hexpfin : Real.exp (TauAux.bd C₅ Q₄) ≤ Real.exp ((P + ↑(Cc + Cα + 2)) ^ (Cc + Cα + 2)) :=
    Real.exp_le_exp.mpr hfin
  have hC₁Q : TauAux.bd C₁ Pα ≤ TauAux.bd C₅ Q₄ :=
    (TauAux.bd_mono_q hPα0 hPαQ₄).trans (TauAux.bd_mono_C hQ₄0 (by omega) (by omega))
  have hC₂Q : TauAux.bd C₂ Q₄ ≤ TauAux.bd C₅ Q₄ := TauAux.bd_mono_C hQ₄0 (by omega) (by omega)
  refine ⟨E * E₁, R₁ * R, M', TauAux.vanish_mul hE0 (hE₁v.mono (Nat.zero_le _)),
    TauAux.vanish_mul (hR₁v.mono (Nat.zero_le _)) hR0,
    TauAux.isSlow_mono_bound hApos hE'slow (hexpfin.trans' (Real.exp_le_exp.mpr hC₁Q)),
    hR'rat, ?_, ?_⟩
  · refine hM'le.trans (hexpfin.trans' (Real.exp_le_exp.mpr ?_))
    simpa [TauAux.bd] using hC₂Q
  · intro k β hβ
    have hheq : (E * E₁)⁻¹ * q * (R₁ * R)⁻¹ = E₁⁻¹ * (E⁻¹ * q * R⁻¹) * R₁⁻¹ := by group
    rw [hheq]
    have hform : coefficients (E₁⁻¹ * (E⁻¹ * q * R⁻¹) * R₁⁻¹).log β =
        coefficients (E⁻¹ * q * R⁻¹).log β - (if deg β = j + 1 then e β else 0) -
          (if deg β = j + 1 then f β else 0) := by
      have h1 : TauAux.Vanish j E₁⁻¹ := vanish_inv hE₁v
      have h2 : TauAux.Vanish j R₁⁻¹ := vanish_inv hR₁v
      have e1 := TauAux.coefficients_mul_add' (k := j + 1) (a := j) (b := 0) h1 hVanΨ
        (by omega) β hβ
      have h3 : TauAux.Vanish 0 (E₁⁻¹ * (E⁻¹ * q * R⁻¹)) :=
        TauAux.vanish_mul (h1.mono (Nat.zero_le _)) hVanΨ
      have e2 := TauAux.coefficients_mul_add' (k := j + 1) (a := 0) (b := j) h3 h2
        (by omega) β hβ
      rw [e2, e1, coefficients_inv, coefficients_inv, hE₁c, hR₁c]
      abel
    rw [hform]
    by_cases h : deg β = j + 1
    · simp only [h, ↓reduceIte]
      exact (hspec β h).2.2.2.2.2.2 k
    · simp only [h, ↓reduceIte, sub_zero]
      exact hΨ k β (by omega)

theorem ratHeight_mono {L : Type*} [LieRing L] [LieAlgebra ℚ L] {ι : Type*} [Fintype ι]
    {b : Module.Basis ι ℚ L} {p q : ℝ} {V : Submodule ℚ L} (h : MGSub.RatHeightLE b p V)
    (hpq : p ≤ q) : MGSub.RatHeightLE b q V := by
  obtain ⟨k, v, hv, hh⟩ := h
  exact ⟨k, v, hv, fun i j => (hh i j).trans hpq⟩

theorem cseq_mono {C₀ : ℕ} {j k : ℕ} (h : j ≤ k) : TauAux.cseq C₀ j ≤ TauAux.cseq C₀ k := by
  have : Monotone (TauAux.cseq C₀) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [TauAux.cseq]
    nlinarith [Nat.zero_le (TauAux.cseq C₀ n * C₀), Nat.zero_le C₀]
  exact this h

end CompatAux

open CompatAux in
/-- `#common-splitting`: the constant does not depend on the number of subalgebras. -/
theorem compat_common_splitting (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Finite κ] [Nonempty κ]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ (U : κ → MGSub F), (∀ k, (U k).HeightLE b p) →
      ∀ A : Var → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      ∀ (q : AMap F), q.Normalized → ∀ (m : κ → ℕ),
      (∀ k, 0 < m k ∧ (m k : ℝ) ≤ Real.exp p) →
      (∀ k, Nonempty (Splitting b A (Real.exp p) (m k) (U k) q)) →
      ∃ m' : ℕ, 0 < m' ∧ (m' : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        (MGSub.iInf U).HeightLE b ((p + C) ^ C) ∧
        Nonempty (Splitting b A (Real.exp ((p + C) ^ C)) m' (MGSub.iInf U) q) := by
  obtain ⟨C₀, hC₀, hstep⟩ := common_step s
  refine ⟨TauAux.cseq C₀ s + 80, by have := TauAux.two_le_cseq hC₀ s; omega, ?_⟩
  intro L ι κ _ _ _ _ _ F b p hp hb U hUh A hA q hq m hm hSp
  classical
  have hcs : ∀ j, 2 ≤ TauAux.cseq C₀ j := TauAux.two_le_cseq hC₀
  set C : ℕ := TauAux.cseq C₀ s + 80 with hC
  let Sp : ∀ k, Splitting b A (Real.exp p) (m k) (U k) q := fun k => (hSp k).some
  have hApos : ∀ i, 0 < A i := fun i =>
    lt_of_lt_of_le (Real.exp_pos _) (hA i)
  have hq' : TauAux.Vanish 0 q := (TauAux.normalized_iff_vanish q).mp hq
  have hP0 : ∀ j, 0 ≤ TauAux.bd (TauAux.cseq C₀ j) p := fun j =>
    le_trans hp (TauAux.le_bd' hp (by have := hcs j; omega))
  have hpP : ∀ j, p ≤ TauAux.bd (TauAux.cseq C₀ j) p := fun j =>
    TauAux.le_bd' hp (by have := hcs j; omega)
  have hbdC : ∀ j, j ≤ s → TauAux.bd (TauAux.cseq C₀ j) p ≤ TauAux.bd C p := fun j hj =>
    TauAux.bd_mono_C hp (by have := hcs j; omega)
      ((cseq_mono hj).trans (by rw [hC]; omega))
  have hbdstep : ∀ j, j < s → TauAux.bd C₀ (TauAux.bd (TauAux.cseq C₀ j) p) ≤ TauAux.bd C p := by
    intro j hj
    have h1 : TauAux.bd C₀ (TauAux.bd (TauAux.cseq C₀ j) p) ≤
        TauAux.bd (TauAux.cseq C₀ (j + 1)) p := by
      have := TauAux.bd_comp hp (k := TauAux.cseq C₀ j) (m := C₀) (by have := hcs j; omega) (by omega)
      simpa [TauAux.cseq] using this
    exact h1.trans (hbdC (j + 1) hj)
  have key : ∀ j, j ≤ s → ∃ (E R : AMap F) (M : ℕ), TauAux.Vanish 0 E ∧ TauAux.Vanish 0 R ∧
      E.IsSlow b A (Real.exp (TauAux.bd (TauAux.cseq C₀ j) p)) ∧ R.IsRational b M ∧
      (M : ℝ) ≤ Real.exp (TauAux.bd (TauAux.cseq C₀ j) p) ∧
      ∀ k, InExpTo (U k) j (E⁻¹ * q * R⁻¹) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨1, 1, 1, TauAux.vanish_one 0, TauAux.vanish_one 0,
        ClosureAux.isSlow_one b A hApos (Real.exp_nonneg _), ClosureAux.isRational_one b one_pos,
        ?_, ?_⟩
      · push_cast
        exact Real.one_le_exp (hP0 0)
      · intro k
        have : (1 : AMap F)⁻¹ * q * (1 : AMap F)⁻¹ = q := by simp
        rw [this]
        exact vanish_inExpTo_zero hq'
    | succ j ih =>
      intro hj
      obtain ⟨E, R, M, hE0, hR0, hEs, hRr, hMP, hΨ⟩ := ih (by omega)
      have hAj : ∀ i, Real.exp ((TauAux.bd (TauAux.cseq C₀ j) p + C₀) ^ C₀) ≤ A i := fun i =>
        (Real.exp_le_exp.mpr (hbdstep j (by omega))).trans (hA i)
      obtain ⟨E', R', M', hE0', hR0', hEs', hRr', hMP', hΨ'⟩ := hstep F b p hp hb U hUh
        (TauAux.bd (TauAux.cseq C₀ j) p) (hpP j) A hAj q hq' m hm Sp j (by omega) E R M hEs hRr
        hMP hE0 hR0 hΨ
      have hle : TauAux.bd C₀ (TauAux.bd (TauAux.cseq C₀ j) p) ≤
          TauAux.bd (TauAux.cseq C₀ (j + 1)) p := by
        have := TauAux.bd_comp hp (k := TauAux.cseq C₀ j) (m := C₀) (by have := hcs j; omega)
          (by omega)
        simpa [TauAux.cseq] using this
      have hexp := Real.exp_le_exp.mpr hle
      exact ⟨E', R', M', hE0', hR0', TauAux.isSlow_mono_bound hApos hEs' hexp, hRr',
        hMP'.trans hexp, hΨ'⟩
  obtain ⟨E, R, M, hE0, hR0, hEs, hRr, hMP, hΨ⟩ := key s le_rfl
  have hexpC : Real.exp (TauAux.bd (TauAux.cseq C₀ s) p) ≤ Real.exp ((p + ↑C) ^ C) :=
    Real.exp_le_exp.mpr (hbdC s le_rfl)
  have : Fintype κ := Fintype.ofFinite κ
  have hHeight : (MGSub.iInf U).HeightLE b ((p + C) ^ C) := by
    intro α
    have : FiniteDimensional ℚ L := Module.Finite.of_basis b
    obtain ⟨T, hTcard, hTinf⟩ := exists_small_subfamily (fun k => (U k).U α)
    rw [Module.finrank_eq_card_basis b] at hTcard
    have hT : (Fintype.card T : ℝ) ≤ p := by
      rw [Fintype.card_coe]
      exact (Nat.cast_le.mpr hTcard).trans hb.1
    have h1 := ratHeight_iInf b hp hb hT (fun t : T => (U t.1).U α) (fun t => hUh t.1 α)
    have hinf : (⨅ t : T, (U t.1).U α) = ⨅ k, (U k).U α := by
      rw [← hTinf]
      exact (iInf_subtype' (p := fun k => k ∈ T) (f := fun k _ => (U k).U α)).symm
    rw [hinf] at h1
    have hle : TauAux.bd 80 p ≤ TauAux.bd C p :=
      TauAux.bd_mono_C hp (by omega) (by rw [hC]; omega)
    refine ratHeight_mono h1 ?_
    simpa [TauAux.bd] using hle
  refine ⟨M, hRr.1, hMP.trans hexpC, hHeight, ⟨?_⟩⟩
  exact
    { E := E
      Φ := E⁻¹ * q * R⁻¹
      R := R
      mul_eq := by group
      E_norm := (TauAux.normalized_iff_vanish E).mpr hE0
      R_norm := (TauAux.normalized_iff_vanish R).mpr hR0
      slow := TauAux.isSlow_mono_bound hApos hEs hexpC
      mid := by
        intro α
        by_cases hα : deg α ≤ s
        · exact real_iInf b hp hb (fun k => (U k).U α) (fun k => hUh k α)
            (fun k => hΨ k α hα)
        · rw [ClosureAux.coefficients_log_eq_zero _ α (not_le.mp hα)]
          exact Submodule.zero_mem _
      rat := hRr }


end MultilinearJumps.Nilseq

end
