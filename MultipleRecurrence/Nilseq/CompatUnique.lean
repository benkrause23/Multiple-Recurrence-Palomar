module

public import MultipleRecurrence.Nilseq.CompatLA
public import MultipleRecurrence.Nilseq.CompatGroup

/-! # Compatibility of splittings: uniqueness

`compat_unique` ([NS] `cert:compat`, uniqueness): two splittings into the same `U` of maps agreeing
through degree `j` have `E⁻¹E'` and `R'R⁻¹` in `exp U` through degree `j`, hence equal
representatives `τ_U` through degree `j`.  The proof is a degree induction using the small-vector
observation `compat_small_vector` in each degree.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace CompatAux

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι] {b : Module.Basis ι ℚ L}

theorem isRational_inv {l : ℕ} {g : AMap F} (h : g.IsRational b l) : g⁻¹.IsRational b l := by
  refine ⟨h.1, ?_⟩
  obtain ⟨z, hz⟩ := h.2
  refine ⟨-z, funext fun x => ?_⟩
  have := congrFun hz x
  change (z x : ℝ) = (l : ℝ) * g.coef b x.1 x.2 at this
  change (((-z) x : ℤ) : ℝ) = (l : ℝ) * (g⁻¹).coef b x.1 x.2
  rw [AMap.coef_inv]
  simp [this]

theorem isRational_of_dvd {a c : ℕ} {g : AMap F} (h : g.IsRational b a) (hd : a ∣ c) (hc : 0 < c) :
    g.IsRational b c :=
  ⟨hc, realDenominatorGrid_subset_of_dvd h.1 hd h.2⟩

theorem isRational_slice {l : ℕ} {g : AMap F} (h : g.IsRational b l) (α : MultiIndex) :
    (fun i => (b.baseChange ℝ).repr (coefficients g.log α) i) ∈ realDenominatorGrid l := by
  obtain ⟨z, hz⟩ := h.2
  refine ⟨fun i => z (α, i), funext fun i => ?_⟩
  have := congrFun hz (α, i)
  change (z (α, i) : ℝ) = (l : ℝ) * g.coef b α i at this
  exact this

theorem le_monomialScale {A : Var → ℝ} {T : ℝ} (hT : 1 ≤ T) (hA : ∀ i, T ≤ A i) {α : MultiIndex}
    (hα : 1 ≤ deg α) : T ≤ monomialScale A α := by
  classical
  unfold monomialScale
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h1 : ∏ i, T ^ α i ≤ ∏ i, A i ^ α i :=
    Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (by linarith) (hA i) _)
  have h2 : ∏ i, T ^ α i = T ^ deg α := by
    rw [Finset.prod_pow_eq_pow_sum, ClosureAux.deg_eq_sum]
  calc T = T ^ 1 := (pow_one T).symm
    _ ≤ T ^ deg α := pow_le_pow_right₀ hT hα
    _ = ∏ i, T ^ α i := h2.symm
    _ ≤ _ := h1

theorem vanish_inExpTo_zero {U : MGSub F} {g : AMap F} (h : TauAux.Vanish 0 g) : InExpTo U 0 g := by
  intro α hα
  have : α = 0 := (TauAux.deg_eq_zero_iff α).mp (Nat.le_zero.mp hα)
  subst this
  rw [h 0 (by simp [TauAux.deg_zero])]
  exact Submodule.zero_mem _

theorem vanish_inv {j : ℕ} {g : AMap F} (h : TauAux.Vanish j g) : TauAux.Vanish j g⁻¹ :=
  fun β hβ => by rw [coefficients_inv, h β hβ, neg_zero]

theorem HeightLE.mono_p {U : MGSub F} {p q : ℝ} (h : U.HeightLE b p) (hpq : p ≤ q) :
    U.HeightLE b q := by
  intro α
  obtain ⟨k, v, hv, hh⟩ := h α
  exact ⟨k, v, hv, fun i j => (hh i j).trans hpq⟩

/-- the induction of `#uniqueness`: a slow and a rational factor with `Φ ≡ X Φ' Y` through degree
`j` lie in `exp U` through degree `j`. -/
theorem unique_core (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (P : ℝ), 0 ≤ P →
      BasisControlled b P → ∀ (U : MGSub F), U.HeightLE b P →
      ∀ A : Var → ℝ, (∀ i, Real.exp ((P + C) ^ C) ≤ A i) →
      ∀ (j : ℕ) (X Y Φ Φ' : AMap F) (M : ℕ), TauAux.Vanish 0 X → TauAux.Vanish 0 Y →
      X.IsSlow b A (Real.exp P) → Y.IsRational b M → (M : ℝ) ≤ Real.exp P →
      InExpTo U j Φ → InExpTo U j Φ' → AMap.AgreeUpTo j Φ (X * Φ' * Y) →
        InExpTo U j X ∧ InExpTo U j Y := by
  obtain ⟨C₃, hC₃, hsv⟩ := compat_small_vector s
  refine ⟨C₃, hC₃, ?_⟩
  intro L ι _ _ _ F b P hP hb U hU A hA j X Y Φ Φ' M hX0 hY0 hXs hYr hMP hΦ hΦ' hag
  have hT1 : (1 : ℝ) ≤ Real.exp ((P + C₃) ^ C₃) := Real.one_le_exp (by positivity)
  have hApos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le one_pos (hT1.trans (hA i))
  have key : ∀ d, d ≤ j → InExpTo U d X ∧ InExpTo U d Y := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨vanish_inExpTo_zero hX0, vanish_inExpTo_zero hY0⟩
    | succ d ih =>
      intro hd
      obtain ⟨hXd, hYd⟩ := ih (by omega)
      have hΦd' : InExpTo U d Φ' := hΦ'.mono (by omega)
      have hXΦ : InExpTo U d (X * Φ') := hXd.mul hΦd'
      have hstep : ∀ α, deg α = d + 1 → coefficients X.log α ∈ U.real α ∧
          coefficients Y.log α ∈ U.real α := by
        intro α hα
        have e1 := coefficients_mul_sub_mem hXd hΦd' α hα
        have e2 := coefficients_mul_sub_mem hXΦ hYd α hα
        have e3 : coefficients Φ.log α = coefficients (X * Φ' * Y).log α := hag α (by omega)
        have e4 : coefficients Φ.log α ∈ U.real α := hΦ α (by omega)
        have e5 : coefficients Φ'.log α ∈ U.real α := hΦ' α (by omega)
        have hsum : coefficients X.log α + coefficients Y.log α ∈ U.real α := by
          have : coefficients X.log α + coefficients Y.log α =
              coefficients Φ.log α - (coefficients (X * Φ').log α - coefficients X.log α -
                coefficients Φ'.log α) -
                (coefficients (X * Φ' * Y).log α - coefficients (X * Φ').log α -
                  coefficients Y.log α) - coefficients Φ'.log α := by
            rw [e3]; abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ e4 e1) e2) e5
        have hθ : Real.exp ((P + C₃) ^ C₃) ≤ monomialScale A α :=
          le_monomialScale hT1 hA (by omega)
        refine hsv b P hP hb (U.U α) (hU α) M hYr.1 hMP (monomialScale A α) hθ
          (coefficients X.log α) (coefficients Y.log α) ?_ (isRational_slice hYr α) hsum
        intro i
        exact hXs α i
      refine ⟨fun α hα => ?_, fun α hα => ?_⟩
      · rcases Nat.lt_or_ge d (deg α) with h | h
        · exact (hstep α (by omega)).1
        · exact hXd α h
      · rcases Nat.lt_or_ge d (deg α) with h | h
        · exact (hstep α (by omega)).2
        · exact hYd α h
  exact key j le_rfl

/-- two perpendicular representatives whose ratio lies in `exp U` through degree `j` agree through
degree `j`. -/
theorem agree_of_perp {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) (U : MGSub F)
    {E₁ E₂ : AMap F} (h1 : E₁.IsPerp b U) (h2 : E₂.IsPerp b U) (h10 : TauAux.Vanish 0 E₁)
    (h20 : TauAux.Vanish 0 E₂) (j : ℕ) (hW : InExpTo U j (E₁⁻¹ * E₂)) :
    AMap.AgreeUpTo j E₁ E₂ := by
  induction j with
  | zero => exact fun β hβ => by rw [h10 β hβ, h20 β hβ]
  | succ j ih =>
    have ihE := ih (hW.mono (Nat.le_succ j))
    set z := E₁⁻¹ * E₂ with hz
    have hzv : TauAux.Vanish j z := TauAux.agree_vanish_inv_mul ihE
    have hE2 : E₂ = E₁ * z := by rw [hz, mul_inv_cancel_left]
    have hz1 : ∀ β, deg β ≤ j + 1 →
        coefficients E₂.log β = coefficients E₁.log β + coefficients z.log β := by
      intro β hβ
      conv_lhs => rw [hE2]
      exact TauAux.coefficients_mul_add' (k := j + 1) h10 hzv (by omega) β hβ
    intro β hβ
    rcases Nat.lt_or_ge j (deg β) with h' | h'
    · have hβ' : deg β = j + 1 := by omega
      have a1 := hz1 β hβ
      have hmem : coefficients z.log β ∈ U.real β := hW β hβ
      have hperp : ∀ k ∈ U.real β, ∑ i, (b.baseChange ℝ).repr k i *
          (b.baseChange ℝ).repr (coefficients E₁.log β - coefficients E₂.log β) i = 0 := by
        intro k hk
        have p1 := (TauAux.isPerp_iff b U E₁).mp h1 β k hk
        have p2 := (TauAux.isPerp_iff b U E₂).mp h2 β k hk
        simp only [map_sub, Finsupp.sub_apply, mul_sub, Finset.sum_sub_distrib, p1, p2, sub_zero]
      have hsum : coefficients z.log β + (coefficients E₁.log β - coefficients E₂.log β) = 0 := by
        rw [a1]; abel
      obtain ⟨y0, z0⟩ := TauAux.eq_zero_of_mem_of_perp b (U.real β) hmem hperp hsum
      exact (sub_eq_zero.mp z0)
    · exact ihE β h'

end

end CompatAux

open CompatAux in
/-- `#uniqueness` (through total degree `j`). -/
theorem compat_unique (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p →
      BasisControlled b p → ∀ (U : MGSub F), U.HeightLE b p →
      ∀ A : Var → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      ∀ (j : ℕ) (q q' : AMap F), q.Normalized → q'.Normalized → q.AgreeUpTo j q' →
      ∀ (m m' : ℕ) (Sp : Splitting b A (Real.exp p) m U q) (Sp' : Splitting b A (Real.exp p) m' U q'),
        (m : ℝ) ≤ Real.exp p → (m' : ℝ) ≤ Real.exp p → 0 < m → 0 < m' →
        (∀ α, deg α ≤ j → coefficients (Sp.E⁻¹ * Sp'.E).log α ∈ U.real α) ∧
        (∀ α, deg α ≤ j → coefficients (Sp'.R * Sp.R⁻¹).log α ∈ U.real α) ∧
        (∀ E₁ E₂ : AMap F, Sp.E.IsTau b U E₁ → Sp'.E.IsTau b U E₂ → E₁.AgreeUpTo j E₂) := by
  obtain ⟨C₁, hC₁, hslow⟩ := slow_product_closure s 2
  obtain ⟨C₂, hC₂, hrat⟩ := rational_product_closure s 2
  obtain ⟨C₃, hC₃, hU⟩ := unique_core s
  set C₅ : ℕ := C₁ + C₂ with hC₅
  set c₁ : ℕ := 2 * C₅ + 2 + C₅ with hc₁
  refine ⟨c₁ * C₃ + c₁ + C₃, by nlinarith, ?_⟩
  intro L ι _ _ _ F b p hp hb U hUh A hA j q q' hq hq' hqq' m m' Sp Sp' hm hm' hm0 hm0'
  -- budgets
  set q₀ : ℝ := TauAux.bd 2 p with hq₀def
  have hpq₀ : p ≤ q₀ := TauAux.le_bd' hp (by omega)
  have hq₀0 : 0 ≤ q₀ := hp.trans hpq₀
  have h2pq₀ : 2 * p ≤ q₀ := by
    rw [hq₀def]; unfold TauAux.bd; push_cast; nlinarith
  have hb₀ : BasisControlled b q₀ := TauAux.basisControlled_mono hb hpq₀
  set P : ℝ := TauAux.bd C₅ q₀ with hPdef
  have hq₀P : q₀ ≤ P := TauAux.le_bd' hq₀0 (by omega)
  have hP0 : 0 ≤ P := hq₀0.trans hq₀P
  have hbP : BasisControlled b P := TauAux.basisControlled_mono hb₀ hq₀P
  have hUP : U.HeightLE b P := HeightLE.mono_p hUh (hpq₀.trans hq₀P)
  have hbudget : TauAux.bd C₃ P ≤ TauAux.bd (c₁ * C₃ + c₁ + C₃) p := by
    have h1 : TauAux.bd C₅ (TauAux.bd 2 p) ≤ TauAux.bd c₁ p := TauAux.bd_comp hp (by omega) (by omega)
    have h2 : TauAux.bd C₃ (TauAux.bd C₅ (TauAux.bd 2 p)) ≤ TauAux.bd C₃ (TauAux.bd c₁ p) :=
      TauAux.bd_mono_q (hP0) h1
    have h3 : TauAux.bd C₃ (TauAux.bd c₁ p) ≤ TauAux.bd (c₁ * C₃ + c₁ + C₃) p :=
      TauAux.bd_comp hp (by omega) (by omega)
    exact h2.trans h3
  have hAP : ∀ i, Real.exp ((P + C₃) ^ C₃) ≤ A i := fun i =>
    (Real.exp_le_exp.mpr hbudget).trans (hA i)
  have hApos : ∀ i, 0 < A i := fun i =>
    lt_of_lt_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr (by positivity)).trans (hAP i))
  have hExpPQ : Real.exp p ≤ Real.exp q₀ := Real.exp_le_exp.mpr hpq₀
  have hEs : Sp.E.IsSlow b A (Real.exp q₀) := TauAux.isSlow_mono_bound hApos Sp.slow hExpPQ
  have hE's : Sp'.E.IsSlow b A (Real.exp q₀) := TauAux.isSlow_mono_bound hApos Sp'.slow hExpPQ
  -- the slow ratio
  have hXslow : (Sp.E⁻¹ * Sp'.E).IsSlow b A (Real.exp (TauAux.bd C₁ q₀)) := by
    have := hslow F b q₀ hq₀0 hb₀ A hApos [Sp.E⁻¹, Sp'.E] (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (AMap.isSlow_inv b A _ _).mpr hEs
      · exact hE's)
    simpa [TauAux.bd] using this
  -- the rational ratio
  have hl0 : 0 < m' * m := Nat.mul_pos hm0' hm0
  have hl : ((m' * m : ℕ) : ℝ) ≤ Real.exp q₀ := by
    push_cast
    calc (m' : ℝ) * m ≤ Real.exp p * Real.exp p :=
          mul_le_mul hm' hm (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp q₀ := Real.exp_le_exp.mpr h2pq₀
  obtain ⟨M, hM0, hMle, -, hMrat⟩ := hrat F b q₀ hq₀0 hb₀ (m' * m) hl0 hl
  have hYrat : (Sp'.R * Sp.R⁻¹).IsRational b M := by
    have := hMrat [Sp'.R, Sp.R⁻¹] (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact isRational_of_dvd Sp'.rat (dvd_mul_right _ _) hl0
      · exact isRational_inv (isRational_of_dvd Sp.rat (dvd_mul_left _ _) hl0))
    simpa using this
  have hEn : TauAux.Vanish 0 Sp.E := (TauAux.normalized_iff_vanish _).mp Sp.E_norm
  have hE'n : TauAux.Vanish 0 Sp'.E := (TauAux.normalized_iff_vanish _).mp Sp'.E_norm
  have hRn : TauAux.Vanish 0 Sp.R := (TauAux.normalized_iff_vanish _).mp Sp.R_norm
  have hR'n : TauAux.Vanish 0 Sp'.R := (TauAux.normalized_iff_vanish _).mp Sp'.R_norm
  have hX0 : TauAux.Vanish 0 (Sp.E⁻¹ * Sp'.E) := TauAux.vanish_mul (vanish_inv hEn) hE'n
  have hY0 : TauAux.Vanish 0 (Sp'.R * Sp.R⁻¹) := TauAux.vanish_mul hR'n (vanish_inv hRn)
  have hagree : AMap.AgreeUpTo j Sp.Φ (Sp.E⁻¹ * Sp'.E * Sp'.Φ * (Sp'.R * Sp.R⁻¹)) := by
    apply TauAux.piHom_eq_iff.mp
    have hq1 : TauAux.piHom (F := F) j q = TauAux.piHom (F := F) j q' :=
      TauAux.piHom_eq_iff.mpr hqq'
    rw [← Sp.mul_eq, ← Sp'.mul_eq] at hq1
    simp only [map_mul, map_inv] at hq1 ⊢
    calc TauAux.piHom (F := F) j Sp.Φ
        = (TauAux.piHom (F := F) j Sp.E)⁻¹ * (TauAux.piHom (F := F) j Sp.E *
            TauAux.piHom (F := F) j Sp.Φ * TauAux.piHom (F := F) j Sp.R) *
            (TauAux.piHom (F := F) j Sp.R)⁻¹ := by group
      _ = _ := by rw [hq1]; group
  have hP : (Real.exp (TauAux.bd C₁ q₀)) ≤ Real.exp P :=
    Real.exp_le_exp.mpr (TauAux.bd_mono_C hq₀0 (by omega) (by omega))
  have hP2 : (Real.exp (TauAux.bd C₂ q₀)) ≤ Real.exp P :=
    Real.exp_le_exp.mpr (TauAux.bd_mono_C hq₀0 (by omega) (by omega))
  have hMP : (M : ℝ) ≤ Real.exp P := by
    refine hMle.trans ?_
    simpa [TauAux.bd] using hP2
  obtain ⟨hXj, hYj⟩ := hU F b P hP0 hbP U hUP A hAP j (Sp.E⁻¹ * Sp'.E) (Sp'.R * Sp.R⁻¹) Sp.Φ Sp'.Φ M
    hX0 hY0 (TauAux.isSlow_mono_bound hApos hXslow hP) hYrat hMP
    (inExp_inExpTo Sp.mid j) (inExp_inExpTo Sp'.mid j) hagree
  refine ⟨hXj, hYj, ?_⟩
  intro E₁ E₂ h1 h2
  have h10 : TauAux.Vanish 0 E₁ := TauAux.vanish_of_isTau_left b U Sp.E_norm h1
  have h20 : TauAux.Vanish 0 E₂ := TauAux.vanish_of_isTau_left b U Sp'.E_norm h2
  obtain ⟨hp1, D₁, hD₁, e1⟩ := h1
  obtain ⟨hp2, D₂, hD₂, e2⟩ := h2
  have hW : InExpTo U j (E₁⁻¹ * E₂) := by
    have : E₁⁻¹ * E₂ = D₁ * (Sp.E⁻¹ * Sp'.E) * D₂⁻¹ := by
      rw [e1, e2]; group
    rw [this]
    exact ((inExp_inExpTo hD₁ j).mul hXj).mul (inExp_inExpTo hD₂ j).inv
  exact agree_of_perp b U hp1 hp2 h10 h20 j hW

end MultilinearJumps.Nilseq

end
