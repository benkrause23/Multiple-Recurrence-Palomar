module

public import MultipleRecurrence.Nilseq.LiftBasic
public import MultipleRecurrence.Nilseq.CompatLA

/-! # Property N4 layer: heights of the pull-back `Π⁻¹ Ū`

`exists_lift_vector`: a rational vector of the quotient of controlled height lifts, through a
`PiControlled` lift of a monomial map, to a rational vector of `H₁` of controlled height.
`pullbackPi_height`: `Π⁻¹ Ū` has controlled height when `V` and `Ū` do.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W66D

theorem one_tmul_injective (M : Type*) [AddCommGroup M] [Module ℚ M] :
    Function.Injective (fun x : M => (1 : ℝ) ⊗ₜ[ℚ] x) := by
  intro x y h
  let B := Module.Free.chooseBasis ℚ M
  apply B.repr.injective
  ext i
  have := congrArg (fun z => (B.baseChange ℝ).repr z i) h
  simp only [Module.Basis.baseChange_repr_tmul] at this
  simpa [Rat.smul_def] using this

theorem mem_of_one_tmul_mem {M : Type*} [AddCommGroup M] [Module ℚ M] (P : Submodule ℚ M) {x : M}
    (h : (1 : ℝ) ⊗ₜ[ℚ] x ∈ P.baseChange ℝ) : x ∈ P := by
  rw [W62C.baseChange_eq_ker_mkQ, LinearMap.mem_ker] at h
  have h2 : (1 : ℝ) ⊗ₜ[ℚ] (P.mkQ x) = (1 : ℝ) ⊗ₜ[ℚ] (0 : M ⧸ P) := by
    simpa using h
  exact (Submodule.Quotient.mk_eq_zero P).mp (one_tmul_injective _ h2)

theorem rlh_le_of_frac (n : ℤ) (D : ℕ) (hD : 0 < D) {P : ℝ} (hn : |(n : ℝ)| ≤ Real.exp P)
    (hDP : (D : ℝ) ≤ Real.exp P) : rationalLogHeight ((n : ℚ) / (D : ℤ)) ≤ P := by
  have hD0 : ((D : ℤ)) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨h1, h2⟩ := rational_fraction_entries_le n (D : ℤ) hD0
  unfold rationalLogHeight
  have hpos : (0 : ℝ) < max ((((n : ℚ) / (D : ℤ)).num.natAbs : ℕ) : ℝ) ((((n : ℚ) / (D : ℤ)).den : ℕ) : ℝ) :=
    lt_max_of_lt_right (by exact_mod_cast ((n : ℚ) / (D : ℤ)).den_pos)
  rw [Real.log_le_iff_le_exp hpos]
  refine max_le ?_ ?_
  · have : ((((n : ℚ) / (D : ℤ)).num.natAbs : ℕ) : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast h1
    refine this.trans ?_
    rw [Nat.cast_natAbs, Int.cast_abs]; exact hn
  · have : ((((n : ℚ) / (D : ℤ)).den : ℕ) : ℝ) ≤ (((D : ℤ).natAbs : ℕ) : ℝ) := by exact_mod_cast h2
    refine this.trans ?_
    simpa using hDP


section Vec
variable {L ι ιb : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype ιb] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
  (b : Module.Basis ι ℚ L) (bbar : Module.Basis ιb ℚ (Hq F W)) {t : ℝ}

/-- a rational vector of the quotient layer of controlled height lifts to a rational vector of `H₁`
in the corresponding layer, of controlled height (source line 301: lift by one rational section). -/
theorem exists_lift_vector (ht : 0 ≤ t) (hbb : BasisControlled bbar t)
    (hP : PiControlled F W b bbar t) {α : MultiIndex} (hα : α ≠ 0) (u : Hq F W)
    (hu : u ∈ (FHq F W).layer (deg α)) (hh : ∀ j, rationalLogHeight (bbar.repr u j) ≤ t) :
    ∃ y : H1 F W, y ∈ (FH F W).layer (deg α) ∧ redQ F W y = u ∧
      ∀ i, rationalLogHeight (b.repr (y : L) i) ≤ t ^ 2 + 3 * t := by
  classical
  have hmem : ((1 : ℝ) ⊗ₜ[ℚ] u) ∈ ((FHq F W).realLayer (deg α)).toSubmodule :=
    Submodule.tmul_mem_baseChange_of_mem 1 hu
  set gb : AMap (FHq F W) := monoA (FHq F W) α ((1 : ℝ) ⊗ₜ[ℚ] u) hmem with hgb
  have hgbN : gb.Normalized := monoA_normalized _ hα _ hmem
  have hcoef : ∀ β j, gb.coef bbar β j = if α = β then ((bbar.repr u j : ℚ) : ℝ) else 0 := by
    intro β j
    simp only [AMap.coef, hgb, coefficients_monoA]
    split_ifs
    · exact TauAux.repr_one_tmul bbar u j
    · simp
  have hslow : gb.IsSlow bbar (fun _ => 1) (Real.exp t) := by
    intro β j
    have h1 : monomialScale (fun _ : Var => (1 : ℝ)) β = 1 := by simp [monomialScale]
    rw [h1, div_one, hcoef]
    split_ifs
    · exact CompatAux.abs_le_exp_of_log (hh j)
    · simp [(Real.exp_pos t).le]
  set mb : ℕ := ∏ j, (bbar.repr u j).den with hmbdef
  have hmb : 0 < mb := Finset.prod_pos fun j _ => (bbar.repr u j).pos
  have hmbR : (mb : ℝ) ≤ Real.exp (t ^ 2) := by
    have h1 : ∀ j, ((bbar.repr u j).den : ℝ) ≤ Real.exp t := fun j =>
      (Nat.cast_le.mpr (CompatAux.rhl_of_log (hh j)).2).trans (Nat.floor_le (Real.exp_nonneg t))
    calc (mb : ℝ) = ∏ j, ((bbar.repr u j).den : ℝ) := by rw [hmbdef]; push_cast; rfl
      _ ≤ ∏ _j : ιb, Real.exp t := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => h1 j)
      _ = Real.exp ((Fintype.card ιb : ℝ) * t) := by
          rw [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.mpr (by nlinarith [hbb.1])
  have hrat : gb.IsRational bbar mb := by
    refine ⟨hmb, ?_⟩
    have h' : ∀ z : MultiIndex × ιb, ∃ n : ℤ, (n : ℝ) = (mb : ℝ) * gb.coef bbar z.1 z.2 := by
      intro z
      rw [hcoef]
      split_ifs
      · obtain ⟨n, hn⟩ := ClosureAux.exists_int_of_den_dvd (bbar.repr u z.2) mb
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
        exact ⟨n, hn.symm⟩
      · exact ⟨0, by simp⟩
    choose n hn using h'
    exact ⟨n, funext fun z => hn z⟩
  obtain ⟨lift, hl1, hl2, K, hK0, hKle, hl3⟩ := hP.2
  obtain ⟨hgV, hgN, hgPi⟩ := hl1 gb hgbN
  have hgS := hl2 (fun _ => 1) (Real.exp t) gb hgbN hslow
  have hgR := hl3 mb gb hgbN hrat
  set g : AMap F := lift gb with hg
  obtain ⟨zz, hzz⟩ := hgR.2
  have hz : ∀ i, (zz (α, i) : ℝ) = ((K * mb : ℕ) : ℝ) * g.coef b α i := by
    intro i
    have := congrFun hzz (α, i)
    exact this
  have hD : 0 < K * mb := Nat.mul_pos hK0 hmb
  set q : ι → ℚ := fun i => (zz (α, i) : ℚ) / (((K * mb : ℕ) : ℤ) : ℚ) with hq
  have hqR : ∀ i, ((q i : ℚ) : ℝ) = g.coef b α i := by
    intro i
    have hDR : ((K * mb : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    simp only [hq]
    push_cast
    rw [div_eq_iff (by exact_mod_cast hD.ne')]
    have := hz i
    push_cast at this hDR ⊢
    rw [this]; ring
  set x : L := b.equivFun.symm q with hx
  have hxq : ∀ i, b.repr x i = q i := fun i => by
    have := b.equivFun.apply_symm_apply q
    exact congrFun this i
  have hr : coefficients g.log α = (1 : ℝ) ⊗ₜ[ℚ] x := by
    apply (b.baseChange ℝ).repr.injective
    ext i
    rw [TauAux.repr_one_tmul, hxq, hqR]
    rfl
  have hxV : x ∈ (Vsub F W).U α := by
    apply mem_of_one_tmul_mem
    rw [← hr]
    exact hgV α
  rw [W62C.Vsub_U_eq F W hα] at hxV
  obtain ⟨y, hy, hyx⟩ := hxV
  refine ⟨y, hy, ?_, ?_⟩
  · -- `Π g = gb` determines `redQ y`
    obtain ⟨xx, hxx1, hxx2⟩ := PiMap_coefficient F W g hgV α
    have hyx' : ((y : H1 F W) : L) = x := hyx
    have hinc : inclR F W ((1 : ℝ) ⊗ₜ[ℚ] y) = (1 : ℝ) ⊗ₜ[ℚ] x := by
      simp only [inclR, LinearMap.baseChange_tmul]
      exact congrArg _ hyx'
    have hxy : xx = (1 : ℝ) ⊗ₜ[ℚ] y := W62C.inclR_injective F W (hxx1.trans (hr.trans hinc.symm))
    have hc1 : coefficients gb.log α = (1 : ℝ) ⊗ₜ[ℚ] u := by
      rw [hgb, coefficients_monoA]; simp
    rw [hgPi, hc1, hxy] at hxx2
    have : redR F W ((1 : ℝ) ⊗ₜ[ℚ] y) = (1 : ℝ) ⊗ₜ[ℚ] (redQ F W y) := by
      simp [redR, LinearMap.baseChange_tmul]
    rw [this] at hxx2
    exact one_tmul_injective _ hxx2.symm
  · intro i
    have hyx' : ((y : H1 F W) : L) = x := hyx
    rw [hyx', hxq]
    simp only [hq]
    have hDR : ((K * mb : ℕ) : ℝ) ≤ Real.exp (t ^ 2 + 3 * t) := by
      push_cast
      calc (K : ℝ) * mb ≤ Real.exp t * Real.exp (t ^ 2) :=
            mul_le_mul hKle hmbR (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (t + t ^ 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (t ^ 2 + 3 * t) := Real.exp_le_exp.mpr (by linarith)
    have hn : |((zz (α, i) : ℤ) : ℝ)| ≤ Real.exp (t ^ 2 + 3 * t) := by
      rw [hz i, abs_mul, Nat.abs_cast]
      have hc := hgS α i
      have h1 : monomialScale (fun _ : Var => (1 : ℝ)) α = 1 := by simp [monomialScale]
      rw [h1, div_one] at hc
      calc ((K * mb : ℕ) : ℝ) * |g.coef b α i|
          ≤ ((K * mb : ℕ) : ℝ) * (Real.exp t * Real.exp t) :=
            mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
        _ ≤ Real.exp (t ^ 2 + t) * (Real.exp t * Real.exp t) := by
            gcongr
            · push_cast
              calc (K : ℝ) * mb ≤ Real.exp t * Real.exp (t ^ 2) :=
                    mul_le_mul hKle hmbR (Nat.cast_nonneg _) (Real.exp_nonneg _)
                _ = Real.exp (t ^ 2 + t) := by rw [← Real.exp_add]; ring_nf
        _ = Real.exp (t ^ 2 + 3 * t) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    exact rlh_le_of_frac (zz (α, i)) (K * mb) hD hn hDR

end Vec


/-! ### height of the pull-back -/

section RatH
variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] (b : Module.Basis ι ℚ L)

theorem ratHeight_mono {p p' : ℝ} (h : p ≤ p') {P : Submodule ℚ L} (hP : MGSub.RatHeightLE b p P) :
    MGSub.RatHeightLE b p' P := by
  obtain ⟨k, v, h1, h2⟩ := hP
  exact ⟨k, v, h1, fun i j => (h2 i j).trans h⟩

theorem ratHeight_bot (p : ℝ) : MGSub.RatHeightLE b p (⊥ : Submodule ℚ L) :=
  ⟨0, Fin.elim0, by simp, fun i => i.elim0⟩

theorem ratHeight_sup {p : ℝ} {P Q : Submodule ℚ L} (hP : MGSub.RatHeightLE b p P)
    (hQ : MGSub.RatHeightLE b p Q) : MGSub.RatHeightLE b p (P ⊔ Q) := by
  obtain ⟨k, v, h1, h2⟩ := hP
  obtain ⟨k', w, h1', h2'⟩ := hQ
  refine ⟨k + k', Fin.append v w, ?_, ?_⟩
  · rw [← h1, ← h1', ← Submodule.span_union]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · left; exact ⟨i, by simp⟩
      · right; exact ⟨i, by simp⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd k' i, by simp⟩
      · exact ⟨Fin.natAdd k i, by simp⟩
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h2 i j
    · simpa using h2' i j

end RatH

section Pull
variable {L ι ιb : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype ιb] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
  (b : Module.Basis ι ℚ L) (bbar : Module.Basis ιb ℚ (Hq F W)) {t : ℝ}

theorem redQ_eq_zero_iff (w : H1 F W) : redQ F W w = 0 ↔ w ∈ (FH F W).layer (s + 1) :=
  lieQuotientMap_eq_zero ((FH F W).layerIdeal (s + 1)) w

/-- the pull-back is spanned by lifts of generators of `Ū_α` and by `𝔥_{s+1}` -/
theorem pullback_eq_sup {α : MultiIndex} (hα : α ≠ 0) (hd : deg α ≤ s + 1)
    (Ubar : MGSub (FHq F W)) {k : ℕ} (v : Fin k → Hq F W)
    (hv : Submodule.span ℚ (Set.range v) = Ubar.U α) (y : Fin k → H1 F W)
    (hy1 : ∀ i, y i ∈ (FH F W).layer (deg α)) (hy2 : ∀ i, redQ F W (y i) = v i) :
    (MGSub.pullbackPi F W Ubar).U α =
      Submodule.span ℚ (Set.range fun i => ((y i : H1 F W) : L)) ⊔
        (Vsub F W).U (Finsupp.single 0 (s + 1)) := by
  classical
  have hα0 : (Finsupp.single (0 : Var) (s + 1) : MultiIndex) ≠ 0 := by
    intro h
    have := congrArg (fun f : MultiIndex => f 0) h
    simp at this
  have hdeg0 : deg (Finsupp.single (0 : Var) (s + 1) : MultiIndex) = s + 1 := by
    unfold deg; rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp
  have hV0 := W62C.Vsub_U_eq F W hα0
  rw [hdeg0] at hV0
  have hVα := W62C.Vsub_U_eq F W hα
  have hlay : (FH F W).layer (s + 1) ≤ (FH F W).layer (deg α) := (FH F W).antitone hd
  apply le_antisymm
  · rintro z ⟨hzV, hzP⟩
    rw [hVα] at hzV
    obtain ⟨y', hy', rfl⟩ := hzV
    obtain ⟨w, hw, hwz⟩ := hzP
    have hww : w = y' := Subtype.ext hwz
    subst hww
    have hmem : redQ F W w ∈ Submodule.span ℚ (Set.range v) := by rw [hv]; exact hw
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
    have hw' : w - ∑ i, c i • y i ∈ (FH F W).layer (s + 1) := by
      rw [← redQ_eq_zero_iff, map_sub, map_sum]
      simp only [map_smul, hy2, hc, sub_self]
    have hsplit : (H1 F W).incl.toLinearMap w =
        ∑ i, c i • (H1 F W).incl.toLinearMap (y i) +
          (H1 F W).incl.toLinearMap (w - ∑ i, c i • y i) := by
      rw [map_sub, map_sum]; simp only [map_smul]; abel
    rw [hsplit]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_) ?_
    · exact Submodule.subset_span ⟨i, rfl⟩
    · rw [hV0]; exact ⟨_, hw', rfl⟩
  · refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hVα]; exact ⟨y i, hy1 i, rfl⟩
      · refine ⟨y i, ?_, rfl⟩
        change redQ F W (y i) ∈ Ubar.U α
        rw [hy2, ← hv]; exact Submodule.subset_span ⟨i, rfl⟩
    · rw [hV0]
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hVα]; exact ⟨w, hlay hw, rfl⟩
      · refine ⟨w, ?_, rfl⟩
        change redQ F W w ∈ Ubar.U α
        rw [(redQ_eq_zero_iff F W w).mpr hw]
        exact Submodule.zero_mem _

theorem pullbackPi_height (ht : 0 ≤ t) (hbb : BasisControlled bbar t)
    (hP : PiControlled F W b bbar t) (hV : (Vsub F W).HeightLE b t) (Ubar : MGSub (FHq F W))
    (hU : Ubar.HeightLE bbar t) : (MGSub.pullbackPi F W Ubar).HeightLE b (t ^ 2 + 3 * t) := by
  classical
  intro α
  have hle : t ≤ t ^ 2 + 3 * t := by nlinarith
  by_cases hα : α = 0
  · subst hα
    rw [(MGSub.pullbackPi F W Ubar).zero_eq]
    exact ratHeight_bot b _
  by_cases hd : deg α ≤ s + 1
  · obtain ⟨k, v, hv, hvh⟩ := hU α
    have hlift : ∀ i : Fin k, ∃ y : H1 F W, y ∈ (FH F W).layer (deg α) ∧ redQ F W y = v i ∧
        ∀ j, rationalLogHeight (b.repr (y : L) j) ≤ t ^ 2 + 3 * t := fun i =>
      exists_lift_vector F W b bbar ht hbb hP hα (v i)
        (Ubar.le_layer α (hv ▸ Submodule.subset_span ⟨i, rfl⟩)) (hvh i)
    choose y hy1 hy2 hy3 using hlift
    rw [pullback_eq_sup F W hα hd Ubar v hv y hy1 hy2]
    refine ratHeight_sup b ⟨k, fun i => (y i : L), rfl, fun i j => hy3 i j⟩
      (ratHeight_mono b hle (hV _))
  · have h1 : (MGSub.pullbackPi F W Ubar).U α ≤ F.layer (deg α) :=
      (MGSub.pullbackPi F W Ubar).le_layer α
    have h2 : F.layer (deg α) ≤ F.layer (s + 1 + 1) := F.antitone (by omega)
    have h3 : (MGSub.pullbackPi F W Ubar).U α = ⊥ :=
      le_bot_iff.mp (h1.trans (h2.trans F.terminal.le))
    rw [h3]
    exact ratHeight_bot b _

end Pull

end W66D
end MultilinearJumps.Nilseq

end
