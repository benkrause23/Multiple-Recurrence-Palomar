module

public import MultipleRecurrence.Nilseq.ClosureModel

/-!
# Closure layer: BCH coordinate polynomials for `AMap`

The coordinates (with values in `Rg`) of a product of `k` adapted maps are given by the BCH
coordinate polynomials of the library, evaluated at the coordinates of the factors.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace ClosureAux

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {ι : Type*} [Fintype ι]

theorem height_of_controlled {b : Module.Basis ι ℚ L} {p : ℝ} (hb : BasisControlled b p)
    (i j k : ι) :
    RationalHeightLE (lieStructureConstants b i j k) ⌊Real.exp p⌋₊ := by
  have h := hb.2 i j k
  unfold rationalLogHeight at h
  have hpos : (0 : ℝ) < max ((lieStructureConstants b i j k).num.natAbs : ℝ)
      ((lieStructureConstants b i j k).den : ℝ) := by
    apply lt_max_of_lt_right
    exact_mod_cast (lieStructureConstants b i j k).den_pos
  have h2 := (Real.log_le_iff_le_exp hpos).mp h
  constructor
  · exact Nat.le_floor ((le_max_left _ _).trans h2)
  · exact Nat.le_floor ((le_max_right _ _).trans h2)

theorem structure_rg (b : Module.Basis ι ℚ L) (i j k : ι) :
    algebraMap ℚ Rg (lieStructureConstants b i j k) =
      (b.baseChange Rg).repr ⁅(b.baseChange Rg) i, (b.baseChange Rg) j⁆ k := by
  simp [Module.Basis.baseChange_apply, LieAlgebra.ExtendScalars.bracket_tmul,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, lieStructureConstants]

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
  {ι : Type*} [Fintype ι]

theorem xc_prod_eq (b : Module.Basis ι ℚ L) {k : ℕ} (r : Fin k → AMap F)
    (f : Fin k → Rg ⊗[ℚ] L) (hf : ∀ j, f j = Psi (r j).log) (i : ι) :
    xc b (((List.finRange k).map r).prod) i =
      (b.baseChange Rg).repr (lieBCHList s f (List.finRange k)) i := by
  have h1 : toModel F (((List.finRange k).map r).prod) =
      (((List.finRange k).map (fun j => (⟨f j⟩ : NilpotentLieBCHGroup (Rg ⊗[ℚ] L) s
        (rgNil F.lowerCentralSeries_eq_bot)))).prod) := by
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    apply NilpotentLieBCHGroup.ext
    rw [Function.comp_apply, toModel_coord, hf]
  have h2 := lieBCHList_group_prod s (rgNil F.lowerCentralSeries_eq_bot) f (List.finRange k)
  unfold xc
  rw [← toModel_coord, h1, h2]

end

/-- the BCH coordinate polynomials, in `Rg`-valued coordinates -/
theorem coord_poly (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (b : Module.Basis ι ℚ L) (p : ℝ) (k : ℕ),
      0 ≤ p → BasisControlled b p →
      ∃ P : ι → MvPolynomial (Fin k × ι) ℚ,
        (∀ (r : Fin k → AMap F) (i : ι),
          xc b (((List.finRange k).map r).prod) i =
            MvPolynomial.aeval (fun ji : Fin k × ι => xc b (r ji.1) ji.2) (P i)) ∧
        (∀ i, (P i).totalDegree ≤ s) ∧
        (∀ i, (P i).support.card ≤ (s + 1) * (Fintype.card (Fin k) * Fintype.card ι + 1) ^ s) ∧
        ∀ i m, (((P i).coeff m).num.natAbs : ℝ) ≤ Real.exp ((p + k + C) ^ C) ∧
          (((P i).coeff m).den : ℝ) ≤ Real.exp ((p + k + C) ^ C) := by
  obtain ⟨C, hC, hpoly⟩ := exists_bch_product_coordinate_polynomials_exp_height s
  refine ⟨C, hC, ?_⟩
  intro L ι _ _ _ F b p k hp hb
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨P, heval, hdeg, hcard, hheight⟩ := hpoly (X := Fin k) (R := Rg) (L := Rg ⊗[ℚ] L)
    (b.baseChange Rg) (lieStructureConstants b) ⌊Real.exp p⌋₊ (p + k) (List.finRange k)
    (structure_rg b) (rgNil F.lowerCentralSeries_eq_bot) (by linarith)
    (by have := hb.1; linarith) (by simpa using hp) (by simpa using hp)
    ((Nat.floor_le (Real.exp_nonneg p)).trans (Real.exp_le_exp.mpr (by linarith)))
    (height_of_controlled hb)
  refine ⟨P, ?_, hdeg, hcard, hheight⟩
  intro r i
  rw [xc_prod_eq b r (fun j => Psi (r j).log) (fun _ => rfl) i, ← heval (fun j => Psi (r j).log) i]
  rfl

end ClosureAux
end MultilinearJumps.Nilseq

end
