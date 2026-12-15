module

public import MultipleRecurrence.Nilseq.TauQuant

/-! # Compatibility of splittings: rational linear algebra

The small-vector observation `compat_small_vector` of [NS] `cert:compat`: a slow vector and a
vector of controlled denominator whose sum lies in a rational subspace of controlled height each
lie in it.  The rational subspace is given as the real range of a rational matrix; a controlled
generalized inverse (`exists_bounded_rational_image_section` of the library) turns the range into
the kernel of a rational matrix of controlled height, and `rational_matrix_kernel_separation`
(the library's separation lemma for the real denominator grid) finishes.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace CompatAux

theorem rhl_of_log {q : ℚ} {p : ℝ} (h : rationalLogHeight q ≤ p) :
    RationalHeightLE q ⌊Real.exp p⌋₊ := by
  unfold rationalLogHeight at h
  have hpos : (0 : ℝ) < max (q.num.natAbs : ℝ) (q.den : ℝ) :=
    lt_max_of_lt_right (by exact_mod_cast q.den_pos)
  have h2 := (Real.log_le_iff_le_exp hpos).mp h
  exact ⟨Nat.le_floor ((le_max_left _ _).trans h2), Nat.le_floor ((le_max_right _ _).trans h2)⟩

theorem log_of_rhl {q : ℚ} {H : ℕ} {P : ℝ} (hq : RationalHeightLE q H)
    (hH : (H : ℝ) ≤ Real.exp P) : rationalLogHeight q ≤ P := by
  unfold rationalLogHeight
  have hpos : (0 : ℝ) < max (q.num.natAbs : ℝ) (q.den : ℝ) :=
    lt_max_of_lt_right (by exact_mod_cast q.den_pos)
  rw [Real.log_le_iff_le_exp hpos]
  refine le_trans ?_ hH
  exact max_le (by exact_mod_cast hq.1) (by exact_mod_cast hq.2)

theorem abs_le_exp_of_log {q : ℚ} {p : ℝ} (h : rationalLogHeight q ≤ p) :
    |(q : ℝ)| ≤ Real.exp p :=
  ((rhl_of_log h).abs_real_le).trans (Nat.floor_le (Real.exp_nonneg p))

theorem one_le_floor_exp {p : ℝ} (hp : 0 ≤ p) : 1 ≤ ⌊Real.exp p⌋₊ :=
  Nat.le_floor (by simpa using Real.one_le_exp hp)

section Defining
variable {ρ κ : Type*} [Fintype ρ] [Fintype κ]

/-- real cast of a rational matrix -/
def rm (A : Matrix ρ κ ℚ) : Matrix ρ κ ℝ := Matrix.of fun i j => (A i j : ℝ)

theorem rm_mul {σ : Type*} [Fintype σ] (A : Matrix ρ σ ℚ) (B : Matrix σ κ ℚ) :
    rm (A * B) = rm A * rm B := by
  ext i j
  simp [rm, Matrix.mul_apply]

theorem rm_one [DecidableEq ρ] : rm (1 : Matrix ρ ρ ℚ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [rm, Matrix.one_apply, h]

theorem rm_sub (A B : Matrix ρ κ ℚ) : rm (A - B) = rm A - rm B := by
  ext i j
  simp [rm]

/-- real range of a rational matrix -/
def rangeR (A : Matrix ρ κ ℚ) : Submodule ℝ (ρ → ℝ) := LinearMap.range (rm A).mulVecLin

theorem mem_rangeR_iff [DecidableEq ρ] {A : Matrix ρ κ ℚ} {S : Matrix κ ρ ℚ} (hS : A * S * A = A) (x : ρ → ℝ) :
    x ∈ rangeR A ↔ rm (1 - A * S) *ᵥ x = 0 := by
  have hS' : rm A * rm S * rm A = rm A := by rw [← rm_mul, ← rm_mul, hS]
  constructor
  · rintro ⟨z, rfl⟩
    change rm (1 - A * S) *ᵥ (rm A *ᵥ z) = 0
    rw [rm_sub, rm_one, rm_mul, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hS']
    simp
  · intro h
    refine ⟨rm S *ᵥ x, ?_⟩
    rw [rm_sub, rm_one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, rm_mul] at h
    change rm A *ᵥ (rm S *ᵥ x) = x
    rw [Matrix.mulVec_mulVec]
    exact h.symm


theorem exists_defining [DecidableEq ρ] (A : Matrix ρ κ ℚ) {p : ℝ} (hp : 0 ≤ p)
    (hρ : (Fintype.card ρ : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hA : ∀ i j, rationalLogHeight (A i j) ≤ p) :
    ∃ S : Matrix κ ρ ℚ, A * S * A = A ∧ (∀ i j, rationalLogHeight (S i j) ≤ (p + 2) ^ 7) ∧
      ∀ i j, rationalLogHeight (((1 : Matrix ρ ρ ℚ) - A * S) i j) ≤ (p + 2) ^ 10 := by
  classical
  have hH : 1 ≤ ⌊Real.exp p⌋₊ := one_le_floor_exp hp
  have hHp : ((⌊Real.exp p⌋₊ : ℕ) : ℝ) ≤ Real.exp p := Nat.floor_le (Real.exp_nonneg p)
  have hAh : ∀ i j, RationalHeightLE (A i j) ⌊Real.exp p⌋₊ := fun i j => rhl_of_log (hA i j)
  obtain ⟨S, hS, hSh⟩ := exists_bounded_rational_image_section A hH hAh
  refine ⟨S, hS, fun i j => log_of_rhl (hSh i j)
    (rationalKernelHeight_le_budget _ _ hp hρ hHp), fun i j => ?_⟩
  have hI : RationalHeightLE ((1 : Matrix ρ ρ ℚ) i j) 1 := by
    by_cases hij : i = j
    · simpa [Matrix.one_apply, hij] using rationalHeightLE_one (by decide : 1 ≤ 1)
    · simpa [Matrix.one_apply, hij] using rationalHeightLE_zero (by decide : 1 ≤ 1)
  have hprod := rationalHeightLE_matrix_mul A S hAh hSh i j
  have hsub : RationalHeightLE (((1 : Matrix ρ ρ ℚ) - A * S) i j)
      (imageDefiningHeight (Fintype.card κ) (Fintype.card ρ) ⌊Real.exp p⌋₊) := by
    simpa only [Matrix.sub_apply, imageDefiningHeight, mul_one] using hI.sub hprod
  exact log_of_rhl hsub (imageDefiningHeight_le_exp _ _ _ hp hκ hρ hHp)

theorem poly_bound_16 {p : ℝ} (hp : 0 ≤ p) :
    p ^ 2 * (p + 2) ^ 10 + 3 * p + (p + 2) ^ 10 + 1 < (p + 16) ^ 16 := by
  have hu : (2 : ℝ) ≤ p + 2 := by linarith
  have hu0 : (0 : ℝ) ≤ p + 2 := by linarith
  have h2 : p ^ 2 * (p + 2) ^ 10 ≤ (p + 2) ^ 12 := by
    calc p ^ 2 * (p + 2) ^ 10 ≤ (p + 2) ^ 2 * (p + 2) ^ 10 := by gcongr; linarith
      _ = (p + 2) ^ 12 := by ring
  have h3 : (p + 2) ^ 10 ≤ (p + 2) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h11 : (2 : ℝ) ^ 11 ≤ (p + 2) ^ 11 := pow_le_pow_left₀ (by norm_num) hu 11
  have h4 : 3 * p + 1 ≤ (p + 2) ^ 12 := by
    calc 3 * p + 1 ≤ (p + 2) * 2 ^ 11 := by nlinarith
      _ ≤ (p + 2) * (p + 2) ^ 11 := mul_le_mul_of_nonneg_left h11 hu0
      _ = (p + 2) ^ 12 := by ring
  have h12 : (1 : ℝ) ≤ (p + 2) ^ 12 := one_le_pow₀ (by linarith)
  have h5 : (p + 2) ^ 16 ≤ (p + 16) ^ 16 := by gcongr; linarith
  have h6 : (2 : ℝ) ^ 4 ≤ (p + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hu 4
  have h7 : 4 * (p + 2) ^ 12 ≤ (p + 2) ^ 16 := by
    calc 4 * (p + 2) ^ 12 ≤ (p + 2) ^ 4 * (p + 2) ^ 12 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
      _ = (p + 2) ^ 16 := by ring
  nlinarith

theorem small_core (A : Matrix ρ κ ℚ) {p : ℝ} (hp : 0 ≤ p)
    (hρ : (Fintype.card ρ : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hA : ∀ i j, rationalLogHeight (A i j) ≤ p) {m : ℕ} (hm : 0 < m)
    (hmp : (m : ℝ) ≤ Real.exp p) {θ : ℝ} (hθ : Real.exp ((p + 16) ^ 16) ≤ θ) {x y : ρ → ℝ}
    (hx : ∀ i, |x i| ≤ Real.exp p / θ) (hy : y ∈ realDenominatorGrid m)
    (hxy : x + y ∈ rangeR A) : x ∈ rangeR A ∧ y ∈ rangeR A := by
  classical
  obtain ⟨S, hS, -, hQ⟩ := exists_defining A hp hρ hκ hA
  set Q : Matrix ρ ρ ℚ := 1 - A * S with hQdef
  have hker : rm Q *ᵥ (x + y) = 0 := (mem_rangeR_iff hS _).mp hxy
  set P10 : ℝ := (p + 2) ^ 10 with hP10
  set H : ℕ := ⌊Real.exp P10⌋₊ with hH
  have hHle : (H : ℝ) ≤ Real.exp P10 := Nat.floor_le (Real.exp_nonneg _)
  have hQh : ∀ i j, RationalHeightLE (Q i j) H := fun i j => rhl_of_log (hQ i j)
  have hQabs : ∀ i j, |((Q i j : ℚ) : ℝ)| ≤ ((H : NNReal) : ℝ) := by
    intro i j
    rw [NNReal.coe_natCast]
    exact (hQh i j).abs_real_le
  have hθpos : 0 < θ := lt_of_lt_of_le (Real.exp_pos _) hθ
  have hdist : dist y (x + y) ≤ Real.exp p / θ := by
    rw [dist_eq_norm]
    have : y - (x + y) = -x := by abel
    rw [this, norm_neg]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun i => by simpa [Real.norm_eq_abs] using hx i)
  have hP10nn : 0 ≤ P10 := by positivity
  have hexp1 : (1 : ℝ) ≤ Real.exp P10 := Real.one_le_exp hP10nn
  have hD : ((matrixDenominator Q : ℕ) : ℝ) ≤ Real.exp (p ^ 2 * P10) := by
    have h1 := matrixDenominator_le Q hQh
    have h2 : ((matrixDenominator Q : ℕ) : ℝ) ≤ (H : ℝ) ^ (Fintype.card ρ * Fintype.card ρ) := by
      exact_mod_cast h1
    refine h2.trans ?_
    calc (H : ℝ) ^ (Fintype.card ρ * Fintype.card ρ)
        ≤ (Real.exp P10) ^ (Fintype.card ρ * Fintype.card ρ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hHle _
      _ = Real.exp (((Fintype.card ρ * Fintype.card ρ : ℕ) : ℝ) * P10) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (p ^ 2 * P10) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ hP10nn
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ρ)]
  have hn1 : ((Fintype.card ρ : ℝ) + 1) ≤ Real.exp p := by
    linarith [Real.add_one_le_exp p]
  have hH1 : (H : ℝ) + 1 ≤ Real.exp (P10 + 1) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hnear : ((matrixDenominator Q * m : ℕ) : ℝ) *
      (((Fintype.card ρ : ℝ) + 1) * (((H : NNReal) : ℝ) + 1)) * dist y (x + y) < 1 := by
    rw [NNReal.coe_natCast, Nat.cast_mul]
    have hexp_pos := Real.exp_pos
    calc (↑(matrixDenominator Q) * (m : ℝ)) * (((Fintype.card ρ : ℝ) + 1) * ((H : ℝ) + 1)) *
          dist y (x + y)
        ≤ (Real.exp (p ^ 2 * P10) * Real.exp p) * (Real.exp p * Real.exp (P10 + 1)) *
          (Real.exp p / θ) := by
          gcongr
      _ = Real.exp (p ^ 2 * P10 + p + (p + (P10 + 1)) + p) / θ := by
          simp only [Real.exp_add]
          ring
      _ < 1 := by
          rw [div_lt_one hθpos]
          refine lt_of_lt_of_le ?_ hθ
          apply Real.exp_lt_exp.mpr
          have := poly_bound_16 hp
          simp only [hP10]
          nlinarith
  have hy0 := rational_matrix_kernel_separation Q (H : NNReal) hQabs m hm y (x + y) hy hker hnear
  have hyR : y ∈ rangeR A := (mem_rangeR_iff hS _).mpr hy0
  exact ⟨by simpa using Submodule.sub_mem _ hxy hyR, hyR⟩

end Defining

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {ι : Type*} [Fintype ι]

/-- a rational subspace of height `≤ p` is spanned by at most `dim L` vectors of height `≤ p`. -/
theorem ratHeight_reduce (b : Module.Basis ι ℚ L) {p : ℝ} {V : Submodule ℚ L}
    (hV : MGSub.RatHeightLE b p V) :
    ∃ (d : ℕ) (w : Fin d → L), d ≤ Fintype.card ι ∧ Submodule.span ℚ (Set.range w) = V ∧
      ∀ k i, rationalLogHeight (b.repr (w k) i) ≤ p := by
  obtain ⟨k, v, hspan, hh⟩ := hV
  have : FiniteDimensional ℚ L := Module.Finite.of_basis b
  obtain ⟨f, hf, hfspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
  refine ⟨_, f, ?_, hfspan.trans hspan, ?_⟩
  · rw [hspan]
    have := Submodule.finrank_le V
    rwa [Module.finrank_eq_card_basis b] at this
  · intro k' i
    obtain ⟨k'', hk''⟩ := hf k'
    rw [← hk'']
    exact hh k'' i

/-- the coordinate matrix of a finite family of vectors -/
noncomputable def coordMatrix (b : Module.Basis ι ℚ L) {d : ℕ} (w : Fin d → L) : Matrix ι (Fin d) ℚ :=
  Matrix.of fun i k => b.repr (w k) i

theorem mem_baseChange_iff (b : Module.Basis ι ℚ L) {d : ℕ} (w : Fin d → L) {V : Submodule ℚ L}
    (hspan : Submodule.span ℚ (Set.range w) = V) (x : ℝ ⊗[ℚ] L) :
    x ∈ V.baseChange ℝ ↔ (fun i => (b.baseChange ℝ).repr x i) ∈ rangeR (coordMatrix b w) := by
  rw [← real_span_rational_family V w hspan, real_span_family_mem_iff_coordinates b w x]
  have : rangeR (coordMatrix b w) =
      Submodule.span ℝ (Set.range fun j i => ((b.repr (w j) i : ℚ) : ℝ)) := by
    unfold rangeR
    rw [Matrix.range_mulVecLin]
    congr 1
  rw [this]
  rfl

end Lie

end CompatAux

/-- `#small-vector`: a slow vector (norm `≤ B A^{-α}`, `|α| ≥ 1`) plus a vector of denominator `m`
lying in a rational subspace `V` of height `≤ p` each lie in `V` once all sides are large. -/
theorem compat_small_vector (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p → BasisControlled b p →
      ∀ (V : Submodule ℚ L), MGSub.RatHeightLE b p V →
      ∀ (m : ℕ), 0 < m → (m : ℝ) ≤ Real.exp p →
      ∀ (θ : ℝ), Real.exp ((p + C) ^ C) ≤ θ →
      ∀ (x y : ℝ ⊗[ℚ] L),
        (∀ i, |(b.baseChange ℝ).repr x i| ≤ Real.exp p / θ) →
        ((fun i => (b.baseChange ℝ).repr y i) ∈ realDenominatorGrid m) →
        x + y ∈ (V.baseChange ℝ) → x ∈ V.baseChange ℝ ∧ y ∈ V.baseChange ℝ := by
  have _ := s
  refine ⟨16, by norm_num, ?_⟩
  intro L ι _ _ _ b p hp hb V hV m hm hmp θ hθ x y hx hy hxy
  classical
  obtain ⟨d, w, hd, hspan, hh⟩ := CompatAux.ratHeight_reduce b hV
  have hA : ∀ i k, rationalLogHeight (CompatAux.coordMatrix b w i k) ≤ p := fun i k => hh k i
  have hxy' := (CompatAux.mem_baseChange_iff b w hspan _).mp hxy
  have hxy'' : (fun i => (b.baseChange ℝ).repr x i) + (fun i => (b.baseChange ℝ).repr y i) ∈
      CompatAux.rangeR (CompatAux.coordMatrix b w) := by
    have h : (fun i => (b.baseChange ℝ).repr (x + y) i) =
        (fun i => (b.baseChange ℝ).repr x i) + (fun i => (b.baseChange ℝ).repr y i) := by
      ext i; simp
    rw [← h]; exact hxy'
  have := CompatAux.small_core (CompatAux.coordMatrix b w) hp hb.1
    (by simpa using (Nat.cast_le (α := ℝ).mpr hd).trans hb.1) hA hm hmp (by exact_mod_cast hθ) hx hy hxy''
  exact ⟨(CompatAux.mem_baseChange_iff b w hspan _).mpr this.1, (CompatAux.mem_baseChange_iff b w hspan _).mpr this.2⟩

end MultilinearJumps.Nilseq
end
