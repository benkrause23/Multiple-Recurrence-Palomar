module

public import MultipleRecurrence.Analysis.LogDet
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Sampling a spanning set
Lemma `sample`: if `a` is a finitely supported random vector in `ℝ^r` that avoids every proper
subspace with probability at least `κ`, then `R` pairwise independent copies of `a` fail to span
with probability at most `4 r² / (R κ²)`. After the change of variables `X = S a / |S a|` coming
from the first-order condition of the log-det minimiser, the empirical second-moment matrix is
within Frobenius distance `κ / 2r` of its mean except on an event of small probability
(Chebyshev, using pairwise independence). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

universe u

namespace MultilinearJumps

namespace Sample

open Matrix

open Classical in
/-- The normalised transformed vector. -/
noncomputable def Xf {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) : Fin r → ℝ :=
  if v = 0 then 0 else (Real.sqrt ((S *ᵥ v) ⬝ᵥ (S *ᵥ v)))⁻¹ • (S *ᵥ v)

lemma Xf_zero {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) : Xf S 0 = 0 := by simp [Xf]

lemma Xf_dot_self_le {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) :
    Xf S v ⬝ᵥ Xf S v ≤ 1 := by
  unfold Xf
  split_ifs with hv
  · simp
  · set w := S *ᵥ v
    have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hs := Real.sq_sqrt hw
    set s := Real.sqrt (w ⬝ᵥ w)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    by_cases h0 : s = 0
    · simp [h0]
    · have : s⁻¹ * (s⁻¹ * (w ⬝ᵥ w)) = 1 := by
        rw [← hs]; field_simp
      rw [this]

lemma Xf_sq {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) {v : Fin r → ℝ} (hv : v ≠ 0) (z : Fin r → ℝ) :
    (Xf S v ⬝ᵥ z) ^ 2 = ((S *ᵥ v) ⬝ᵥ z) ^ 2 / ((S *ᵥ v) ⬝ᵥ (S *ᵥ v)) := by
  unfold Xf
  simp only [hv, ↓reduceIte]
  set w := S *ᵥ v
  have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hs := Real.sq_sqrt hw
  rw [smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, hs, div_eq_inv_mul]

open Classical in
lemma exists_frame {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v) {κ : ℝ} (hκ : 0 < κ)
    (hspan : ∀ W : Submodule ℝ (Fin r → ℝ), W ≠ ⊤ →
      κ ≤ ∑ v ∈ P.support, if v ∈ W then 0 else P v) :
    ∃ S : Matrix (Fin r) (Fin r) ℝ, IsUnit S.det ∧ ∀ z : Fin r → ℝ,
      κ / (2 * r) * (z ⬝ᵥ z) ≤ ∑ v ∈ P.support, P v * (Xf S v ⬝ᵥ z) ^ 2 := by
  obtain ⟨M, hMh, hM1, hfoc⟩ := exists_logdet_first_order P hP hκ hspan
  have hPD : M.PosDef := by
    have := (Matrix.PosDef.one (n := Fin r) (R := ℝ)).add_posSemidef hM1
    simpa using this
  open scoped MatrixOrder in
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hPD.posSemidef.nonneg
  have hMS : M = Sᵀ * S := by
    rw [hS]; simp [star_eq_conjTranspose]
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hPD.isUnit
  have hdetS : IsUnit S.det := by
    have h : M.det = S.det * S.det := by rw [hMS, det_mul, det_transpose]
    rw [h] at hdetM
    exact (IsUnit.mul_iff.1 hdetM).1
  refine ⟨S, hdetS, fun z => ?_⟩
  have hdt : ∀ (z u : Fin r → ℝ), (Sᵀ *ᵥ z) ⬝ᵥ u = z ⬝ᵥ (S *ᵥ u) := fun z u => by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hinv : M⁻¹ * Sᵀ = S⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [Matrix.mul_assoc, ← hMS]
    exact Matrix.nonsing_inv_mul _ hdetM
  have hq : (Sᵀ *ᵥ z) ⬝ᵥ (M⁻¹ *ᵥ (Sᵀ *ᵥ z)) = z ⬝ᵥ z := by
    rw [Matrix.mulVec_mulVec, hinv, hdt, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetS,
      Matrix.one_mulVec]
  have h0 := hfoc.dotProduct_mulVec_nonneg (Sᵀ *ᵥ z)
  simp only [star_trivial] at h0
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hq] at h0
  have e : ∀ v ∈ P.support, (Sᵀ *ᵥ z) ⬝ᵥ (((if v = 0 then 0 else P v / (v ⬝ᵥ (M *ᵥ v))) •
      Matrix.vecMulVec v v) *ᵥ (Sᵀ *ᵥ z)) = P v * (Xf S v ⬝ᵥ z) ^ 2 := by
    intro v _
    rw [Matrix.smul_mulVec, dotProduct_smul, LogDet.quad_vecMulVec, smul_eq_mul]
    by_cases hv : v = 0
    · simp [hv, Xf_zero]
    · simp only [hv, ↓reduceIte]
      rw [Xf_sq S hv, hMS, ← Matrix.mulVec_mulVec, dotProduct_comm v (Sᵀ *ᵥ (S *ᵥ v)), hdt,
        dotProduct_comm v (Sᵀ *ᵥ z), hdt, dotProduct_comm z]
      ring
  rw [Finset.sum_congr rfl e] at h0
  linarith

section prob

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ}

lemma map_eq_sum_dirac (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) {b : Ω → (Fin r → ℝ)} (hb : Measurable b)
    (hlaw : ∀ v, μ (b ⁻¹' {v}) = ENNReal.ofReal (P v)) :
    μ.map b = ∑ v ∈ P.support, ENNReal.ofReal (P v) • Measure.dirac v := by
  classical
  have hmeasT : MeasurableSet (P.support : Set (Fin r → ℝ)) := P.support.measurableSet
  have hpre : μ (b ⁻¹' (P.support : Set _)) = 1 := by
    have : b ⁻¹' (P.support : Set _) = ⋃ v ∈ P.support, b ⁻¹' {v} := by ext; simp
    rw [this, measure_biUnion_finset]
    · simp_rw [hlaw]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hP v)]
      have : ∑ v ∈ P.support, P v = 1 := hP1
      rw [this]; simp
    · intro v _ w _ hvw
      exact Disjoint.preimage _ (Set.disjoint_singleton.2 hvw)
    · exact fun v _ => hb (measurableSet_singleton v)
  have hnull : μ (b ⁻¹' (P.support : Set _)ᶜ) = 0 := by
    have := (prob_compl_eq_zero_iff (hb hmeasT)).2 hpre
    rwa [Set.preimage_compl]
  ext s hs
  rw [Measure.map_apply hb hs, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  have h1 : μ (b ⁻¹' s) = μ (b ⁻¹' (s ∩ P.support)) := by
    apply le_antisymm
    · calc μ (b ⁻¹' s) ≤ μ (b ⁻¹' (s ∩ P.support) ∪ b ⁻¹' (P.support : Set _)ᶜ) := by
            refine measure_mono fun ω hω => ?_
            by_cases h : b ω ∈ (P.support : Set _)
            · exact Or.inl ⟨hω, h⟩
            · exact Or.inr h
        _ ≤ μ (b ⁻¹' (s ∩ P.support)) + μ (b ⁻¹' (P.support : Set _)ᶜ) := measure_union_le _ _
        _ = μ (b ⁻¹' (s ∩ P.support)) := by rw [hnull, add_zero]
    · exact measure_mono (Set.preimage_mono Set.inter_subset_left)
  rw [h1]
  have h2 : b ⁻¹' (s ∩ P.support) = ⋃ v ∈ P.support.filter (· ∈ s), b ⁻¹' {v} := by
    ext ω; simp [and_comm]
  rw [h2, measure_biUnion_finset]
  · simp_rw [hlaw]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ s <;> simp [hv, Set.indicator]
  · intro v _ w _ hvw
    exact Disjoint.preimage _ (Set.disjoint_singleton.2 hvw)
  · exact fun v _ => hb (measurableSet_singleton v)

lemma integral_comp_eq (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) {b : Ω → (Fin r → ℝ)} (hb : Measurable b)
    (hlaw : ∀ v, μ (b ⁻¹' {v}) = ENNReal.ofReal (P v)) {f : (Fin r → ℝ) → ℝ}
    (hf : Measurable f) :
    ∫ ω, f (b ω) ∂μ = ∑ v ∈ P.support, P v * f v := by
  rw [← integral_map hb.aemeasurable hf.aestronglyMeasurable,
    map_eq_sum_dirac P hP hP1 hb hlaw, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_smul_measure, integral_dirac]
    simp [ENNReal.toReal_ofReal (hP v)]
  · intro v _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma integrable_of_bdd {φ : Ω → ℝ} (hφ : Measurable φ) (C : ℝ) (h : ∀ ω, |φ ω| ≤ C) :
    Integrable φ μ :=
  Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun ω => by simpa using h ω)

lemma integral_sq_avg (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) {R : ℕ} (hR : 1 ≤ R) (a : Fin R → Ω → (Fin r → ℝ))
    (ha : ∀ j, Measurable (a j)) (hlaw : ∀ j v, μ (a j ⁻¹' {v}) = ENNReal.ofReal (P v))
    (hind : Pairwise fun j k ↦ IndepFun (a j) (a k) μ) {g : (Fin r → ℝ) → ℝ}
    (hg : Measurable g) (C : ℝ) (hC : ∀ v, |g v| ≤ C) (hg0 : ∑ v ∈ P.support, P v * g v = 0) :
    ∫ ω, ((R : ℝ)⁻¹ * ∑ j, g (a j ω)) ^ 2 ∂μ =
      (R : ℝ)⁻¹ * ∑ v ∈ P.support, P v * g v ^ 2 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hgm : ∀ j, Measurable fun ω => g (a j ω) := fun j => hg.comp (ha j)
  have hcross : ∀ j l, ∫ ω, g (a j ω) * g (a l ω) ∂μ =
      if j = l then ∑ v ∈ P.support, P v * g v ^ 2 else 0 := by
    intro j l
    by_cases hjl : j = l
    · subst hjl
      simp only [ite_true]
      have := integral_comp_eq P hP hP1 (ha j) (hlaw j) (hg.mul hg)
      simp only [Pi.mul_apply] at this
      simp_rw [sq]
      exact this
    · simp only [hjl, ite_false]
      have hi : IndepFun (fun ω => g (a j ω)) (fun ω => g (a l ω)) μ := (hind hjl).comp hg hg
      rw [IndepFun.integral_fun_mul_eq_mul_integral hi (hgm j).aestronglyMeasurable
        (hgm l).aestronglyMeasurable]
      rw [integral_comp_eq P hP hP1 (ha j) (hlaw j) hg, hg0]; simp
  have hint : ∀ j l, Integrable (fun ω => g (a j ω) * g (a l ω)) μ := fun j l =>
    integrable_of_bdd ((hgm j).mul (hgm l)) (C * C) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))
  have e : ∀ ω, ((R : ℝ)⁻¹ * ∑ j, g (a j ω)) ^ 2 =
      ((R : ℝ)⁻¹) ^ 2 * ∑ j, ∑ l, g (a j ω) * g (a l ω) := by
    intro ω
    rw [mul_pow, sq (∑ j, g (a j ω)), Finset.sum_mul_sum]
  simp_rw [e]
  rw [integral_const_mul,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint j l]
  have : ∀ j ∈ (Finset.univ : Finset (Fin R)), ∫ ω, ∑ l, g (a j ω) * g (a l ω) ∂μ =
      ∑ v ∈ P.support, P v * g v ^ 2 := by
    intro j _
    rw [integral_finsetSum _ fun l _ => hint j l]
    simp_rw [hcross]
    simp
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

open Matrix in
/-- Entry `p` of the rank-one matrix `Ξ v Ξ vᵀ`. -/
def hh (Ξ : (Fin r → ℝ) → (Fin r → ℝ)) (p : Fin r × Fin r) (v : Fin r → ℝ) : ℝ :=
  Ξ v p.1 * Ξ v p.2

/-- The mean of `hh`. -/
noncomputable def mm (P : (Fin r → ℝ) →₀ ℝ) (Ξ : (Fin r → ℝ) → (Fin r → ℝ))
    (p : Fin r × Fin r) : ℝ :=
  ∑ v ∈ P.support, P v * hh Ξ p v

/-- The deviation of the empirical average of `hh` from its mean. -/
noncomputable def DD (P : (Fin r → ℝ) →₀ ℝ) (Ξ : (Fin r → ℝ) → (Fin r → ℝ)) {R : ℕ}
    (a : Fin R → Ω → (Fin r → ℝ)) (p : Fin r × Fin r) (ω : Ω) : ℝ :=
  (R : ℝ)⁻¹ * ∑ j, (hh Ξ p (a j ω) - mm P Ξ p)

open Matrix in
lemma abs_Xi_le {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (hΞ1 : ∀ v, Ξ v ⬝ᵥ Ξ v ≤ 1) (v : Fin r → ℝ)
    (i : Fin r) : |Ξ v i| ≤ 1 := by
  have h1 : Ξ v i * Ξ v i ≤ Ξ v ⬝ᵥ Ξ v :=
    Finset.single_le_sum (f := fun k => Ξ v k * Ξ v k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.2 (h1.trans (hΞ1 v))

open Matrix in
lemma abs_hh_le {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (hΞ1 : ∀ v, Ξ v ⬝ᵥ Ξ v ≤ 1)
    (p : Fin r × Fin r) (v : Fin r → ℝ) : |hh Ξ p v| ≤ 1 := by
  unfold hh
  rw [abs_mul]
  exact (mul_le_mul (abs_Xi_le hΞ1 v _) (abs_Xi_le hΞ1 v _) (abs_nonneg _) zero_le_one).trans
    (by norm_num)

open Matrix in
lemma sum_hh_sq (Ξ : (Fin r → ℝ) → (Fin r → ℝ)) (v : Fin r → ℝ) :
    ∑ p : Fin r × Fin r, hh Ξ p v ^ 2 = (Ξ v ⬝ᵥ Ξ v) ^ 2 := by
  unfold hh dotProduct
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

open Matrix in
lemma sum_w_hh (Ξ : (Fin r → ℝ) → (Fin r → ℝ)) (z v : Fin r → ℝ) :
    ∑ p : Fin r × Fin r, (z p.1 * z p.2) * hh Ξ p v = (Ξ v ⬝ᵥ z) ^ 2 := by
  unfold hh dotProduct
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

lemma measurable_hh {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (hΞ : Measurable Ξ) (p : Fin r × Fin r) :
    Measurable (hh Ξ p) :=
  (((measurable_pi_apply _).comp hΞ).mul ((measurable_pi_apply _).comp hΞ))

lemma mm_abs_le {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) (hΞ1 : ∀ v, Ξ v ⬝ᵥ Ξ v ≤ 1) (p : Fin r × Fin r) :
    |mm P Ξ p| ≤ 1 := by
  unfold mm
  calc |∑ v ∈ P.support, P v * hh Ξ p v| ≤ ∑ v ∈ P.support, |P v * hh Ξ p v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ P.support, P v := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (hP v)]
        exact mul_le_of_le_one_right (hP v) (abs_hh_le hΞ1 p v)
    _ = 1 := hP1

omit [MeasurableSpace Ω] in
lemma abs_DD_le {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) (hΞ1 : ∀ v, Ξ v ⬝ᵥ Ξ v ≤ 1) {R : ℕ} (hR : 1 ≤ R)
    (a : Fin R → Ω → (Fin r → ℝ)) (p : Fin r × Fin r) (ω : Ω) :
    |DD P Ξ a p ω| ≤ 2 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  unfold DD
  rw [abs_mul, abs_of_pos (inv_pos.2 hRpos)]
  have : |∑ j, (hh Ξ p (a j ω) - mm P Ξ p)| ≤ ∑ _j : Fin R, (2 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      refine (abs_sub _ _).trans ?_
      linarith [abs_hh_le hΞ1 p (a j ω), mm_abs_le P hP hP1 hΞ1 p])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  calc (R : ℝ)⁻¹ * |∑ j, (hh Ξ p (a j ω) - mm P Ξ p)| ≤ (R : ℝ)⁻¹ * (R * 2) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hRpos.le)
    _ = 2 := by field_simp

lemma integral_DD_sq_le {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (hΞ : Measurable Ξ)
    (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) (hΞ1 : ∀ v, Ξ v ⬝ᵥ Ξ v ≤ 1) {R : ℕ} (hR : 1 ≤ R)
    (a : Fin R → Ω → (Fin r → ℝ))
    (ha : ∀ j, Measurable (a j)) (hlaw : ∀ j v, μ (a j ⁻¹' {v}) = ENNReal.ofReal (P v))
    (hind : Pairwise fun j k ↦ IndepFun (a j) (a k) μ) (p : Fin r × Fin r) :
    ∫ ω, DD P Ξ a p ω ^ 2 ∂μ ≤ (R : ℝ)⁻¹ * ∑ v ∈ P.support, P v * hh Ξ p v ^ 2 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hsum1 : ∑ v ∈ P.support, P v = 1 := hP1
  set m := mm P Ξ p with hm
  have hg0 : ∑ v ∈ P.support, P v * (hh Ξ p v - m) = 0 := by
    have : ∀ v ∈ P.support, P v * (hh Ξ p v - m) = P v * hh Ξ p v - m * P v := fun v _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]
    simp [hm, mm]
  have := integral_sq_avg P hP hP1 hR a ha hlaw hind (g := fun v => hh Ξ p v - m)
    ((measurable_hh hΞ p).sub measurable_const) (1 + |m|)
    (fun v => (abs_sub _ _).trans (by linarith [abs_hh_le hΞ1 p v])) hg0
  beta_reduce at this
  have e : ∀ ω, DD P Ξ a p ω = (R : ℝ)⁻¹ * ∑ j, (hh Ξ p (a j ω) - m) := fun ω => rfl
  simp_rw [e]
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hRpos.le)
  have : ∀ v ∈ P.support, P v * (hh Ξ p v - m) ^ 2 =
      P v * hh Ξ p v ^ 2 - 2 * m * (P v * hh Ξ p v) + m ^ 2 * P v := fun v _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum1]
  have hm' : ∑ v ∈ P.support, P v * hh Ξ p v = m := rfl
  rw [hm']
  nlinarith [sq_nonneg m]

/-- The squared Frobenius distance between the empirical and the true second-moment matrix. -/
noncomputable def FF (P : (Fin r → ℝ) →₀ ℝ) (Ξ : (Fin r → ℝ) → (Fin r → ℝ)) {R : ℕ}
    (a : Fin R → Ω → (Fin r → ℝ)) (ω : Ω) : ℝ :=
  ∑ p : Fin r × Fin r, DD P Ξ a p ω ^ 2

lemma measurable_DD {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (hΞ : Measurable Ξ)
    (P : (Fin r → ℝ) →₀ ℝ) {R : ℕ} (a : Fin R → Ω → (Fin r → ℝ)) (ha : ∀ j, Measurable (a j))
    (p : Fin r × Fin r) : Measurable (DD P Ξ a p) :=
  (Finset.measurable_sum _ fun j _ =>
    ((measurable_hh hΞ p).comp (ha j)).sub_const _).const_mul _

lemma integrable_FF {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (hΞ : Measurable Ξ)
    (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) (hΞ1 : ∀ v, Ξ v ⬝ᵥ Ξ v ≤ 1) {R : ℕ} (hR : 1 ≤ R)
    (a : Fin R → Ω → (Fin r → ℝ)) (ha : ∀ j, Measurable (a j)) :
    Integrable (FF P Ξ a) μ := by
  unfold FF
  refine integrable_finsetSum _ fun p _ => integrable_of_bdd
    ((measurable_DD hΞ P a ha p).pow_const 2) 4 fun ω => ?_
  rw [abs_pow]
  nlinarith [abs_DD_le P hP hP1 hΞ1 hR a p ω, abs_nonneg (DD P Ξ a p ω)]

lemma integral_FF_le {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (hΞ : Measurable Ξ)
    (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) (hΞ1 : ∀ v, Ξ v ⬝ᵥ Ξ v ≤ 1) {R : ℕ} (hR : 1 ≤ R)
    (a : Fin R → Ω → (Fin r → ℝ))
    (ha : ∀ j, Measurable (a j)) (hlaw : ∀ j v, μ (a j ⁻¹' {v}) = ENNReal.ofReal (P v))
    (hind : Pairwise fun j k ↦ IndepFun (a j) (a k) μ) :
    ∫ ω, FF P Ξ a ω ∂μ ≤ (R : ℝ)⁻¹ := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hsum1 : ∑ v ∈ P.support, P v = 1 := hP1
  unfold FF
  rw [integral_finsetSum _ fun p _ => integrable_of_bdd
    ((measurable_DD hΞ P a ha p).pow_const 2) 4 fun ω => by
      rw [abs_pow]
      nlinarith [abs_DD_le P hP hP1 hΞ1 hR a p ω, abs_nonneg (DD P Ξ a p ω)]]
  calc ∑ p : Fin r × Fin r, ∫ ω, DD P Ξ a p ω ^ 2 ∂μ
      ≤ ∑ p : Fin r × Fin r, (R : ℝ)⁻¹ * ∑ v ∈ P.support, P v * hh Ξ p v ^ 2 :=
        Finset.sum_le_sum fun p _ => integral_DD_sq_le hΞ P hP hP1 hΞ1 hR a ha hlaw hind p
    _ = (R : ℝ)⁻¹ * ∑ v ∈ P.support, P v * (Ξ v ⬝ᵥ Ξ v) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.mul_sum, sum_hh_sq]
    _ ≤ (R : ℝ)⁻¹ * ∑ v ∈ P.support, P v * 1 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (inv_nonneg.2 hRpos.le)
        refine mul_le_mul_of_nonneg_left ?_ (hP v)
        exact pow_le_one₀ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (hΞ1 v)
    _ = (R : ℝ)⁻¹ := by simp [hsum1]

omit [MeasurableSpace Ω] in
lemma FF_ge {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (P : (Fin r → ℝ) →₀ ℝ)
    {c : ℝ} (hc : 0 < c)
    (hframe : ∀ z : Fin r → ℝ, c * (z ⬝ᵥ z) ≤ ∑ v ∈ P.support, P v * (Ξ v ⬝ᵥ z) ^ 2)
    {R : ℕ} (hR : 1 ≤ R) (a : Fin R → Ω → (Fin r → ℝ)) {ω : Ω} {z : Fin r → ℝ} (hz : z ≠ 0)
    (hzero : ∀ j, Ξ (a j ω) ⬝ᵥ z = 0) : c ^ 2 ≤ FF P Ξ a ω := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set Q := ∑ v ∈ P.support, P v * (Ξ v ⬝ᵥ z) ^ 2 with hQ
  set w : Fin r × Fin r → ℝ := fun p => z p.1 * z p.2 with hw
  have hwm : ∑ p, w p * mm P Ξ p = Q := by
    unfold mm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : ∀ p : Fin r × Fin r, w p * (P v * hh Ξ p v) = P v * (w p * hh Ξ p v) :=
      fun p => by ring
    rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, hw, sum_w_hh]
  have hsumD : ∑ p, w p * DD P Ξ a p ω = -Q := by
    unfold DD
    have : ∀ p, w p * ((R : ℝ)⁻¹ * ∑ j, (hh Ξ p (a j ω) - mm P Ξ p)) =
        (R : ℝ)⁻¹ * ∑ j, (w p * hh Ξ p (a j ω) - w p * mm P Ξ p) := fun p => by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∀ j : Fin R, ∑ p, (w p * hh Ξ p (a j ω) - w p * mm P Ξ p) = -Q := by
      intro j
      rw [Finset.sum_sub_distrib, hwm, hw, sum_w_hh, hzero j]
      simp
    simp_rw [h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hzz : 0 < z ⬝ᵥ z := LogDet.self_dot_pos hz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun p => DD P Ξ a p ω)
  rw [hsumD] at hcs
  have hw2 : ∑ p, w p ^ 2 = (z ⬝ᵥ z) ^ 2 := by
    have := sum_hh_sq (fun _ : Fin r → ℝ => z) 0
    simpa [hh, hw, mul_pow] using this
  rw [hw2] at hcs
  have hQ0 : c * (z ⬝ᵥ z) ≤ Q := hframe z
  have h1 : (c * (z ⬝ᵥ z)) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hQ0 2
  have h3 : (z ⬝ᵥ z) ^ 2 * c ^ 2 ≤ (z ⬝ᵥ z) ^ 2 * FF P Ξ a ω := by
    unfold FF
    nlinarith [h1, hcs]
  exact le_of_mul_le_mul_left h3 (by positivity)

lemma prob_failure_le {Ξ : (Fin r → ℝ) → (Fin r → ℝ)} (hΞ : Measurable Ξ)
    (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) (hΞ1 : ∀ v, Ξ v ⬝ᵥ Ξ v ≤ 1) {c : ℝ} (hc : 0 < c)
    (hframe : ∀ z : Fin r → ℝ, c * (z ⬝ᵥ z) ≤ ∑ v ∈ P.support, P v * (Ξ v ⬝ᵥ z) ^ 2)
    {R : ℕ} (hR : 1 ≤ R) (a : Fin R → Ω → (Fin r → ℝ))
    (ha : ∀ j, Measurable (a j)) (hlaw : ∀ j v, μ (a j ⁻¹' {v}) = ENNReal.ofReal (P v))
    (hind : Pairwise fun j k ↦ IndepFun (a j) (a k) μ) :
    μ {ω | ∃ z : Fin r → ℝ, z ≠ 0 ∧ ∀ j, Ξ (a j ω) ⬝ᵥ z = 0} ≤
      ENNReal.ofReal (1 / (R * c ^ 2)) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hint := integrable_FF (μ := μ) hΞ P hP hP1 hΞ1 hR a ha
  have hle := integral_FF_le hΞ P hP hP1 hΞ1 hR a ha hlaw hind
  have hnn : 0 ≤ᵐ[μ] FF P Ξ a := ae_of_all _ fun ω => Finset.sum_nonneg fun p _ => sq_nonneg _
  have hmk := mul_meas_ge_le_integral_of_nonneg hnn hint (c ^ 2)
  have hsub : {ω | ∃ z : Fin r → ℝ, z ≠ 0 ∧ ∀ j, Ξ (a j ω) ⬝ᵥ z = 0} ⊆
      {ω | c ^ 2 ≤ FF P Ξ a ω} := by
    rintro ω ⟨z, hz, hzero⟩
    exact FF_ge P hc hframe hR a hz hzero
  calc μ {ω | ∃ z : Fin r → ℝ, z ≠ 0 ∧ ∀ j, Ξ (a j ω) ⬝ᵥ z = 0}
      ≤ μ {ω | c ^ 2 ≤ FF P Ξ a ω} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | c ^ 2 ≤ FF P Ξ a ω}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (1 / (R * c ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : c ^ 2 * μ.real {ω | c ^ 2 ≤ FF P Ξ a ω} ≤ (R : ℝ)⁻¹ := hmk.trans hle
        have hc2 : 0 < c ^ 2 := by positivity
        rw [le_div_iff₀ (by positivity)]
        have h3 := mul_le_mul_of_nonneg_left h2 hRpos.le
        rw [mul_inv_cancel₀ hRpos.ne'] at h3
        nlinarith [h3]

lemma measurable_Xf {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) : Measurable (Xf S) := by
  classical
  have h1 : Continuous fun v : Fin r → ℝ => S *ᵥ v := continuous_const.matrix_mulVec continuous_id
  have h2 : Continuous fun v : Fin r → ℝ => (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := h1.dotProduct h1
  unfold Xf
  refine Measurable.ite (measurableSet_singleton (0 : Fin r → ℝ)) measurable_const ?_
  exact ((Real.continuous_sqrt.comp h2).measurable.inv).smul h1.measurable

lemma Xf_dotProduct_eq_zero {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (z v : Fin r → ℝ)
    (h : (Sᵀ *ᵥ z) ⬝ᵥ v = 0) : Xf S v ⬝ᵥ z = 0 := by
  unfold Xf
  split_ifs with hv
  · simp
  · rw [smul_dotProduct, smul_eq_mul]
    have : (S *ᵥ v) ⬝ᵥ z = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact h
    rw [this, mul_zero]

lemma exists_orth {r R : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (hS : IsUnit S.det)
    (b : Fin R → Fin r → ℝ) (hb : Submodule.span ℝ (Set.range b) ≠ ⊤) :
    ∃ z : Fin r → ℝ, z ≠ 0 ∧ ∀ j, Xf S (b j) ⬝ᵥ z = 0 := by
  have hlt : Submodule.span ℝ (Set.range b) < ⊤ := lt_top_iff_ne_top.2 hb
  obtain ⟨f, hf0, hfker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  set z' : Fin r → ℝ := fun i => f (Pi.single i 1) with hz'
  have hfz : ∀ x, f x = x ⬝ᵥ z' := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp only [smul_eq_mul, dotProduct, hz']
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ext j; simp [Pi.single_apply, eq_comm]
  have hz'0 : z' ≠ 0 := by
    intro h
    apply hf0
    ext x
    simp [hfz, h]
  have hdetT : IsUnit Sᵀ.det := by rwa [Matrix.det_transpose]
  refine ⟨(Sᵀ)⁻¹ *ᵥ z', ?_, fun j => ?_⟩
  · intro h
    apply hz'0
    have : Sᵀ *ᵥ ((Sᵀ)⁻¹ *ᵥ z') = z' := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
    rw [← this, h, Matrix.mulVec_zero]
  · refine Xf_dotProduct_eq_zero S _ _ ?_
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec, dotProduct_comm,
      ← hfz]
    exact hfker (Submodule.subset_span ⟨j, rfl⟩)

end prob

end Sample

open Classical in
/-- Lemma `sample`. -/
theorem sample_spanning {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    (hP1 : P.sum (fun _ p ↦ p) = 1) {κ : ℝ} (hκ : 0 < κ)
    (hspan : ∀ W : Submodule ℝ (Fin r → ℝ), W ≠ ⊤ →
      κ ≤ ∑ v ∈ P.support, if v ∈ W then 0 else P v)
    {R : ℕ} (hR : 1 ≤ R) (a : Fin R → Ω → (Fin r → ℝ)) (ha : ∀ j, Measurable (a j))
    (hlaw : ∀ j v, μ (a j ⁻¹' {v}) = ENNReal.ofReal (P v))
    (hind : Pairwise fun j k ↦ IndepFun (a j) (a k) μ) :
    μ {ω | Submodule.span ℝ (Set.range fun j ↦ a j ω) ≠ ⊤} ≤
      ENNReal.ofReal (4 * r ^ 2 / (R * κ ^ 2)) := by
  obtain ⟨S, hS, hframe⟩ := Sample.exists_frame P hP hκ hspan
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : 0 < κ / (2 * r) := by positivity
  have hsub : {ω | Submodule.span ℝ (Set.range fun j ↦ a j ω) ≠ ⊤} ⊆
      {ω | ∃ z : Fin r → ℝ, z ≠ 0 ∧ ∀ j, dotProduct (Sample.Xf S (a j ω)) z = 0} :=
    fun ω hω => Sample.exists_orth S hS (fun j => a j ω) hω
  have hΞ1 := Sample.Xf_dot_self_le S
  calc μ {ω | Submodule.span ℝ (Set.range fun j ↦ a j ω) ≠ ⊤}
      ≤ μ {ω | ∃ z : Fin r → ℝ, z ≠ 0 ∧ ∀ j, dotProduct (Sample.Xf S (a j ω)) z = 0} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (1 / (R * (κ / (2 * r)) ^ 2)) :=
        Sample.prob_failure_le (Sample.measurable_Xf S) P hP hP1 hΞ1 hc hframe hR a ha hlaw hind
    _ = ENNReal.ofReal (4 * r ^ 2 / (R * κ ^ 2)) := by
        congr 1
        have : (R : ℝ) ≠ 0 := by positivity
        field_simp
        norm_num

end MultilinearJumps

end
