module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Sequences

/-! # The log-det minimizer and its first-order condition

For a finitely supported nonnegative weight `P` on `ℝ^r` that charges every proper subspace's
complement with mass at least `κ`, the function
`M ↦ Σ_{v ≠ 0} P(v) log (vᵀMv) - (κ / 2r) log det M` attains its minimum on `{M ≥ I}`, and at a
minimizer `Σ_{v ≠ 0} P(v) vvᵀ/(vᵀMv) ≥ (κ / 2r) M⁻¹` (graph node `sample#minimizer`). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
open Matrix

namespace MultilinearJumps

namespace LogDet

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

local instance (r : ℕ) : FirstCountableTopology (Mat r) :=
  inferInstanceAs (FirstCountableTopology (Fin r → Fin r → ℝ))

def psdSet (r : ℕ) : Set (Mat r) := {N | Nᵀ = N ∧ ∀ x, 0 ≤ x ⬝ᵥ (N *ᵥ x)}

lemma mem_psdSet {r : ℕ} {N : Mat r} : N ∈ psdSet r ↔ N.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp [psdSet, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma continuous_quad {r : ℕ} (x : Fin r → ℝ) : Continuous fun N : Mat r => x ⬝ᵥ (N *ᵥ x) :=
  continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

lemma isClosed_psdSet (r : ℕ) : IsClosed (psdSet r) := by
  have h1 : IsClosed {N : Mat r | Nᵀ = N} :=
    isClosed_eq continuous_id.matrix_transpose continuous_id
  have h2 : IsClosed {N : Mat r | ∀ x, 0 ≤ x ⬝ᵥ (N *ᵥ x)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_quad x)
  exact h1.inter h2

lemma psd_entry_bound {r : ℕ} {N : Mat r} (hN : N ∈ psdSet r) (i j : Fin r) :
    |N i j| ≤ N.trace := by
  have hPSD := mem_psdSet.1 hN
  have hdiag : ∀ k, 0 ≤ N k k ∧ N k k ≤ N.trace := fun k =>
    ⟨hPSD.diag_nonneg, Finset.single_le_sum (f := fun k => N k k)
      (fun k _ => hPSD.diag_nonneg) (Finset.mem_univ k)⟩
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hdiag i).1]; exact (hdiag i).2
  have hsym : ∀ a b, N a b = N b a := fun a b => by
    have := congrFun (congrFun hN.1 a) b
    simpa [Matrix.transpose_apply] using this.symm
  have key : ∀ s : ℝ, 0 ≤ N i i + s * N i j + s * N j i + s ^ 2 * N j j := by
    intro s
    have := hPSD.dotProduct_mulVec_nonneg (Pi.single i 1 + s • Pi.single j 1)
    simp only [star_trivial] at this
    simp [dotProduct_add, Matrix.mulVec_add, add_dotProduct, Matrix.mulVec_smul,
      smul_dotProduct, single_dotProduct,       ] at this
    nlinarith [this]
  have k1 := key 1
  have k2 := key (-1)
  rw [hsym j i] at k1 k2
  have := (hdiag i).2
  have := (hdiag j).2
  rw [abs_le]; constructor <;> nlinarith

lemma isCompact_psd_trace_le (r : ℕ) (R : ℝ) :
    IsCompact {N : Mat r | N ∈ psdSet r ∧ N.trace ≤ R} := by
  have hc : IsCompact (Set.pi Set.univ fun i : Fin r => Set.pi Set.univ fun j : Fin r =>
      Set.Icc (-R) R : Set (Mat r)) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
  refine hc.of_isClosed_subset ((isClosed_psdSet r).inter
    (isClosed_le continuous_id.matrix_trace continuous_const)) ?_
  rintro N ⟨hN, hR⟩ i - j -
  have := psd_entry_bound hN i j
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

open Classical in
/-- Mass of the support vectors on which the quadratic form of `N` is at least `δ |v|²`. -/
noncomputable def mass {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) (δ : ℝ) (N : Mat r) : ℝ :=
  ∑ v ∈ P.support, if v ≠ 0 ∧ δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v) then P v else 0

open Classical in
lemma exists_delta {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v) {κ : ℝ}
    (hspan : ∀ W : Submodule ℝ (Fin r → ℝ), W ≠ ⊤ →
      κ ≤ ∑ v ∈ P.support, if v ∈ W then 0 else P v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : Mat r, N ∈ psdSet r → N.trace = 1 → κ ≤ mass P δ N := by
  by_contra h
  push Not at h
  choose N hN using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hK := isCompact_psd_trace_le r 1
  obtain ⟨N0, hN0, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := N) (fun n => ⟨(hN n).1, (hN n).2.1.le⟩)
  have htr : N0.trace = 1 := by
    have h1 : Tendsto (fun n => (N (φ n)).trace) atTop (nhds N0.trace) :=
      (continuous_id.matrix_trace.tendsto N0).comp hlim
    have h2 : Tendsto (fun n => (N (φ n)).trace) atTop (nhds 1) := by
      simp only [(hN _).2.1]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  let W : Submodule ℝ (Fin r → ℝ) := LinearMap.ker (Matrix.mulVecLin N0)
  have hW : ∀ v, v ∈ W ↔ N0 *ᵥ v = 0 := fun v => by simp [W]
  have hWtop : W ≠ ⊤ := by
    intro htop
    have h0 : N0 = 0 := by
      ext i j
      have := (hW (Pi.single j 1)).1 (by rw [htop]; trivial)
      have := congrFun this i
      simpa [Matrix.mulVec_single_one] using this
    rw [h0] at htr
    simp at htr
  have hsp := hspan W hWtop
  have hδ : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hev : ∀ᶠ n in atTop, ∀ v ∈ P.support, v ∉ W →
      1 / (((φ n : ℕ) : ℝ) + 1) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N (φ n) *ᵥ v) := by
    rw [Filter.eventually_all_finset]
    intro v _
    by_cases hv : v ∈ W
    · exact Filter.Eventually.of_forall fun n h => absurd hv h
    · have hq : 0 < v ⬝ᵥ (N0 *ᵥ v) := by
        have hps := mem_psdSet.1 hN0.1
        have h1 := hps.dotProduct_mulVec_nonneg v
        simp only [star_trivial] at h1
        refine lt_of_le_of_ne h1 fun h2 => hv ?_
        rw [hW]
        have := hps.dotProduct_mulVec_zero_iff (x := v)
        simp only [star_trivial] at this
        exact this.1 h2.symm
      have hq' : Tendsto (fun n => v ⬝ᵥ (N (φ n) *ᵥ v)) atTop (nhds (v ⬝ᵥ (N0 *ᵥ v))) :=
        ((continuous_quad v).tendsto N0).comp hlim
      have h0 : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1) * (v ⬝ᵥ v)) atTop (nhds 0) := by
        simpa using hδ.mul_const (v ⬝ᵥ v)
      filter_upwards [h0.eventually_lt hq'  hq] with n hn using fun _ => hn.le
  obtain ⟨n, hn⟩ := hev.exists
  have hlt := (hN (φ n)).2.2
  have hle : (∑ v ∈ P.support, if v ∈ W then 0 else P v) ≤
      mass P (1 / (((φ n : ℕ) : ℝ) + 1)) (N (φ n)) := by
    unfold mass
    refine Finset.sum_le_sum fun v hv => ?_
    by_cases hvW : v ∈ W
    · simp only [hvW, ↓reduceIte]; split_ifs <;> simp [hP]
    · have hcond : v ≠ 0 ∧ 1 / (((φ n : ℕ) : ℝ) + 1) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N (φ n) *ᵥ v) :=
        ⟨by rintro rfl; exact hvW (Submodule.zero_mem _), hn v hv hvW⟩
      simp only [hvW, ↓reduceIte]
      split_ifs
      exact le_rfl
  linarith


/-- Feasible matrices: `M - 1` is positive semidefinite. -/
def feasible (r : ℕ) : Set (Mat r) := {M | M - 1 ∈ psdSet r}

lemma feasible_posDef {r : ℕ} {M : Mat r} (hM : M ∈ feasible r) : M.PosDef := by
  have h1 := mem_psdSet.1 hM
  have := (Matrix.PosDef.one (n := Fin r) (R := ℝ)).add_posSemidef h1
  simpa using this

lemma feasible_quad {r : ℕ} {M : Mat r} (hM : M ∈ feasible r) (x : Fin r → ℝ) :
    x ⬝ᵥ x ≤ x ⬝ᵥ (M *ᵥ x) := by
  have := hM.2 x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at this
  linarith

lemma feasible_mem_psdSet {r : ℕ} {M : Mat r} (hM : M ∈ feasible r) : M ∈ psdSet r :=
  mem_psdSet.2 (feasible_posDef hM).posSemidef

lemma feasible_det_pos {r : ℕ} {M : Mat r} (hM : M ∈ feasible r) : 0 < M.det :=
  (feasible_posDef hM).det_pos

lemma quad_pos {r : ℕ} {M : Mat r} (hM : M ∈ feasible r) {v : Fin r → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (M *ᵥ v) := by
  simpa using (feasible_posDef hM).dotProduct_mulVec_pos hv

lemma self_dot_pos {r : ℕ} {v : Fin r → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.1 hv))

open Classical in
/-- The objective `Σ_{v≠0} P(v) log(vᵀMv) - (κ/2r) log det M`. -/
noncomputable def obj {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) (κ : ℝ) (M : Mat r) : ℝ :=
  ∑ v ∈ P.support, (if v = 0 then 0 else P v * Real.log (v ⬝ᵥ (M *ᵥ v))) -
    κ / (2 * r) * Real.log M.det

open Classical in
/-- The constant part `Σ_{v≠0} P(v) log |v|²`. -/
noncomputable def const0 {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) : ℝ :=
  ∑ v ∈ P.support, (if v = 0 then 0 else P v * Real.log (v ⬝ᵥ v))

lemma continuousOn_obj {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) (κ : ℝ) :
    ContinuousOn (obj P κ) (feasible r) := by
  classical
  unfold obj
  refine ContinuousOn.sub (continuousOn_finsetSum _ fun v _ => ?_)
    (continuousOn_const.mul ?_)
  · by_cases hv : v = 0
    · simp only [hv, ↓reduceIte]; exact continuousOn_const
    · simp only [hv, ↓reduceIte]
      exact continuousOn_const.mul (ContinuousOn.log (continuous_quad v).continuousOn
        fun M hM => (quad_pos hM hv).ne')
  · exact ContinuousOn.log continuous_id.matrix_det.continuousOn
      fun M hM => (feasible_det_pos hM).ne'

lemma det_le_trace_pow {r : ℕ} {M : Mat r} (hM : M.PosSemidef) : M.det ≤ M.trace ^ r := by
  classical
  have hH := hM.isHermitian
  have e1 : M.det = ∏ i, hH.eigenvalues i := by simpa using hH.det_eq_prod_eigenvalues
  have e2 : M.trace = ∑ i, hH.eigenvalues i := by simpa using hH.trace_eq_sum_eigenvalues
  rw [e1]
  calc ∏ i, hH.eigenvalues i ≤ ∏ _i : Fin r, M.trace :=
        Finset.prod_le_prod₀ (fun i _ => hM.eigenvalues_nonneg i) (fun i _ => by
          rw [e2]
          exact Finset.single_le_sum (f := hH.eigenvalues)
            (fun j _ => hM.eigenvalues_nonneg j) (Finset.mem_univ i))
    _ = M.trace ^ r := by simp

open Classical in
lemma obj_lower {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v) {κ : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ)
    (hmass : ∀ N : Mat r, N ∈ psdSet r → N.trace = 1 → κ ≤ mass P δ N)
    {M : Mat r} (hM : M ∈ feasible r) (hT : 1 ≤ M.trace * δ) :
    const0 P + κ * Real.log δ + κ / 2 * Real.log M.trace ≤ obj P κ M := by
  set T := M.trace with hTdef
  have hT0 : 0 < T := by
    by_contra h
    push Not at h
    nlinarith
  have hPSD : M.PosSemidef := (feasible_posDef hM).posSemidef
  have hNpsd : (T⁻¹ • M) ∈ psdSet r := mem_psdSet.2 (hPSD.smul (inv_nonneg.2 hT0.le))
  have hNtr : (T⁻¹ • M).trace = 1 := by
    rw [Matrix.trace_smul, smul_eq_mul, ← hTdef, inv_mul_cancel₀ hT0.ne']
  have hm := hmass _ hNpsd hNtr
  have hlogTδ : 0 ≤ Real.log (T * δ) := Real.log_nonneg hT
  have hpt : ∀ v ∈ P.support,
      (if v = 0 then 0 else P v * Real.log (v ⬝ᵥ v)) +
        Real.log (T * δ) * (if v ≠ 0 ∧ δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((T⁻¹ • M) *ᵥ v) then P v else 0)
      ≤ (if v = 0 then 0 else P v * Real.log (v ⬝ᵥ (M *ᵥ v))) := by
    intro v _
    by_cases hv : v = 0
    · simp [hv]
    have hvv := self_dot_pos hv
    have hq := feasible_quad hM v
    have hqpos := quad_pos hM hv
    by_cases hc : δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((T⁻¹ • M) *ᵥ v)
    · simp only [ne_eq, hv, not_false_eq_true, true_and, hc, ↓reduceIte]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hc
      have h1 : T * δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
        have := mul_le_mul_of_nonneg_left hc hT0.le
        rw [← mul_assoc, mul_inv_cancel_left₀ hT0.ne'] at this
        linarith
      have h2 : Real.log (T * δ) + Real.log (v ⬝ᵥ v) ≤ Real.log (v ⬝ᵥ (M *ᵥ v)) := by
        rw [← Real.log_mul (by positivity) hvv.ne']
        exact Real.log_le_log (by positivity) h1
      have := mul_le_mul_of_nonneg_left h2 (hP v)
      nlinarith [this]
    · simp only [ne_eq, hv, not_false_eq_true, true_and, hc, ↓reduceIte]
      have := mul_le_mul_of_nonneg_left (Real.log_le_log hvv hq) (hP v)
      simpa using this
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmass' : ∑ v ∈ P.support,
      (if v ≠ 0 ∧ δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((T⁻¹ • M) *ᵥ v) then P v else 0) =
      mass P δ (T⁻¹ • M) := rfl
  rw [hmass'] at hsum
  have hdet : Real.log M.det ≤ r * Real.log T := by
    rw [← Real.log_pow]
    exact Real.log_le_log (feasible_det_pos hM) (det_le_trace_pow hPSD)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have h3 : κ / (2 * r) * Real.log M.det ≤ κ / (2 * r) * (r * Real.log T) :=
    mul_le_mul_of_nonneg_left hdet (by positivity)
  have h4 : κ / (2 * r) * (r * Real.log T) = κ / 2 * Real.log T := by
    field_simp
  have h5 : Real.log (T * δ) * κ ≤ Real.log (T * δ) * mass P δ (T⁻¹ • M) :=
    mul_le_mul_of_nonneg_left hm hlogTδ
  have h6 : Real.log (T * δ) = Real.log T + Real.log δ := Real.log_mul hT0.ne' hδ.ne'
  unfold obj const0
  rw [h6] at h5
  nlinarith [h3, h4, h5, hsum]

lemma one_mem_feasible (r : ℕ) : (1 : Mat r) ∈ feasible r := by
  refine ⟨by simp, fun x => by simp⟩

open Classical in
lemma exists_min {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v) {κ : ℝ} (hκ : 0 < κ)
    (hr : 0 < r)
    (hspan : ∀ W : Submodule ℝ (Fin r → ℝ), W ≠ ⊤ →
      κ ≤ ∑ v ∈ P.support, if v ∈ W then 0 else P v) :
    ∃ M ∈ feasible r, ∀ M' ∈ feasible r, obj P κ M ≤ obj P κ M' := by
  obtain ⟨δ, hδ, hmass⟩ := exists_delta P hP hspan
  set B := obj P κ 1 with hB
  set x₀ : ℝ := 2 * (B - const0 P - κ * Real.log δ) / κ + 1 with hx₀
  set R : ℝ := max (max (1 / δ) (Real.exp x₀)) r with hR
  let S : Set (Mat r) := feasible r ∩ {M | M.trace ≤ R}
  have hclosed : IsClosed S :=
    ((isClosed_psdSet r).preimage (continuous_id.sub continuous_const)).inter
      (isClosed_le continuous_id.matrix_trace continuous_const)
  have hcomp : IsCompact S :=
    (isCompact_psd_trace_le r R).of_isClosed_subset hclosed
      (fun M hM => ⟨feasible_mem_psdSet hM.1, hM.2⟩)
  have hne : S.Nonempty := ⟨1, one_mem_feasible r, by simp [hR]⟩
  obtain ⟨M, hMS, hmin⟩ := hcomp.exists_isMinOn hne
    ((continuousOn_obj P κ).mono Set.inter_subset_left)
  refine ⟨M, hMS.1, fun M' hM' => ?_⟩
  by_cases h : M'.trace ≤ R
  · exact isMinOn_iff.1 hmin M' ⟨hM', h⟩
  · push Not at h
    have hMB : obj P κ M ≤ B := isMinOn_iff.1 hmin 1 ⟨one_mem_feasible r, by simp [hR]⟩
    have h1 : 1 / δ ≤ M'.trace := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h.le
    have h1' : 1 ≤ M'.trace * δ := by
      have := mul_le_mul_of_nonneg_right h1 hδ.le
      rwa [one_div, inv_mul_cancel₀ hδ.ne'] at this
    have h2 : Real.exp x₀ ≤ M'.trace :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h.le
    have h3 : x₀ ≤ Real.log M'.trace := by
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    have hlow := obj_lower P hP hκ hr hδ hmass hM' h1'
    have h4 : κ / 2 * x₀ ≤ κ / 2 * Real.log M'.trace :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : κ / 2 * x₀ = B - const0 P - κ * Real.log δ + κ / 2 := by
      rw [hx₀]; field_simp
    linarith


lemma quad_vecMulVec {r : ℕ} (z x : Fin r → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec z z *ᵥ x) = (z ⬝ᵥ x) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x z, sq]

lemma det_rank_one {r : ℕ} {M : Mat r} (hM : IsUnit M.det) (z : Fin r → ℝ) (t : ℝ) :
    (M + t • Matrix.vecMulVec z z).det = M.det * (1 + t * (z ⬝ᵥ (M⁻¹ *ᵥ z))) := by
  have h : t • Matrix.vecMulVec z z =
      Matrix.replicateCol (Fin 1) (t • z) * Matrix.replicateRow (Fin 1) z := by
    ext i j; simp [Matrix.vecMulVec, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow]
    ring
  rw [h, Matrix.det_add_mul _ _ hM]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.det_unique (n := Fin 1)]
  simp [Matrix.mulVec_smul]

open Classical in
lemma foc {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v) {κ : ℝ} (hκ : 0 < κ)
    {M : Mat r} (hM : M ∈ feasible r)
    (hmin : ∀ M' ∈ feasible r, obj P κ M ≤ obj P κ M') (z : Fin r → ℝ) :
    κ / (2 * r) * (z ⬝ᵥ (M⁻¹ *ᵥ z)) ≤
      ∑ v ∈ P.support, (if v = 0 then 0 else P v / (v ⬝ᵥ (M *ᵥ v))) * (v ⬝ᵥ z) ^ 2 := by
  set c := z ⬝ᵥ (M⁻¹ *ᵥ z) with hc
  set c₁ := κ / (2 * (r : ℝ)) with hc₁
  set A := ∑ v ∈ P.support, (if v = 0 then 0 else P v / (v ⬝ᵥ (M *ᵥ v))) * (v ⬝ᵥ z) ^ 2 with hA
  have hc0 : 0 ≤ c := by
    simpa using (feasible_posDef hM).inv.posSemidef.dotProduct_mulVec_nonneg z
  have hc₁0 : 0 ≤ c₁ := by positivity
  have key : ∀ t : ℝ, 0 < t → c₁ * (c / (1 + t * c)) ≤ A := by
    intro t ht
    have hMt : M + t • Matrix.vecMulVec z z ∈ feasible r := by
      change M + t • Matrix.vecMulVec z z - 1 ∈ psdSet r
      have hpsd : M - 1 ∈ psdSet r := hM
      refine ⟨?_, fun x => ?_⟩
      · have := hpsd.1
        rw [add_sub_right_comm, Matrix.transpose_add, this, Matrix.transpose_smul,
          Matrix.transpose_vecMulVec]
      · have := hpsd.2 x
        rw [add_sub_right_comm, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
          dotProduct_smul, quad_vecMulVec, smul_eq_mul]
        have := mul_nonneg ht.le (sq_nonneg (z ⬝ᵥ x))
        linarith
    have hq : ∀ v, v ⬝ᵥ ((M + t • Matrix.vecMulVec z z) *ᵥ v) =
        v ⬝ᵥ (M *ᵥ v) + t * (z ⬝ᵥ v) ^ 2 := by
      intro v
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        quad_vecMulVec, smul_eq_mul]
    have hdet := det_rank_one (isUnit_iff_ne_zero.2 (feasible_det_pos hM).ne') z t
    have h1tc : 0 < 1 + t * c := by positivity
    have hle := hmin _ hMt
    unfold obj at hle
    simp only [hq, hdet] at hle
    rw [Real.log_mul (feasible_det_pos hM).ne' h1tc.ne'] at hle
    have hpt : ∀ v ∈ P.support,
        (if v = 0 then 0 else P v * Real.log (v ⬝ᵥ (M *ᵥ v) + t * (z ⬝ᵥ v) ^ 2)) -
          (if v = 0 then 0 else P v * Real.log (v ⬝ᵥ (M *ᵥ v))) ≤
        t * ((if v = 0 then 0 else P v / (v ⬝ᵥ (M *ᵥ v))) * (v ⬝ᵥ z) ^ 2) := by
      intro v _
      by_cases hv : v = 0
      · simp [hv]
      simp only [hv, ↓reduceIte]
      have hq0 := quad_pos hM hv
      have hs : (v ⬝ᵥ z) ^ 2 = (z ⬝ᵥ v) ^ 2 := by rw [dotProduct_comm]
      rw [hs]
      set q := v ⬝ᵥ (M *ᵥ v)
      set s := (z ⬝ᵥ v) ^ 2
      have hs0 : 0 ≤ s := sq_nonneg _
      have hlog : Real.log (q + t * s) - Real.log q ≤ t * s / q := by
        have hpos : 0 < q + t * s := by positivity
        rw [← Real.log_div hpos.ne' hq0.ne']
        have := Real.log_le_sub_one_of_pos (div_pos hpos hq0)
        have e : (q + t * s) / q - 1 = t * s / q := by field_simp; ring
        linarith
      calc P v * Real.log (q + t * s) - P v * Real.log q
          = P v * (Real.log (q + t * s) - Real.log q) := by ring
        _ ≤ P v * (t * s / q) := mul_le_mul_of_nonneg_left hlog (hP v)
        _ = t * (P v / q * s) := by ring
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hlog : t * c / (1 + t * c) ≤ Real.log (1 + t * c) := by
      have := Real.one_sub_inv_le_log_of_pos h1tc
      have e : 1 - (1 + t * c)⁻¹ = t * c / (1 + t * c) := by field_simp; ring
      linarith
    have h3 : c₁ * (t * c / (1 + t * c)) ≤ t * A := by
      have := mul_le_mul_of_nonneg_left hlog hc₁0
      linarith [hle, hsum, this]
    have h4 : t * (c₁ * (c / (1 + t * c))) = c₁ * (t * c / (1 + t * c)) := by ring
    rw [← h4] at h3
    exact le_of_mul_le_mul_left h3 ht
  have hca : ContinuousAt (fun t : ℝ => c₁ * (c / (1 + t * c))) 0 := by
    refine continuousAt_const.mul (continuousAt_const.div (by fun_prop) (by simp))
  have hlim := hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_mul, add_zero, div_one] at hlim
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => key t ht)

end LogDet

open Classical LogDet in
/-- Graph node `sample#minimizer`: a matrix `M ≥ I` satisfying the first-order condition
`Σ_{v ≠ 0} P(v) vvᵀ/(vᵀMv) ≥ (κ/2r) M⁻¹` of the log-det minimization. -/
theorem exists_logdet_first_order {r : ℕ} (P : (Fin r → ℝ) →₀ ℝ) (hP : ∀ v, 0 ≤ P v)
    {κ : ℝ} (hκ : 0 < κ)
    (hspan : ∀ W : Submodule ℝ (Fin r → ℝ), W ≠ ⊤ →
      κ ≤ ∑ v ∈ P.support, if v ∈ W then 0 else P v) :
    ∃ M : Matrix (Fin r) (Fin r) ℝ, M.IsHermitian ∧ (M - 1).PosSemidef ∧
      (∑ v ∈ P.support, (if v = 0 then 0 else P v / (v ⬝ᵥ (M *ᵥ v))) • Matrix.vecMulVec v v -
        (κ / (2 * r)) • M⁻¹).PosSemidef := by
  by_cases hr : r = 0
  · subst hr
    have h0 : ∀ X : Matrix (Fin 0) (Fin 0) ℝ, X.PosSemidef := fun X => by
      rw [Subsingleton.elim X 0]; exact Matrix.PosSemidef.zero
    exact ⟨1, Matrix.isHermitian_one, h0 _, h0 _⟩
  obtain ⟨M, hM, hmin⟩ := exists_min P hP hκ (Nat.pos_of_ne_zero hr) hspan
  have hPD := feasible_posDef hM
  have hc₁0 : 0 ≤ κ / (2 * (r : ℝ)) := by positivity
  refine ⟨M, hPD.isHermitian, mem_psdSet.1 hM, ?_⟩
  have hS : (∑ v ∈ P.support, (if v = 0 then 0 else P v / (v ⬝ᵥ (M *ᵥ v))) •
      Matrix.vecMulVec v v).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun v _ => ?_
    have h1 := Matrix.posSemidef_vecMulVec_self_star v
    simp only [star_trivial] at h1
    refine h1.smul ?_
    by_cases hv : v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      exact div_nonneg (hP v) (quad_pos hM hv).le
  have hT : ((κ / (2 * (r : ℝ))) • M⁻¹).PosSemidef := hPD.inv.posSemidef.smul hc₁0
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hS.isHermitian.sub hT.isHermitian)
    fun x => ?_
  simp only [star_trivial]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have := foc P hP hκ hM hmin x
  have e : ∀ v ∈ P.support, x ⬝ᵥ (((if v = 0 then 0 else P v / (v ⬝ᵥ (M *ᵥ v))) •
      Matrix.vecMulVec v v) *ᵥ x) =
      (if v = 0 then 0 else P v / (v ⬝ᵥ (M *ᵥ v))) * (v ⬝ᵥ x) ^ 2 := by
    intro v _
    rw [Matrix.smul_mulVec, dotProduct_smul, quad_vecMulVec, smul_eq_mul]
  rw [Finset.sum_congr rfl e]
  linarith

end MultilinearJumps

end
