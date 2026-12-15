module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import MultipleRecurrence.Nilseq.CertMotionMain
public import MultipleRecurrence.Nilseq.FixPaths
public import OAI.Combinatorics.Progressions.Estimates.RealificationModuleTopology
public import OAI.Combinatorics.Progressions.Nilpotent.CyclicNiltestApproximation

/-! # Property N4 layer: Step 2, the record space (helpers)

Helper lemmas for `n4_record_space` (`NS/n:sep#record-space`, source lines 316-325): the product
observable of the two copies of a tuple's label observables on the product model (a Lipschitz
product of bounded functions, composed with the factor projections), the identification of the
box means of its probe with the square-mean terms `D(a, b)` of the record, and the budget
arithmetic. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MultilinearJumps.Nilseq
namespace W73A

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {s : ℕ} (M : Λ → LabelModel s)

theorem qpi_normalized (Λ' : Finset Λ) : (qpi M Λ').Normalized := by
  classical
  unfold qpi
  refine (NilpotentLieFiltration.polynomialOrbitEval_zero_iff_coefficient_zero _ _ _).mp ?_
  apply NilpotentLieFiltration.piRealOrbit_normalized
  intro ℓ
  exact (NilpotentLieFiltration.polynomialOrbitEval_zero_iff_coefficient_zero _ _ _).mpr
    ((M ℓ).q_norm)

theorem qpi_point_proj (Λ' : Finset Λ) (ℓ : Λ') (v : Var → ℤ) :
    RationalFilteredNilmanifold.productProjection (fun ℓ : Λ' => (M ℓ).D) ℓ
      ((qpi M Λ').point (piModel M Λ') v) = (M ℓ).q.point (M ℓ).D v := by
  unfold AMap.point
  unfold piModel
  simp only [RationalFilteredNilmanifold.productProjection_mk]
  exact congrArg QuotientGroup.mk (qpi_eval M Λ' ℓ v)

theorem pi_geom (Λ' : Finset Λ) {t p : ℝ} (hp : 0 ≤ p) (ht : t ≤ p)
    (hc : (Fintype.card Λ' : ℝ) ≤ p) (h : ∀ ℓ, (M ℓ).D.GeometryComplexityLE t) :
    (piModel M Λ').GeometryComplexityLE ((p + 2) ^ 2) :=
  RationalFilteredNilmanifold.pi_geometry (fun ℓ : Λ' => (M ℓ).D) hp hc
    (fun ℓ => (h ℓ).mono _ ht)


end

theorem prod_lip {X ι : Type*} [PseudoMetricSpace X] (f : ι → X → ℝ) (S : Set X) (K : ℝ)
    (h0 : ∀ j, ∀ x ∈ S, 0 ≤ f j x ∧ f j x ≤ 1) (J : Finset ι)
    (hl : ∀ j ∈ J, ∀ x ∈ S, ∀ y ∈ S, |f j x - f j y| ≤ K * dist x y) :
    ∀ x ∈ S, ∀ y ∈ S, |∏ j ∈ J, f j x - ∏ j ∈ J, f j y| ≤ J.card * K * dist x y := by
  classical
  induction J using Finset.induction_on with
  | empty => intro x _ y _; simp
  | insert a J ha ih =>
    intro x hx y hy
    have ih' := ih (fun j hj => hl j (Finset.mem_insert_of_mem hj)) x hx y hy
    have hla := hl a (Finset.mem_insert_self _ _) x hx y hy
    have hPx : 0 ≤ ∏ j ∈ J, f j x ∧ ∏ j ∈ J, f j x ≤ 1 :=
      ⟨Finset.prod_nonneg fun j _ => (h0 j x hx).1, Finset.prod_le_one₀ (fun j _ => (h0 j x hx).1) (fun j _ => (h0 j x hx).2)⟩
    have hay := h0 a y hy
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have e : f a x * ∏ j ∈ J, f j x - f a y * ∏ j ∈ J, f j y =
        (f a x - f a y) * ∏ j ∈ J, f j x + f a y * (∏ j ∈ J, f j x - ∏ j ∈ J, f j y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hPx.1, abs_of_nonneg hay.1]
    have h1 : |f a x - f a y| * ∏ j ∈ J, f j x ≤ K * dist x y := by
      calc _ ≤ |f a x - f a y| * 1 := by gcongr; exact hPx.2
        _ ≤ _ := by rw [mul_one]; exact hla
    have h2 : f a y * |∏ j ∈ J, f j x - ∏ j ∈ J, f j y| ≤ J.card * K * dist x y := by
      calc _ ≤ 1 * |∏ j ∈ J, f j x - ∏ j ∈ J, f j y| := by gcongr; exact hay.2
        _ ≤ _ := by rw [one_mul]; exact ih'
    push_cast
    linarith


section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {s : ℕ} (M : Λ → LabelModel s)
  (Λ' : Finset Λ)
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ ℓ : Λ', (M ℓ).L))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ ℓ : Λ', (M ℓ).L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ ℓ : Λ', (M ℓ).L))] [T2Space (ℝ ⊗[ℚ] (∀ ℓ : Λ', (M ℓ).L))]

/-- the product observable on the product model. -/
noncomputable def prodObs (f : ∀ ℓ : Λ', Fin 2 → (M ℓ).D.Space → ℝ)
    (x : (RationalFilteredNilmanifold.pi (fun ℓ : Λ' => (M ℓ).D)).Space) : ℝ :=
  ∏ j : Λ' × Fin 2, f j.1 j.2 (RationalFilteredNilmanifold.productProjection
    (fun ℓ : Λ' => (M ℓ).D) j.1 x)

theorem prodObs_range (f : ∀ ℓ : Λ', Fin 2 → (M ℓ).D.Space → ℝ)
    (hf0 : ∀ (ℓ : Λ') (κ : Fin 2) x, 0 ≤ f ℓ κ x ∧ f ℓ κ x ≤ 1) (x : (RationalFilteredNilmanifold.pi (fun ℓ : Λ' => (M ℓ).D)).Space) :
    0 ≤ prodObs M Λ' f x ∧ prodObs M Λ' f x ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (hf0 _ _ _).1,
    Finset.prod_le_one₀ (fun _ _ => (hf0 _ _ _).1) (fun _ _ => (hf0 _ _ _).2)⟩

theorem prodObs_regular {P K Kf : ℝ} (hP : 0 ≤ P)
    (hc : (Fintype.card Λ' : ℝ) ≤ P) (hgeo : ∀ ℓ : Λ', (M ℓ).D.GeometryComplexityLE P)
    (f : ∀ ℓ : Λ', Fin 2 → (M ℓ).D.Space → ℝ) (hf0 : ∀ (ℓ : Λ') (κ : Fin 2) x, 0 ≤ f ℓ κ x ∧ f ℓ κ x ≤ 1)
    (hreg : ∀ (ℓ : Λ') (κ : Fin 2), ObsRegular (M ℓ).D K (fun _ x => (f ℓ κ x : ℂ)))
    (hK : 0 ≤ K) (hKf : 2 * P * K * Real.exp ((P ^ 2 + P + 3) ^ 2) ≤ Kf) :
    ObsRegular (RationalFilteredNilmanifold.pi (fun ℓ : Λ' => (M ℓ).D)) Kf (fun _ x => (prodObs M Λ' f x : ℂ)) := by
  classical
  refine ⟨fun u _ x => ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := prodObs_range M Λ' f hf0 x
    constructor <;> linarith [this.1, this.2]
  · let := (RationalFilteredNilmanifold.pi (fun ℓ : Λ' => (M ℓ).D)).metricSpace
    set a : ℝ := Real.exp ((P ^ 2 + P + 3) ^ 2) with ha
    have ha1 : 1 ≤ a := Real.one_le_exp (by positivity)
    have hproj : ∀ ℓ : Λ', ∀ x y : (RationalFilteredNilmanifold.pi (fun ℓ : Λ' => (M ℓ).D)).Space,
        let := (M ℓ).D.metricSpace
        dist (RationalFilteredNilmanifold.productProjection (fun ℓ : Λ' => (M ℓ).D) ℓ x)
          (RationalFilteredNilmanifold.productProjection (fun ℓ : Λ' => (M ℓ).D) ℓ y) ≤ a * dist x y := by
      intro ℓ x y
      let := (M ℓ).D.metricSpace
      have h1 := (RationalFilteredNilmanifold.productProjection_lipschitz
        (fun ℓ : Λ' => (M ℓ).D) ℓ).dist_le_mul x y
      have h2 := RationalFilteredNilmanifold.productProjection_lipschitz_bound
        (fun ℓ : Λ' => (M ℓ).D) hP hc (fun ℓ => hgeo ℓ) ℓ
      exact h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    obtain ⟨u, x⟩ := z
    obtain ⟨u', y⟩ := w
    simp only [Function.uncurry_apply_pair, Complex.dist_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hl : ∀ j : Λ' × Fin 2, ∀ z ∈ (Set.Icc (0:ℝ) 1 ×ˢ (Set.univ : Set (RationalFilteredNilmanifold.pi
        (fun ℓ : Λ' => (M ℓ).D)).Space)), ∀ w ∈ (Set.Icc (0:ℝ) 1 ×ˢ (Set.univ : Set
        (RationalFilteredNilmanifold.pi (fun ℓ : Λ' => (M ℓ).D)).Space)),
        |f j.1 j.2 (RationalFilteredNilmanifold.productProjection (fun ℓ : Λ' => (M ℓ).D) j.1 z.2) -
          f j.1 j.2 (RationalFilteredNilmanifold.productProjection (fun ℓ : Λ' => (M ℓ).D) j.1 w.2)|
          ≤ K * a * dist z w := by
      intro j z hz w hw
      let := (M j.1).D.metricSpace
      have h : LipschitzOnWith K.toNNReal (Function.uncurry fun (_ : ℝ) x =>
          (f j.1 j.2 x : ℂ)) (Set.Icc (0:ℝ) 1 ×ˢ Set.univ) := (hreg j.1 j.2).2
      have h1 := h.dist_le_mul (z.1, RationalFilteredNilmanifold.productProjection
        (fun ℓ : Λ' => (M ℓ).D) j.1 z.2) ⟨hz.1, Set.mem_univ _⟩
        (w.1, RationalFilteredNilmanifold.productProjection
        (fun ℓ : Λ' => (M ℓ).D) j.1 w.2) ⟨hw.1, Set.mem_univ _⟩
      simp only [Function.uncurry_apply_pair, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, Real.coe_toNNReal _ hK, Prod.dist_eq] at h1
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      refine max_le ?_ ?_
      · calc dist z.1 w.1 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_left _ _
          _ ≤ a * dist z w := le_mul_of_one_le_left dist_nonneg ha1
      · exact (hproj j.1 z.2 w.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have hP2 := prod_lip (fun (j : Λ' × Fin 2) (z : ℝ × (RationalFilteredNilmanifold.pi
        (fun ℓ : Λ' => (M ℓ).D)).Space) => f j.1 j.2 (RationalFilteredNilmanifold.productProjection
          (fun ℓ : Λ' => (M ℓ).D) j.1 z.2)) (Set.Icc (0:ℝ) 1 ×ˢ Set.univ) (K * a)
      (fun j z _ => hf0 _ _ _) Finset.univ (fun j _ => hl j) (u, x) hz (u', y) hw
    have hcard : ((Finset.univ : Finset (Λ' × Fin 2)).card : ℝ) ≤ 2 * P := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      push_cast
      linarith
    have hKa : 0 ≤ K * a := mul_nonneg hK (by linarith)
    have hKf0 : 0 ≤ Kf := le_trans (by positivity) hKf
    rw [Real.coe_toNNReal _ hKf0]
    refine hP2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    calc _ ≤ 2 * P * (K * a) := mul_le_mul_of_nonneg_right hcard hKa
      _ = 2 * P * K * a := by ring
      _ ≤ Kf := hKf

end

section Means

theorem prod_elim {m : ℕ} {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (τ : MultilinearJumps.LabelTuple Ω) (g : (i : Fin m) → Ω i → ℝ) :
    ∏ i, (τ i).elim 1 (g i) = ∏ ℓ ∈ labelsOf τ, g ℓ.1 ℓ.2 := by
  classical
  unfold labelsOf
  rw [Finset.prod_filter, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h : τ i with
  | none => simp [h]
  | some u0 => simp [h]

theorem sum_box (N a b : ℕ) (G : ℤ → ℤ → ℤ → ℂ) :
    ∑ v ∈ motionBox 0 N ![a, b], G (v 0) (v 1) (v 2) =
      ∑ y ∈ Finset.range N, ∑ n ∈ Finset.Icc 1 a, ∑ n' ∈ Finset.Icc 1 b,
        G (y : ℤ) (n : ℤ) (n' : ℤ) := by
  classical
  unfold motionBox
  have h : ∑ v ∈ translatedIntegerBox ![0, 1, 1] ![N, a, b], G (v 0) (v 1) (v 2) =
      ∑ p ∈ (Finset.range N) ×ˢ ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 b)),
        G (p.1 : ℤ) (p.2.1 : ℤ) (p.2.2 : ℤ) := by
    refine Finset.sum_nbij' (fun v => ((v 0).toNat, ((v 1).toNat, (v 2).toNat)))
      (fun p => ![(p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ)]) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [mem_translatedIntegerBox] at hv
      have h0 := hv 0
      have h1 := hv 1
      have h2 := hv 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add] at h0 h1 h2
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      omega
    · rintro ⟨y, n, n'⟩ hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      rw [mem_translatedIntegerBox]
      intro i
      fin_cases i <;> simp <;> omega
    · intro v hv
      rw [mem_translatedIntegerBox] at hv
      have h0 := hv 0
      have h1 := hv 1
      have h2 := hv 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add] at h0 h1 h2
      funext i
      fin_cases i <;> simp <;> omega
    · rintro ⟨y, n, n'⟩ hp
      simp
    · intro v hv
      rw [mem_translatedIntegerBox] at hv
      have h0 := hv 0
      have h1 := hv 1
      have h2 := hv 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add] at h0 h1 h2
      have e0 : (((v 0).toNat : ℕ) : ℤ) = v 0 := Int.toNat_of_nonneg (by omega)
      have e1 : (((v 1).toNat : ℕ) : ℤ) = v 1 := Int.toNat_of_nonneg (by omega)
      have e2 : (((v 2).toNat : ℕ) : ℤ) = v 2 := Int.toNat_of_nonneg (by omega)
      simp only [e0, e1, e2]
  change ∑ v ∈ translatedIntegerBox ![0, 1, 1] ![N, a, b], G (v 0) (v 1) (v 2) = _
  rw [h, Finset.sum_product]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_product ..

theorem sum_Ico_range (y₀ : ℤ) (N : ℕ) (f : ℤ → ℝ) :
    ∑ y ∈ Finset.Ico y₀ (y₀ + N), f y = ∑ k ∈ Finset.range N, f (y₀ + k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have : y₀ + ((n + 1 : ℕ) : ℤ) = (y₀ + n) + 1 := by push_cast; ring
    rw [this, Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_insert_right (by omega),
      Finset.sum_insert (by simp), add_comm]

end Means

section Probe

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {s : ℕ}
  (M : (Σ i, Ω i) → LabelModel s) (τ : MultilinearJumps.LabelTuple Ω)
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ ℓ : labelsOf τ, (M ℓ).L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ ℓ : labelsOf τ, (M ℓ).L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ ℓ : labelsOf τ, (M ℓ).L))]
  [T2Space (ℝ ⊗[ℚ] (∀ ℓ : labelsOf τ, (M ℓ).L))]

/-- the observable of the record on the product model: the product, over the tuple's labels and the
two copies, of the label observables of the slope `c`. -/
noncomputable def recObs {S : Finset (Fin m → ℤ)}
    (obs : ∀ ℓ : (Σ i, Ω i), S → Fin 2 → (M ℓ).D.Space → ℝ) (c : S) :
    (Var → ZMod 1) → ℝ →
      (RationalFilteredNilmanifold.pi (fun ℓ : labelsOf τ => (M ℓ).D)).Space → ℂ :=
  fun _ _ x => (prodObs M (labelsOf τ) (fun ℓ κ y => obs ℓ c κ y) x : ℂ)

/-- the time slice of a label product at a point of the box -/
noncomputable def slice (ψ : (i : Fin m) → Ω i → ℤ → ℝ) (c : Fin m → ℤ) (y n : ℤ) : ℝ :=
  ∏ i, (τ i).elim 1 (fun u => ψ i u (y + c i * n))

theorem probe_eq {S : Finset (Fin m → ℤ)} (ψ : (i : Fin m) → Ω i → ℤ → ℝ) (y₀ : ℤ) (t : ℝ)
    (obs : ∀ ℓ : (Σ i, Ω i), S → Fin 2 → (M ℓ).D.Space → ℝ)
    (hLP : LabelPaths S ψ y₀ s t M obs) (c : S) (N : ℕ) (v : Var → ℤ) :
    probe (piModel M (labelsOf τ)) 1 N (recObs M τ obs c) (qpi M (labelsOf τ)) v =
      ((slice τ ψ c.1 (y₀ + v 0) (v 1) * slice τ ψ c.1 (y₀ + v 0) (v 2) : ℝ) : ℂ) := by
  classical
  unfold probe recObs prodObs slice
  simp only [qpi_point_proj]
  rw [Complex.ofReal_inj]
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]
  rw [Finset.prod_mul_distrib]
  rw [prod_elim τ (fun i u => ψ i u (y₀ + v 0 + c.1 i * v 1)),
    prod_elim τ (fun i u => ψ i u (y₀ + v 0 + c.1 i * v 2))]
  rw [← Finset.prod_coe_sort (labelsOf τ) (fun ℓ => ψ ℓ.1 ℓ.2 (y₀ + v 0 + c.1 ℓ.1 * v 1)),
    ← Finset.prod_coe_sort (labelsOf τ) (fun ℓ => ψ ℓ.1 ℓ.2 (y₀ + v 0 + c.1 ℓ.1 * v 2))]
  congr 1
  · exact Finset.prod_congr rfl fun ℓ _ => ((hLP.link ℓ c v).1).symm
  · exact Finset.prod_congr rfl fun ℓ _ => ((hLP.link ℓ c v).2).symm

theorem mean_probe {S : Finset (Fin m → ℤ)} (ψ : (i : Fin m) → Ω i → ℤ → ℝ) (y₀ : ℤ) (t : ℝ)
    (obs : ∀ ℓ : (Σ i, Ω i), S → Fin 2 → (M ℓ).D.Space → ℝ)
    (hLP : LabelPaths S ψ y₀ s t M obs) (c : S) (N a b : ℕ) (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) :
    (𝔼 v ∈ motionBox 0 N ![a, b],
        probe (piModel M (labelsOf τ)) 1 N (recObs M τ obs c) (qpi M (labelsOf τ)) v) =
      (((N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico y₀ (y₀ + N),
        MultilinearJumps.labelProduct ψ c.1 τ a y * MultilinearJumps.labelProduct ψ c.1 τ b y : ℝ) : ℂ) := by
  classical
  rw [Finset.expect_eq_sum_div_card]
  have hcard : ((motionBox 0 N ![a, b]).card : ℂ) = ((N * a * b : ℕ) : ℂ) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    have := sum_box N a b (fun _ _ _ => 1)
    rw [this]
    simp [mul_assoc]
  rw [hcard]
  simp_rw [probe_eq M τ ψ y₀ t obs hLP c N]
  rw [sum_box N a b (fun y n n' => ((slice τ ψ c.1 (y₀ + y) n * slice τ ψ c.1 (y₀ + y) n' : ℝ) : ℂ))]
  rw [sum_Ico_range y₀ N]
  push_cast
  have hlp : ∀ (a : ℕ) (y : ℤ), MultilinearJumps.labelProduct ψ c.1 τ a y =
      (a : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 a, slice τ ψ c.1 y (n : ℤ) := fun _ _ => rfl
  simp only [hlp]
  push_cast
  have key : ∀ x : ℕ, (∑ n ∈ Finset.Icc 1 a, ∑ n' ∈ Finset.Icc 1 b,
      (slice τ ψ c.1 (y₀ + x) n : ℂ) * (slice τ ψ c.1 (y₀ + x) n' : ℂ)) =
      (∑ n ∈ Finset.Icc 1 a, (slice τ ψ c.1 (y₀ + x) n : ℂ)) *
        (∑ n' ∈ Finset.Icc 1 b, (slice τ ψ c.1 (y₀ + x) n' : ℂ)) := fun x => by
    rw [Finset.sum_mul_sum]
  simp only [key]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

end Probe

section Numeric

theorem budget_exp (t P : ℝ) (ht : 2 ≤ t) (hP : t ≤ P) :
    2 * P * Real.exp t * Real.exp ((P ^ 2 + P + 3) ^ 2) ≤ Real.exp ((P + 2) ^ 5) := by
  have hP2 : 2 ≤ P := by linarith
  have h1 : 2 * P ≤ Real.exp P := by
    have := Real.quadratic_le_exp_of_nonneg (x := P) (by linarith)
    nlinarith [sq_nonneg (P - 1)]
  have h2 : P + t + ((P ^ 2 + P + 3) ^ 2) ≤ (P + 2) ^ 5 := by
    have h3 : (P ^ 2 + P + 3) ^ 2 ≤ (P + 2) ^ 4 := by
      have : P ^ 2 + P + 3 ≤ (P + 2) ^ 2 := by nlinarith
      calc (P ^ 2 + P + 3) ^ 2 ≤ ((P + 2) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) this 2
        _ = (P + 2) ^ 4 := by ring
    have h4 : P + t ≤ 2 * (P + 2) := by linarith
    have h5 : 2 * (P + 2) ≤ (P + 2) ^ 4 := by
      have : 4 ≤ P + 2 := by linarith
      nlinarith [pow_pos (show (0:ℝ) < P + 2 by linarith) 3, pow_pos (show (0:ℝ) < P + 2 by linarith) 2]
    have h6 : 2 * (P + 2) ^ 4 ≤ (P + 2) ^ 5 := by
      have : 4 ≤ P + 2 := by linarith
      nlinarith [pow_pos (show (0:ℝ) < P + 2 by linarith) 4]
    linarith
  calc 2 * P * Real.exp t * Real.exp ((P ^ 2 + P + 3) ^ 2)
      ≤ Real.exp P * Real.exp t * Real.exp ((P ^ 2 + P + 3) ^ 2) := by
        gcongr
    _ = Real.exp (P + t + (P ^ 2 + P + 3) ^ 2) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp ((P + 2) ^ 5) := Real.exp_le_exp.mpr h2

theorem budget_pow (t : ℝ) (ht : 2 ≤ t) (m C₀ : ℕ) :
    2 * (((t + m + 2) ^ 5 + C₀) ^ C₀) ≤
      (t + ((5 * C₀ + m + 3 : ℕ) : ℝ)) ^ (5 * C₀ + m + 3) := by
  set x : ℝ := t + m + 2 with hx
  set y : ℝ := t + ((5 * C₀ + m + 3 : ℕ) : ℝ) with hy
  have hx1 : 1 ≤ x := by rw [hx]; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hyx : x + C₀ ≤ y := by
    rw [hx, hy]; push_cast
    have : (0:ℝ) ≤ C₀ := Nat.cast_nonneg C₀
    linarith
  have hy2 : 2 ≤ y := by linarith [(Nat.cast_nonneg C₀ : (0:ℝ) ≤ C₀)]
  have h1 : x ^ 5 + C₀ ≤ y ^ 5 := by
    have hd : (0:ℝ) ≤ C₀ := Nat.cast_nonneg C₀
    have h2 : (x + C₀) ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by linarith) hyx 5
    have h3 : x ^ 5 + C₀ ≤ (x + C₀) ^ 5 := by
      have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
      nlinarith [pow_nonneg (show (0:ℝ) ≤ x by linarith) 3, pow_nonneg (show (0:ℝ) ≤ x by linarith) 2,
        mul_nonneg hd (pow_nonneg (show (0:ℝ) ≤ x by linarith) 3),
        mul_nonneg (mul_nonneg hd hd) (pow_nonneg (show (0:ℝ) ≤ x by linarith) 3),
        mul_nonneg (mul_nonneg hd hd) (pow_nonneg (show (0:ℝ) ≤ x by linarith) 2),
        mul_nonneg (mul_nonneg hd (mul_nonneg hd hd)) (pow_nonneg (show (0:ℝ) ≤ x by linarith) 2),
        mul_nonneg (mul_nonneg hd (mul_nonneg hd hd)) (show (0:ℝ) ≤ x by linarith),
        mul_nonneg (mul_nonneg hd (mul_nonneg hd (mul_nonneg hd hd))) (show (0:ℝ) ≤ x by linarith),
        pow_nonneg hd 5, mul_le_mul_of_nonneg_left hx4 hd]
    linarith
  have h2 : ((x ^ 5 + C₀) ^ C₀) ≤ y ^ (5 * C₀) := by
    calc ((x ^ 5 + C₀) ^ C₀) ≤ (y ^ 5) ^ C₀ := pow_le_pow_left₀ (by positivity) h1 C₀
      _ = y ^ (5 * C₀) := by rw [← pow_mul]
  have h3 : 2 ≤ y ^ (m + 3) := by
    calc (2:ℝ) ≤ y := hy2
      _ = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ (m + 3) := pow_le_pow_right₀ (by linarith) (by omega)
  have e : y ^ (5 * C₀ + m + 3) = y ^ (5 * C₀) * y ^ (m + 3) := by
    rw [← pow_add, add_assoc]
  rw [e]
  calc 2 * ((x ^ 5 + C₀) ^ C₀) ≤ 2 * y ^ (5 * C₀) := by gcongr
    _ = y ^ (5 * C₀) * 2 := by ring
    _ ≤ y ^ (5 * C₀) * y ^ (m + 3) := by gcongr

end Numeric

theorem labelsOf_card_le {m : ℕ} {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (τ : MultilinearJumps.LabelTuple Ω) : (labelsOf τ).card ≤ m := by
  classical
  calc (labelsOf τ).card ≤ (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_le_card_of_injOn (fun ℓ => ℓ.1) (fun ℓ _ => Finset.mem_univ _) ?_
        rintro ⟨i, u⟩ hu ⟨j, w⟩ hw h
        simp only [labelsOf, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hw
        simp only at h
        subst h
        rw [hu] at hw
        cases hw
        rfl
    _ = m := by simp

theorem sq_split {N : ℕ} (y₀ : ℤ) (f g : ℤ → ℝ) :
    (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico y₀ (y₀ + N), (f y - g y) ^ 2 =
      ((N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico y₀ (y₀ + N), f y * f y -
        (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico y₀ (y₀ + N), g y * f y) +
      ((N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico y₀ (y₀ + N), g y * g y -
        (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico y₀ (y₀ + N), f y * g y) := by
  rw [← mul_sub, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring


end W73A

end MultilinearJumps.Nilseq

end
