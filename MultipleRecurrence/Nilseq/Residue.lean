module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import MultipleRecurrence.Nilseq.ResidueVertical

/-! # Property N4 layer: residue and vertical mode

`NS/cert:motion#base-and-residue`: freeze `v₀/S` on one of `⌈100 e^{2t}⌉` parts of the time
interval, fix a common residue and a single vertical mode (`motion_residue_mode`). -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators NNReal

set_option linter.style.longLine false

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

namespace W62A

section Freeze

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

theorem obsRegular_slice_lipschitz {K : ℝ} {Fu : ℝ → D.Space → ℂ} (h : ObsRegular D K Fu)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) :
    letI := D.metricSpace; LipschitzWith (Real.toNNReal K) (Fu u₀) := by
  let := D.metricSpace
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := h.2.dist_le_mul (u₀, x) ⟨hu₀, Set.mem_univ _⟩ (u₀, y) ⟨hu₀, Set.mem_univ _⟩
  simpa [Prod.dist_eq] using this

theorem obsRegular_freeze {K : ℝ} (hK : 0 ≤ K) {Fu : ℝ → D.Space → ℂ} (h : ObsRegular D K Fu)
    {u u₀ : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (x : D.Space) :
    ‖Fu u x - Fu u₀ x‖ ≤ K * |u - u₀| := by
  let := D.metricSpace
  have := h.2.dist_le_mul (u, x) ⟨hu, Set.mem_univ _⟩ (u₀, x) ⟨hu₀, Set.mem_univ _⟩
  simpa [Prod.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK, Real.dist_eq] using this

theorem obsRegular_const_of_lipschitz {K K' : ℝ} (hK : 0 ≤ K) (hKK' : K ≤ K') {G : D.Space → ℂ}
    (hb : ∀ x, ‖G x‖ ≤ 1) (hl : letI := D.metricSpace; LipschitzWith (Real.toNNReal K) G) :
    ObsRegular D K' (fun _ => G) := by
  refine ⟨fun _ _ x => hb x, ?_⟩
  let := D.metricSpace
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
  have h1 := hl.dist_le_mul x.2 y.2
  have h2 : dist x.2 y.2 ≤ dist x y := by
    rw [Prod.dist_eq]; exact le_max_right _ _
  have h3 : ((Real.toNNReal K : ℝ≥0) : ℝ) ≤ ((Real.toNNReal K' : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hK, Real.coe_toNNReal _ (hK.trans hKK')]; exact hKK'
  have h4 : 0 ≤ ((Real.toNNReal K : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  calc dist (Function.uncurry (fun _ => G) x) (Function.uncurry (fun _ => G) y)
      = dist (G x.2) (G y.2) := rfl
    _ ≤ (Real.toNNReal K : ℝ) * dist x.2 y.2 := h1
    _ ≤ (Real.toNNReal K : ℝ) * dist x y := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ (Real.toNNReal K' : ℝ) * dist x y := mul_le_mul_of_nonneg_right h3 dist_nonneg

end Freeze

theorem const_bounds (C₁ : ℕ) (hC₁ : 2 ≤ C₁) {t B : ℝ} (ht : 2 ≤ t)
    (hB : B ≤ (t + 4 + C₁) ^ C₁) :
    t + 1 + B ≤ (t + ((C₁ + 5 : ℕ) : ℝ)) ^ (C₁ + 5) ∧
      2 * t + 9 ≤ (t + ((C₁ + 5 : ℕ) : ℝ)) ^ (C₁ + 5) := by
  push_cast
  have hC : (2 : ℝ) ≤ C₁ := by exact_mod_cast hC₁
  have hb1 : (1 : ℝ) ≤ t + 4 + C₁ := by linarith
  have hX : t + 4 + C₁ ≤ (t + 4 + C₁) ^ C₁ := le_self_pow₀ hb1 (by omega)
  have hb2 : (1 : ℝ) ≤ t + (C₁ + 5) := by linarith
  have hY : t + (C₁ + 5) ≤ (t + (C₁ + 5)) ^ 5 := le_self_pow₀ hb2 (by norm_num)
  have h1 : (t + 4 + C₁) ^ C₁ ≤ (t + (C₁ + 5)) ^ C₁ :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have e : (t + (C₁ + 5)) ^ (C₁ + 5) = (t + (C₁ + 5)) ^ C₁ * (t + (C₁ + 5)) ^ 5 := pow_add _ _ _
  constructor
  · rw [e]
    set X := (t + 4 + C₁) ^ C₁
    set Y := (t + (C₁ + 5)) ^ 5
    set Z := (t + (C₁ + 5)) ^ C₁
    have hX2 : 2 ≤ X := by linarith
    have hY2 : 2 ≤ Y := by linarith
    nlinarith
  · have h2 : (t + (C₁ + 5)) ^ 2 ≤ (t + (C₁ + 5)) ^ (C₁ + 5) :=
      pow_le_pow_right₀ hb2 (by omega)
    nlinarith

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 1) (Real.add_one_le_exp (1 : ℝ)) n
  rw [← Real.exp_nat_mul, mul_one] at h
  norm_num at h
  exact h

theorem exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  have h := two_pow_le_exp 1
  norm_num at h
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

section Main

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem residue_mode_aux (C₁ : ℕ) (hC₁ : 2 ≤ C₁)
    (hbud : ∀ p : ℝ, 0 ≤ p → verticalDecompositionBudget p ≤ (p + C₁) ^ C₁)
    (D : RationalFilteredNilmanifold L s d) (t : ℝ) (q : AMap D.filtration) (S T₀ : ℕ)
    (a₀ : ℤ) (ℓ₀ r : ℕ) (F : (Var → ZMod r) → ℝ → D.Space → ℂ) (N : Fin 2 → Fin 2 → ℕ)
    (hyp : MotionHyp D t q S T₀ a₀ ℓ₀ r F N)
    (hT : Real.exp ((t + ((C₁ + 5 : ℕ) : ℝ)) ^ (C₁ + 5)) ≤ T₀) :
    ∃ (a' : ℤ) (ℓ' : ℕ) (ω₀ : Var → ZMod r) (η : L →ₗ[ℚ] ℚ) (Fχ : D.Space → ℂ) (ρ : ℝ) (b₀ : Fin 2),
      a₀ ≤ a' ∧ a' + ℓ' ≤ a₀ + ℓ₀ ∧
      ℓ₀ ≤ ℓ' * ⌈100 * Real.exp (2 * t)⌉₊ + ⌈100 * Real.exp (2 * t)⌉₊ ∧
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ (t + ((C₁ + 5 : ℕ) : ℝ)) ^ (C₁ + 5)) ∧
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
        Fχ (z • x) = CircleFourier.character
          ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x) ∧
      ObsRegular D (Real.exp ((t + ((C₁ + 5 : ℕ) : ℝ)) ^ (C₁ + 5))) (fun _ => Fχ) ∧
      Real.exp (-(t + ((C₁ + 5 : ℕ) : ℝ)) ^ (C₁ + 5)) ≤ ρ ∧
      ρ ≤ ‖condMean r ω₀ Fχ q (motionBox a' ℓ' (N 0)) -
        condMean r ω₀ Fχ q (motionBox a' ℓ' (N 1))‖ ∧
      ρ / 2 ≤ ‖condMean r ω₀ Fχ q (motionBox a' ℓ' (N b₀))‖ := by
  classical
  have ht2 := hyp.two_le
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hyp.S_pos
  have hT0 : 0 < T₀ := hyp.T_pos
  have hr1 : 1 ≤ r := hyp.r_pos
  have : NeZero r := ⟨by omega⟩
  set X : ℝ := (t + ((C₁ + 5 : ℕ) : ℝ)) ^ (C₁ + 5) with hXdef
  set ε : ℝ := Real.exp (-t) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set M : ℕ := ⌈100 * Real.exp (2 * t)⌉₊ with hMdef
  have hMge : 100 * Real.exp (2 * t) ≤ M := Nat.le_ceil _
  have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hℓ0 : 0 < ℓ₀ := by
    have h1 := hyp.interval_long
    have : (0 : ℝ) < ℓ₀ := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  have hNT : ∀ b i, T₀ ≤ N b i := fun b i => (hyp.N_range b i).1
  have hNpos : ∀ b i, 0 < N b i := fun b i => lt_of_lt_of_le hT0 (hNT b i)
  -- step 1: one of the `M` parts of the time interval
  obtain ⟨j, hjM, hjpos, hj⟩ := exists_part_diff a₀ ℓ₀ M hMpos hℓ0 N hNpos (probe D r S F q)
    (ε := ε) hyp.difference
  set f := partStart ℓ₀ M with hf
  have hmono : Monotone f := partStart_mono ℓ₀ M
  have hfM : f M = ℓ₀ := partStart_self ℓ₀ hMpos
  set ℓ' : ℕ := f (j + 1) - f j with hℓ'
  set a' : ℤ := a₀ + (f j : ℕ) with ha'
  have hle1 : f j ≤ f (j + 1) := hmono (Nat.le_succ j)
  have hle2 : f (j + 1) ≤ ℓ₀ := hfM ▸ hmono (by omega : j + 1 ≤ M)
  have hbd := partLen_bounds ℓ₀ hMpos j
  have hbd1 : ℓ₀ < M * (ℓ' + 1) := hbd.1
  have hbd2 : M * ℓ' < ℓ₀ + M := hbd.2
  have hint0 := hyp.interval
  have hint1 : a₀ ≤ a' := by omega
  have hint2 : a' + ℓ' ≤ a₀ + ℓ₀ := by omega
  have hint3 : ℓ₀ ≤ ℓ' * M + M := by
    have : M * (ℓ' + 1) = ℓ' * M + M := by ring
    omega
  -- step 2: freeze `v₀ / S`
  have hu₀ : ((a' : ℝ) / S) ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : (0 : ℝ) ≤ a' := by exact_mod_cast (by omega : (0 : ℤ) ≤ a')
    have h1 : (a' : ℝ) ≤ S := by exact_mod_cast (by omega : a' ≤ (S : ℤ))
    exact ⟨by positivity, (div_le_one hS0).mpr h1⟩
  set probe' : (Var → ℤ) → ℂ := fun v => F (W62A.resOf r v) ((a' : ℝ) / S) (q.point D v) with hprobe'
  have hfrz : ∀ b, ∀ v ∈ motionBox a' ℓ' (N b), ‖probe D r S F q v - probe' v‖ ≤ ε / 100 := by
    intro b v hv
    rw [mem_motionBox] at hv
    obtain ⟨hv1, hv2, -⟩ := hv
    have hvu : ((v 0 : ℝ) / S) ∈ Set.Icc (0 : ℝ) 1 := by
      have h0 : (0 : ℝ) ≤ v 0 := by exact_mod_cast (by omega : (0 : ℤ) ≤ v 0)
      have h1 : (v 0 : ℝ) ≤ S := by exact_mod_cast (by omega : v 0 ≤ (S : ℤ))
      exact ⟨by positivity, (div_le_one hS0).mpr h1⟩
    have hfz := obsRegular_freeze D (Real.exp_pos t).le (hyp.obs (resOf r v)) hvu hu₀ (q.point D v)
    have hx0 : (0 : ℝ) ≤ (v 0 : ℝ) - a' := by exact_mod_cast (by omega : (0 : ℤ) ≤ v 0 - a')
    have hxM : ((M : ℤ) * (v 0 - a') : ℤ) ≤ S := by
      have h1 : v 0 - a' ≤ (ℓ' : ℤ) - 1 := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg M)
      have h3 : (M : ℤ) * ℓ' < ℓ₀ + M := by exact_mod_cast hbd2
      have h4 : (ℓ₀ : ℤ) ≤ S := by omega
      nlinarith
    have hxM' : (M : ℝ) * ((v 0 : ℝ) - a') ≤ S := by
      have := (Int.cast_le (R := ℝ)).mpr hxM
      push_cast at this
      exact this
    have hkey : ε * Real.exp (2 * t) = Real.exp t := by
      rw [hε, ← Real.exp_add]; congr 1; ring
    have habs : |((v 0 : ℝ) / S) - (a' : ℝ) / S| = ((v 0 : ℝ) - a') / S := by
      rw [← sub_div, abs_div, abs_of_nonneg hx0, abs_of_pos hS0]
    have h100 : 100 * Real.exp (2 * t) * ((v 0 : ℝ) - a') ≤ S :=
      (mul_le_mul_of_nonneg_right hMge hx0).trans hxM'
    refine (show ‖probe D r S F q v - probe' v‖ ≤ _ from hfz).trans ?_
    rw [habs, mul_div_assoc', div_le_iff₀ hS0]
    calc Real.exp t * ((v 0 : ℝ) - a') = ε * Real.exp (2 * t) * ((v 0 : ℝ) - a') := by rw [hkey]
      _ = ε / 100 * (100 * Real.exp (2 * t) * ((v 0 : ℝ) - a')) := by ring
      _ ≤ ε / 100 * S := mul_le_mul_of_nonneg_left h100 (by positivity)
  have hmean_frz : ∀ b, ‖(𝔼 v ∈ motionBox a' ℓ' (N b), probe D r S F q v) -
      𝔼 v ∈ motionBox a' ℓ' (N b), probe' v‖ ≤ ε / 100 := by
    intro b
    rw [← Finset.expect_sub_distrib]
    exact norm_expect_le_of_forall _ _ (by positivity) fun v hv => hfrz b v hv
  have hD1 : ε - 2 * (ε / 100) ≤ ‖(𝔼 v ∈ motionBox a' ℓ' (N 0), probe' v) -
      𝔼 v ∈ motionBox a' ℓ' (N 1), probe' v‖ := by
    have e : (𝔼 v ∈ motionBox a' ℓ' (N 0), probe D r S F q v) -
        (𝔼 v ∈ motionBox a' ℓ' (N 1), probe D r S F q v) =
        ((𝔼 v ∈ motionBox a' ℓ' (N 0), probe' v) - 𝔼 v ∈ motionBox a' ℓ' (N 1), probe' v) +
        ((𝔼 v ∈ motionBox a' ℓ' (N 0), probe D r S F q v) -
          𝔼 v ∈ motionBox a' ℓ' (N 0), probe' v) -
        ((𝔼 v ∈ motionBox a' ℓ' (N 1), probe D r S F q v) -
          𝔼 v ∈ motionBox a' ℓ' (N 1), probe' v) := by ring
    have h1 := norm_add_le
      ((𝔼 v ∈ motionBox a' ℓ' (N 0), probe' v) - 𝔼 v ∈ motionBox a' ℓ' (N 1), probe' v)
      ((𝔼 v ∈ motionBox a' ℓ' (N 0), probe D r S F q v) - 𝔼 v ∈ motionBox a' ℓ' (N 0), probe' v)
    have h2 := norm_sub_le
      (((𝔼 v ∈ motionBox a' ℓ' (N 0), probe' v) - 𝔼 v ∈ motionBox a' ℓ' (N 1), probe' v) +
        ((𝔼 v ∈ motionBox a' ℓ' (N 0), probe D r S F q v) -
          𝔼 v ∈ motionBox a' ℓ' (N 0), probe' v))
      ((𝔼 v ∈ motionBox a' ℓ' (N 1), probe D r S F q v) - 𝔼 v ∈ motionBox a' ℓ' (N 1), probe' v)
    have h3 := hmean_frz 0
    have h4 := hmean_frz 1
    rw [e] at hj
    linarith
  -- step 3: a common residue
  have hb' : ∀ v, ‖probe' v‖ ≤ 1 := fun v => (hyp.obs (resOf r v)).1 _ hu₀ _
  obtain ⟨ω₀, hω⟩ := exists_residue_diff (r := r) a' ℓ' N hjpos hT0 hNT probe' hb'
  set G : D.Space → ℂ := F ω₀ ((a' : ℝ) / S) with hG
  have hcm : ∀ b, (𝔼 v ∈ (motionBox a' ℓ' (N b)).filter (fun v => resOf r v = ω₀), probe' v) =
      condMean r ω₀ G q (motionBox a' ℓ' (N b)) := by
    intro b
    unfold condMean
    refine Finset.expect_congr rfl fun v hv => ?_
    have h2 : resOf r v = ω₀ := (Finset.mem_filter.mp hv).2
    simp only [hprobe', hG]
    rw [h2]
  have hX := const_bounds C₁ hC₁ ht2 (B := 0) (by positivity)
  have hrT : 4 * (r : ℝ) / T₀ ≤ ε / 100 := by
    have hT0' : (0 : ℝ) < T₀ := by exact_mod_cast hT0
    have hexp : Real.exp (2 * t + 9) ≤ T₀ := (Real.exp_le_exp.mpr hX.2).trans hT
    rw [div_le_iff₀ hT0']
    have h9 : (512 : ℝ) ≤ Real.exp 9 := by
      have := two_pow_le_exp 9
      norm_num at this
      exact this
    have hsplit : Real.exp (2 * t + 9) = Real.exp t * Real.exp t * Real.exp 9 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hεt : ε * Real.exp t = 1 := by rw [hε, ← Real.exp_add]; simp
    have hr : (r : ℝ) ≤ Real.exp t := hyp.r_le
    have hpe : 0 < Real.exp t := Real.exp_pos t
    calc 4 * (r : ℝ) ≤ 4 * Real.exp t := by linarith
      _ ≤ Real.exp t * 512 / 100 := by nlinarith
      _ = ε / 100 * (Real.exp t * Real.exp t * 512) := by
          have : ε / 100 * (Real.exp t * Real.exp t * 512) =
            (ε * Real.exp t) * Real.exp t * 512 / 100 := by ring
          rw [this, hεt]; ring
      _ ≤ ε / 100 * (Real.exp t * Real.exp t * Real.exp 9) := by gcongr
      _ = ε / 100 * Real.exp (2 * t + 9) := by rw [hsplit]
      _ ≤ ε / 100 * T₀ := by gcongr
  have hθ : Real.exp (-t) * (3 / 4) ≤ ‖condMean r ω₀ G q (motionBox a' ℓ' (N 0)) -
      condMean r ω₀ G q (motionBox a' ℓ' (N 1))‖ := by
    have := hω
    rw [hcm 0, hcm 1] at this
    rw [← hε]
    linarith
  -- step 4: a single vertical mode
  have hGl := obsRegular_slice_lipschitz D (hyp.obs ω₀) hu₀
  have hGb : ∀ x, ‖G x‖ ≤ 1 := fun x => (hyp.obs ω₀).1 _ hu₀ x
  obtain ⟨η, Fχ, hη, hchar, hlip, hbF, hlow⟩ := vertical_mode_step D ht2 hyp.geometry G hGl hGb r ω₀ q
    (motionBox a' ℓ' (N 0)) (motionBox a' ℓ' (N 1)) hθ
  set B : ℝ := verticalDecompositionBudget (t + 4) with hB
  have hB0 : 0 ≤ B := verticalDecompositionBudget_nonneg (by linarith)
  have hBle : B ≤ (t + 4 + C₁) ^ C₁ := hbud (t + 4) (by linarith)
  have hXB := const_bounds C₁ hC₁ ht2 hBle
  set c₀ := condMean r ω₀ Fχ q (motionBox a' ℓ' (N 0)) with hc₀
  set c₁ := condMean r ω₀ Fχ q (motionBox a' ℓ' (N 1)) with hc₁
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin 2, ‖c₀ - c₁‖ / 2 ≤ ‖condMean r ω₀ Fχ q (motionBox a' ℓ' (N b₀))‖ := by
    have htri := norm_sub_le c₀ c₁
    by_cases h : ‖c₀ - c₁‖ / 2 ≤ ‖c₀‖
    · exact ⟨0, h⟩
    · exact ⟨1, by push Not at h; linarith⟩
  refine ⟨a', ℓ', ω₀, η, Fχ, ‖c₀ - c₁‖, b₀, hint1, hint2, hint3, ?_, hchar, ?_, ?_, le_rfl, hb₀⟩
  · intro i
    exact (hη i).trans (by linarith [hXB.1])
  · exact obsRegular_const_of_lipschitz D (Real.exp_pos t).le
      (Real.exp_le_exp.mpr (by linarith [hXB.1])) hbF hlip
  · refine le_trans ?_ hlow
    have e1 : Real.exp (-X) ≤ Real.exp (-(t + 1 + B)) := Real.exp_le_exp.mpr (by linarith [hXB.1])
    have e2 : Real.exp (-(t + 1 + B)) = ε * Real.exp (-1) * Real.exp (-B) := by
      rw [hε, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e3 := exp_neg_one_le
    have hBp : 0 < Real.exp (-B) := Real.exp_pos _
    refine e1.trans ?_
    rw [e2]
    have : ε * Real.exp (-1) ≤ ε / 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hBp.le

end Main

end W62A

/-- `NS/cert:motion#base-and-residue`, step: freeze `v₀/S` on one of `⌈100 e^{2t}⌉` parts `I'` of `I₀`,
fix a common residue `ω₀` and a single vertical mode. -/
theorem motion_residue_mode (s : ℕ) (hs : 1 ≤ s) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (t : ℝ) (q : AMap D.filtration) (S T₀ : ℕ)
      (a₀ : ℤ) (ℓ₀ r : ℕ) (F : (Var → ZMod r) → ℝ → D.Space → ℂ) (N : Fin 2 → Fin 2 → ℕ),
      MotionHyp D t q S T₀ a₀ ℓ₀ r F N → Real.exp ((t + C) ^ C) ≤ T₀ →
      ∃ (a' : ℤ) (ℓ' : ℕ) (ω₀ : Var → ZMod r) (η : L →ₗ[ℚ] ℚ) (Fχ : D.Space → ℂ) (ρ : ℝ) (b₀ : Fin 2),
        a₀ ≤ a' ∧ a' + ℓ' ≤ a₀ + ℓ₀ ∧
        ℓ₀ ≤ ℓ' * ⌈100 * Real.exp (2 * t)⌉₊ + ⌈100 * Real.exp (2 * t)⌉₊ ∧
        (∀ i, rationalLogHeight (η (D.basis i)) ≤ (t + C) ^ C) ∧
        (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
          Fχ (z • x) = CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * Fχ x) ∧
        ObsRegular D (Real.exp ((t + C) ^ C)) (fun _ => Fχ) ∧
        Real.exp (-(t + C) ^ C) ≤ ρ ∧
        ρ ≤ ‖condMean r ω₀ Fχ q (motionBox a' ℓ' (N 0)) - condMean r ω₀ Fχ q (motionBox a' ℓ' (N 1))‖ ∧
        ρ / 2 ≤ ‖condMean r ω₀ Fχ q (motionBox a' ℓ' (N b₀))‖ := by
  have _ := hs
  obtain ⟨C₁, hC₁, hbud⟩ := exists_verticalDecompositionBudget_bound
  refine ⟨C₁ + 5, by omega, ?_⟩
  intro L _ _ d _ _ _ _ D t q S T₀ a₀ ℓ₀ r F N hyp hT
  exact W62A.residue_mode_aux C₁ hC₁ hbud D t q S T₀ a₀ ℓ₀ r F N hyp hT

end MultilinearJumps.Nilseq

end
