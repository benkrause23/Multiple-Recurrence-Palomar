module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.CyclicApproxNorms
public import MultipleRecurrence.Paper.CyclicApproxDuality
public import MultipleRecurrence.Paper.CyclicApproxSample
public import MultipleRecurrence.Tests.Basic

/-! # Lemma `cyclicapprox`: the assembly with explicit parameters
Paper `sources/Multilinear_Jumps_Standalone.tex`, lines 661–681. The duality step gives a point of
`𝒦 ∩ 𝒰`; it is approximated by a convex combination of atoms and then by an average of `K`
sampled atoms. The `L^r` error is controlled by the mean-square error and the pointwise bound. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace CyclicApprox

variable {n : ℕ} [NeZero n]

/-- The restrictions to `ZMod n` of the tests `Nils_d(Q)`. -/
def tests (n d : ℕ) (Q : ℝ) : Set (ZMod n → ℝ) :=
  {t | ∃ ψ ∈ Nils d Q, t = fun y : ZMod n => ψ (y.val : ℤ)}

lemma decode_atom {d : ℕ} {B Q q : ℝ} (hq2 : 2 ≤ q) (hQq : Q ≤ q) {p : P n}
    (hp : p ∈ atoms B (tests n d Q)) :
    ∃ (ε : ℝ) (ψ : ℤ → ℝ), ψ ∈ Nils d q ∧ |ε| ≤ 1 ∧
      p = (fun y : ZMod n => ε * (B * ψ (y.val : ℤ)),
        fun y : ZMod n => |ε| * (B * ψ (y.val : ℤ))) := by
  rcases hp with rfl | ⟨t, ⟨ψ, hψ, rfl⟩, ε, hε, rfl⟩
  · refine ⟨0, fun _ => 0, Nils.mono ((Nils_zero_iff hq2).2 ⟨0, le_rfl, zero_le_one, rfl⟩)
      (Nat.zero_le d) le_rfl, by simp, ?_⟩
    ext y <;> simp
  · have h1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    exact ⟨ε, ψ, Nils.mono hψ le_rfl hQq, h1.le, by rw [h1]; ext y <;> simp⟩

lemma sampling_params {B₁ δ r K : ℝ} (hB₁ : 1 ≤ B₁) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hr : 2 ≤ r)
    (hK : 2 * (B₁ / δ) ^ r ≤ K) :
    2 * B₁ ^ 2 / K ≤ δ ^ 2 ∧ 2 * B₁ ^ 2 / K * B₁ ^ (r - 2) ≤ δ ^ r := by
  have hB0 : 0 < B₁ := by linarith
  have hx : 1 ≤ B₁ / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hX : 0 < (B₁ / δ) ^ r := Real.rpow_pos_of_pos (by linarith) _
  have hKpos : 0 < K := by linarith
  have h2 : (B₁ / δ) ^ (2 : ℝ) ≤ (B₁ / δ) ^ r := Real.rpow_le_rpow_of_exponent_le hx hr
  rw [Real.rpow_two, div_pow] at h2
  have hrpow : (B₁ / δ) ^ r = B₁ ^ r / δ ^ r := Real.div_rpow hB0.le hδ0.le r
  have hδr : 0 < δ ^ r := Real.rpow_pos_of_pos hδ0 r
  have hBr : 0 < B₁ ^ r := Real.rpow_pos_of_pos hB0 r
  constructor
  · rw [div_le_iff₀ hKpos]
    have h3 : 2 * B₁ ^ 2 / δ ^ 2 ≤ K := by rw [mul_div_assoc]; linarith
    have h6 := (div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).1 h3
    linarith
  · have h4 : B₁ ^ 2 * B₁ ^ (r - 2) = B₁ ^ r := by
      rw [← Real.rpow_two, ← Real.rpow_add hB0]; congr 1; ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
    have h5 : 2 * B₁ ^ 2 * B₁ ^ (r - 2) = 2 * B₁ ^ r := by rw [mul_assoc, h4]
    rw [h5]
    rw [hrpow, mul_div_assoc', div_le_iff₀ hδr] at hK
    nlinarith

lemma K_bound {Q q δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hr : 2 ≤ r)
    (hq : 2 + (max Q 0 + δ⁻¹) * r ≤ q) :
    2 * (max (Real.exp Q) 1 / δ) ^ r + 1 ≤ Real.exp q := by
  have hB1 : 1 ≤ max (Real.exp Q) 1 := le_max_right _ _
  have hx : 1 ≤ max (Real.exp Q) 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hX1 : 1 ≤ (max (Real.exp Q) 1 / δ) ^ r := Real.one_le_rpow hx (by linarith)
  have hle : max (Real.exp Q) 1 / δ ≤ Real.exp (max Q 0 + δ⁻¹) := by
    rw [Real.exp_add]
    have h1 : max (Real.exp Q) 1 ≤ Real.exp (max Q 0) := by
      refine max_le (Real.exp_le_exp.2 (le_max_left _ _)) ?_
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (le_max_right _ _)
    have h2 : δ⁻¹ ≤ Real.exp δ⁻¹ := by linarith [Real.add_one_le_exp δ⁻¹]
    rw [div_eq_mul_inv]
    exact mul_le_mul h1 h2 (inv_nonneg.2 hδ0.le) (Real.exp_pos _).le
  have h3 : (max (Real.exp Q) 1 / δ) ^ r ≤ Real.exp ((max Q 0 + δ⁻¹) * r) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by linarith) hle (by linarith)
  have h4 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc 2 * (max (Real.exp Q) 1 / δ) ^ r + 1 ≤ 3 * Real.exp ((max Q 0 + δ⁻¹) * r) := by linarith
    _ ≤ Real.exp 2 * Real.exp ((max Q 0 + δ⁻¹) * r) := by gcongr
    _ = Real.exp (2 + (max Q 0 + δ⁻¹) * r) := (Real.exp_add _ _).symm
    _ ≤ Real.exp q := Real.exp_le_exp.2 hq

lemma avgNorm_abs (s : ℝ) (f : ZMod n → ℝ) :
    avgNorm Finset.univ s (fun y => |f y|) = avgNorm Finset.univ s f := by
  simp [avgNorm]

/-- Lemma `cyclicapprox`, with explicit parameters: the near-dual function `D` is approximated by
`K` sampled tests. -/
theorem approx_main (d : ℕ) {w r a δ Q q : ℝ} (hw1 : 1 < w) (hw2 : w < 2) (hr : 2 ≤ r)
    (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hq2 : 2 ≤ q) (hQq : Q ≤ q)
    (hKq : 2 * (max (Real.exp Q) 1 / δ) ^ r + 1 ≤ Real.exp q)
    (hBq : max (Real.exp Q) 1 ≤ Real.exp q)
    (D : ZMod n → ℝ) (hD : ∀ y, |D y| ≤ 1)
    (hU : ∀ F W : ZMod n → ℝ, (∀ y, 0 ≤ W y) →
      avgNorm Finset.univ (Real.conjExponent r) W ≤ 1 →
      avgNorm Finset.univ (Real.conjExponent w) F ≤ 1 →
      (∀ ψ ∈ Nils d Q, |ex fun y : ZMod n => F y * ψ (y.val : ℤ)| ≤
        a * ex (fun y : ZMod n => W y * ψ (y.val : ℤ)) + (Real.exp Q)⁻¹) →
      |ex fun y => F y * D y| ≤ δ) :
    ∃ (K : ℕ) (cf : Fin K → ℝ) (ψ : Fin K → ℤ → ℝ),
      (K : ℝ) ≤ Real.exp q ∧ (∀ ν, ψ ν ∈ Nils d q) ∧ ∑ ν, |cf ν| ≤ Real.exp q ∧
      avgNorm Finset.univ w (fun y : ZMod n => D y - ∑ ν, cf ν * ψ ν (y.val : ℤ)) ≤ 3 * δ ∧
      avgNorm Finset.univ r (fun y : ZMod n => ∑ ν, |cf ν| * ψ ν (y.val : ℤ)) ≤ a⁻¹ + 2 * δ := by
  classical
  have hr1 : 1 < r := by linarith
  have hw0 : 0 < w := by linarith
  have hr0 : 0 < r := by linarith
  set B := Real.exp Q with hBdef
  have hB : 0 < B := Real.exp_pos Q
  set B₁ := max B 1 with hB₁def
  have hB₁1 : 1 ≤ B₁ := le_max_right _ _
  have hBB₁ : B ≤ B₁ := le_max_left _ _
  have hT : ∀ t ∈ tests n d Q, ∀ y, 0 ≤ t y ∧ t y ≤ 1 := by
    rintro t ⟨ψ, hψ, rfl⟩ y
    exact Nils.mem_Icc hψ _
  have hU' : ∀ F W : ZMod n → ℝ, (∀ y, 0 ≤ W y) →
      avgNorm Finset.univ (Real.conjExponent r) W ≤ 1 →
      avgNorm Finset.univ (Real.conjExponent w) F ≤ 1 →
      (∀ t ∈ tests n d Q, |ex fun y => F y * t y| ≤ a * ex (fun y => W y * t y) + B⁻¹) →
      |ex fun y => F y * D y| ≤ δ := by
    intro F W hW hWn hFn htest
    refine hU F W hW hWn hFn ?_
    intro ψ hψ
    exact htest _ ⟨ψ, hψ, rfl⟩
  obtain ⟨x₀, hx₀K, hx₀U⟩ := exists_mem_inter hw1 hr1 ha hδ hB (tests n d Q) hT D hD hU'
  obtain ⟨z', hz', hdist⟩ := Metric.mem_closure_iff.1 hx₀K δ hδ
  have hz'dist : dist x₀ z' < δ := hdist
  have hc1 : ∀ g, |x₀.1 g - z'.1 g| ≤ δ := by
    intro g
    have h1 : dist (x₀.1 g) (z'.1 g) ≤ dist x₀.1 z'.1 := dist_le_pi_dist x₀.1 z'.1 g
    have h2 : dist x₀.1 z'.1 ≤ dist x₀ z' := by rw [Prod.dist_eq]; exact le_max_left _ _
    rw [← Real.dist_eq]; linarith
  have hc2 : ∀ g, |x₀.2 g - z'.2 g| ≤ δ := by
    intro g
    have h1 : dist (x₀.2 g) (z'.2 g) ≤ dist x₀.2 z'.2 := dist_le_pi_dist x₀.2 z'.2 g
    have h2 : dist x₀.2 z'.2 ≤ dist x₀ z' := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [← Real.dist_eq]; linarith
  have hz'box : z' ∈ box n B := convexHull_atoms_subset_box hB.le hT hz'
  rw [mem_box] at hz'box
  -- the number of samples
  set K : ℕ := ⌈2 * (B₁ / δ) ^ r⌉₊ with hKdef
  have hXpos : 0 < (B₁ / δ) ^ r := Real.rpow_pos_of_pos (by positivity) _
  have hKge : 2 * (B₁ / δ) ^ r ≤ K := Nat.le_ceil _
  have hKpos : 0 < K := Nat.ceil_pos.2 (by positivity)
  have hKle : (K : ℝ) ≤ Real.exp q := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (B₁ / δ) ^ r)
    linarith
  obtain ⟨hpar1, hpar2⟩ := sampling_params hB₁1 hδ hδ1 hr hKge
  have hS : ∀ p ∈ atoms B (tests n d Q), (∀ g, |p.1 g| ≤ B₁) ∧ (∀ g, |p.2 g| ≤ B₁) := by
    intro p hp
    have := (mem_box.1 (atoms_subset_box hB.le hT hp))
    exact ⟨fun g => (this.1 g).trans hBB₁, fun g => by
      rw [abs_of_nonneg (this.2 g).1]; exact (this.2 g).2.trans hBB₁⟩
  obtain ⟨s, hs, c1, c2⟩ := exists_sample (S := atoms B (tests n d Q)) (by linarith) hS hz' K hKpos
  choose ε ψ hψ hε hsε using fun i => decode_atom (d := d) (B := B) hq2 hQq (hs i)
  set cf : Fin K → ℝ := fun i => ε i * B / K with hcf
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hcfabs : ∀ i, |cf i| = |ε i| * B / K := by
    intro i
    simp only [hcf, abs_div, abs_mul, abs_of_pos hB, abs_of_pos hKr]
  have hψ01 : ∀ i (y : ZMod n), 0 ≤ ψ i (y.val : ℤ) ∧ ψ i (y.val : ℤ) ≤ 1 := fun i y =>
    Nils.mem_Icc (hψ i) _
  -- coordinates of the average
  have hav1 : ∀ g, (((K : ℝ)⁻¹ • ∑ i, s i).1 g) = ∑ i, cf i * ψ i (g.val : ℤ) := by
    intro g
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Finset.sum_apply]
    simp only [hsε, hcf]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have hav2 : ∀ g, (((K : ℝ)⁻¹ • ∑ i, s i).2 g) = ∑ i, |cf i| * ψ i (g.val : ℤ) := by
    intro g
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Prod.snd_sum, Finset.sum_apply]
    simp only [hsε, hcfabs]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have hG2nonneg : ∀ g : ZMod n, 0 ≤ ∑ i, |cf i| * ψ i (g.val : ℤ) := fun g =>
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hψ01 i g).1
  have hG2le : ∀ g : ZMod n, ∑ i, |cf i| * ψ i (g.val : ℤ) ≤ B₁ := by
    intro g
    calc ∑ i, |cf i| * ψ i (g.val : ℤ) ≤ ∑ i : Fin K, B / K := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hcfabs]
          calc |ε i| * B / K * ψ i (g.val : ℤ) ≤ 1 * B / K * 1 := by
                have := hε i
                have h0 := (hψ01 i g).1
                have h1 := (hψ01 i g).2
                gcongr
            _ = B / K := by ring
      _ = B := by simp [Finset.sum_const, Finset.card_univ]; field_simp
      _ ≤ B₁ := hBB₁
  refine ⟨K, cf, ψ, hKle, hψ, ?_, ?_, ?_⟩
  · calc ∑ i, |cf i| ≤ ∑ i : Fin K, B / K := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hcfabs]
          have := hε i
          calc |ε i| * B / K ≤ 1 * B / K := by gcongr
            _ = B / K := by ring
      _ = B := by simp [Finset.sum_const, Finset.card_univ]; field_simp
      _ ≤ Real.exp q := (le_max_left _ _).trans hBq
  · -- the `L^w` error
    have e1 : avgNorm Finset.univ w (fun g => z'.1 g - ∑ i, cf i * ψ i (g.val : ℤ)) ≤ δ := by
      rw [avgNorm_sub_comm]
      refine avgNorm_le_of_sq hw0 hw2.le hδ.le ?_
      simp only [← hav1]
      exact c1.trans hpar1
    have e2 : avgNorm Finset.univ w (fun g => x₀.1 g - z'.1 g) ≤ δ :=
      avgNorm_le_const hw0 hδ.le hc1
    have e3 : avgNorm Finset.univ w (fun g => D g - x₀.1 g) ≤ δ := by
      rw [avgNorm_sub_comm]; exact hx₀U.1
    have hsplit : (fun g => D g - ∑ i, cf i * ψ i (g.val : ℤ)) =
        fun g => (D g - x₀.1 g) + ((x₀.1 g - z'.1 g) +
          (z'.1 g - ∑ i, cf i * ψ i (g.val : ℤ))) := by
      funext g; ring
    rw [hsplit]
    refine (avgNorm_add_le' (by linarith) _ _).trans ?_
    have := avgNorm_add_le' (n := n) (s := w) (by linarith) (fun g => x₀.1 g - z'.1 g)
      (fun g => z'.1 g - ∑ i, cf i * ψ i (g.val : ℤ))
    linarith
  · -- the `L^r` bound
    have f1 : avgNorm Finset.univ r
        (fun g => (∑ i, |cf i| * ψ i (g.val : ℤ)) - z'.2 g) ≤ δ := by
      refine avgNorm_le_of_sq_of_bdd (B := B₁) hr hδ.le (fun g => ?_) ?_
      · rw [abs_le]
        have h1 := hG2nonneg g
        have h2 := hG2le g
        have h3 := (hz'box.2 g).1
        have h4 := (hz'box.2 g).2
        constructor <;> linarith
      · simp only [← hav2]
        calc _ ≤ 2 * B₁ ^ 2 / K * B₁ ^ (r - 2) := by gcongr
          _ ≤ δ ^ r := hpar2
    have f2 : avgNorm Finset.univ r (fun g => z'.2 g - x₀.2 g) ≤ δ :=
      avgNorm_le_const hr0 hδ.le fun g => by rw [abs_sub_comm]; exact hc2 g
    have f3 : avgNorm Finset.univ r
        (fun g => (∑ i, |cf i| * ψ i (g.val : ℤ)) - x₀.2 g) ≤ δ + δ := by
      have hsplit : (fun g => (∑ i, |cf i| * ψ i (g.val : ℤ)) - x₀.2 g) =
          fun g => ((∑ i, |cf i| * ψ i (g.val : ℤ)) - z'.2 g) + (z'.2 g - x₀.2 g) := by
        funext g; ring
      rw [hsplit]
      exact (avgNorm_add_le' (by linarith) _ _).trans (add_le_add f1 f2)
    have hpt : ∀ g, |∑ i, |cf i| * ψ i (g.val : ℤ)| ≤
        abs (max (x₀.2 g) 0 + |(∑ i, |cf i| * ψ i (g.val : ℤ)) - x₀.2 g|) := by
      intro g
      have h0 := hG2nonneg g
      rw [abs_of_nonneg h0, abs_of_nonneg (add_nonneg (le_max_right _ _) (abs_nonneg _))]
      have := le_abs_self ((∑ i, |cf i| * ψ i (g.val : ℤ)) - x₀.2 g)
      have := le_max_left (x₀.2 g) 0
      linarith
    refine (avgNorm_mono hr0 hpt).trans ((avgNorm_add_le' (by linarith) _ _).trans ?_)
    rw [avgNorm_abs]
    have := hx₀U.2
    linarith

end CyclicApprox

end MultilinearJumps

end
