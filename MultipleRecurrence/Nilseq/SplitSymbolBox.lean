module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MultipleRecurrence.Nilseq.SymMain
public import MultipleRecurrence.Nilseq.TauQuant

/-! # Property N4 layer: `motion_split_symbol`, boxes and the probe niltest

A residue class of a box splits as an affine image `v = r x + v*` of a box in `x`
(`filter_box_eq`); the probe `v ↦ Fχ(q(v)Γ)` is a niltest (`nilOf`), and pulling it back along
`x ↦ r x + v*` is `scalarAffinePullback`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace W62B

/-- one coordinate of a residue class inside an interval: `{v ∈ [o, o+len) | v ≡ c (r)} = {r x + vs}`. -/
theorem coord_residue (r : ℕ) (hr : 1 ≤ r) (c : ZMod r) (o : ℤ) (len : ℕ) :
    ∃ (vs : ℤ) (n : ℕ), ((len : ℝ) / r - 1 ≤ n) ∧
      ∀ v : ℤ, (o ≤ v ∧ v < o + len ∧ (v : ZMod r) = c) ↔
        ∃ x : ℤ, (0 ≤ x ∧ x < n) ∧ (r : ℤ) * x + vs = v := by
  have : NeZero r := ⟨by omega⟩
  have hr0 : (0 : ℤ) < r := by exact_mod_cast hr
  set vs : ℤ := o + ((c.val : ℤ) - o) % r with hvs
  have h1 : 0 ≤ ((c.val : ℤ) - o) % r := Int.emod_nonneg _ hr0.ne'
  have h2 : ((c.val : ℤ) - o) % r < r := Int.emod_lt_of_pos _ hr0
  have hcast : (vs : ZMod r) = c := by
    have : vs = c.val + r * (-(((c.val : ℤ) - o) / r)) := by
      have := Int.emod_add_mul_ediv ((c.val : ℤ) - o) r
      rw [hvs]; linarith
    rw [this]
    simp
  set m : ℤ := o + len - vs with hm
  set q : ℤ := (m + r - 1) / r with hq
  refine ⟨vs, q.toNat, ?_, ?_⟩
  · have h3 : m + r - 1 < (q + 1) * r := Int.lt_ediv_add_one_mul_self _ hr0
    have h4 : (q : ℝ) * r ≥ m := by
      have : m ≤ q * r := by nlinarith
      exact_mod_cast this
    have h5 : (q : ℝ) ≤ (q.toNat : ℝ) := by
      have : q ≤ (q.toNat : ℤ) := Int.self_le_toNat q
      exact_mod_cast this
    have hrr : (0 : ℝ) < r := by exact_mod_cast hr
    have h6 : (m : ℝ) ≥ len - r := by
      have : m ≥ len - r := by omega
      exact_mod_cast this
    rw [sub_le_iff_le_add, div_le_iff₀ hrr]
    have h7 : (q.toNat : ℝ) * r ≥ q * r := mul_le_mul_of_nonneg_right h5 hrr.le
    nlinarith
  · intro v
    constructor
    · rintro ⟨ho, hv, hc⟩
      have hdvd : (r : ℤ) ∣ v - vs := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hc, hcast]; simp
      obtain ⟨x, hx⟩ := hdvd
      refine ⟨x, ⟨?_, ?_⟩, by linarith⟩
      · by_contra hneg
        have : x ≤ -1 := by omega
        have : (r : ℤ) * x ≤ -r := by nlinarith
        omega
      · have hlt : (r : ℤ) * x < m := by omega
        have : x + 1 ≤ q := by
          rw [hq, Int.le_ediv_iff_mul_le hr0]
          nlinarith
        omega
    · rintro ⟨x, ⟨hx0, hx1⟩, hv⟩
      subst hv
      refine ⟨?_, ?_, ?_⟩
      · nlinarith
      · have : x + 1 ≤ q := by omega
        rw [hq, Int.le_ediv_iff_mul_le hr0] at this
        nlinarith
      · push_cast
        rw [hcast]; simp

/-- a residue class of a box is an affine image of a box. -/
theorem filter_box_eq (r : ℕ) (hr : 1 ≤ r) (ω₀ : Var → ZMod r) (o : Var → ℤ) (len : Var → ℕ)
    [DecidablePred fun v : Var → ℤ => (fun i => (v i : ZMod r)) = ω₀] :
    ∃ (vs : Var → ℤ) (n : Var → ℕ), (∀ i, (len i : ℝ) / r - 1 ≤ n i) ∧
      (translatedIntegerBox o len).filter (fun v => (fun i => (v i : ZMod r)) = ω₀) =
        (integerBox n).image (fun x i => (r : ℤ) * x i + vs i) := by
  choose vs n hn hiff using fun i => coord_residue r hr (ω₀ i) (o i) (len i)
  refine ⟨vs, n, hn, ?_⟩
  ext v
  simp only [Finset.mem_filter, mem_translatedIntegerBox, Finset.mem_image, mem_integerBox]
  constructor
  · rintro ⟨hb, hc⟩
    have hc' : ∀ i, (v i : ZMod r) = ω₀ i := fun i => congrFun hc i
    have := fun i => (hiff i (v i)).mp ⟨(hb i).1, (hb i).2, hc' i⟩
    choose x hx hxv using this
    exact ⟨x, fun i => ⟨(hx i).1, (hx i).2⟩, funext hxv⟩
  · rintro ⟨x, hx, rfl⟩
    have := fun i => (hiff i _).mpr ⟨x i, hx i, rfl⟩
    exact ⟨fun i => ⟨(this i).1, (this i).2.1⟩, funext fun i => (this i).2.2⟩

theorem translatedIntegerBox_zero (n : Var → ℕ) : translatedIntegerBox (fun _ => 0) n = integerBox n := by
  ext x
  simp [mem_translatedIntegerBox, mem_integerBox]

section Nil
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

/-- the niltest `v ↦ Fχ(q(v)Γ)` -/
noncomputable def nilOf (t : ℝ) (q : AMap D.filtration) (Fχ : D.Space → ℂ)
    (h : ObsRegular D (Real.exp t) (fun _ => Fχ)) : D.Niltest (fun _ : Var => 1) where
  orbit := D.filtration.realification.polynomialOrbitOfLog q.log
      ((D.filtration.realification.mem_adaptedSubmodule _ _).mp q.coord.property)
  observable := Fχ
  normBound := 1
  lipBound := Real.toNNReal (Real.exp t)
  norm_le x := by simpa using h.1 0 (by simp) x
  lipschitz := by
    let _ := D.metricSpace
    intro x y
    have := h.2 (show ((0 : ℝ), x) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set D.Space) by simp)
      (show ((0 : ℝ), y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set D.Space) by simp)
    simpa [Prod.edist_eq] using this

theorem nilOf_eval (t : ℝ) (q : AMap D.filtration) (Fχ : D.Space → ℂ)
    (h : ObsRegular D (Real.exp t) (fun _ => Fχ)) (v : Var → ℤ) :
    (nilOf D t q Fχ h).eval v = Fχ (q.point D v) := rfl

theorem pullback_one_orbit (T : D.Niltest (fun _ : Var => 1)) :
    (T.scalarAffinePullback (1 : ℚ) (fun _ => 0)).orbit = T.orbit := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.substitute (scalarAffinePolynomial (1 : ℚ) (fun _ : Var => 0))
    T.orbit.log = T.orbit.log
  have : scalarAffinePolynomial (1 : ℚ) (fun _ : Var => (0 : ℚ)) = fun i => MvPolynomial.X i := by
    funext i; simp [scalarAffinePolynomial]
  rw [this, VectorPolynomial.substitute_X]

end Nil

end W62B

end MultilinearJumps.Nilseq

end
