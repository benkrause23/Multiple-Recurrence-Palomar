module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import MultipleRecurrence.Analysis.PairwiseSites

/-! # The joint law of two trials in a batch

A batch of `R` trials uses the fresh pair `(Z', Z'')` uniform on `(ZMod q)²`; trial `w` has common
difference `n_w = c + Z' + (w+1) Z''` and its own randomness `ξ_w` with law `κ(n_w, ·)`.  Two
distinct trials have the product law, and each trial has law `q⁻¹ κ(a, s)`. -/

@[expose] public section

universe v

namespace MultilinearJumps

namespace BatchTrialLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]

private theorem xi_sum2 (w : ι → Ξ → ℝ) (hw : ∀ k, ∑ s, w k s = 1) (i j : ι) (hij : i ≠ j)
    (s s' : Ξ) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ι → Ξ => ξ i = s ∧ ξ j = s'), ∏ k, w k (ξ k) =
      w i s * w j s' := by
  let P : ι → Finset Ξ := fun k => if k = i then {s} else if k = j then {s'} else Finset.univ
  have hF : Finset.univ.filter (fun ξ : ι → Ξ => ξ i = s ∧ ξ j = s') = Fintype.piFinset P := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simp [h1]
      · by_cases hk' : k = j
        · subst hk'; simp [hk, h2]
        · simp [hk, hk']
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h i
      · simpa [hij.symm] using h j
  rw [hF, ← Finset.prod_univ_sum]
  have : ∀ k, ∑ x ∈ P k, w k x =
      (if k = i then w i s else 1) * (if k = j then w j s' else 1) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [P, hij]
    · by_cases hk' : k = j
      · subst hk'; simp [P, hk]
      · simp [P, hk, hk', hw k]
  simp only [this]
  rw [Finset.prod_mul_distrib]
  simp

private theorem xi_sum1 (w : ι → Ξ → ℝ) (hw : ∀ k, ∑ s, w k s = 1) (i : ι) (s : Ξ) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ι → Ξ => ξ i = s), ∏ k, w k (ξ k) = w i s := by
  let P : ι → Finset Ξ := fun k => if k = i then {s} else Finset.univ
  have hF : Finset.univ.filter (fun ξ : ι → Ξ => ξ i = s) = Fintype.piFinset P := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P]
    constructor
    · intro h1 k
      by_cases hk : k = i
      · subst hk; simp [h1]
      · simp [hk]
    · intro h
      simpa using h i
  rw [hF, ← Finset.prod_univ_sum]
  have : ∀ k, ∑ x ∈ P k, w k x = (if k = i then w i s else 1) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [P]
    · simp [P, hk, hw k]
  simp only [this]
  simp

end BatchTrialLaw

open BatchTrialLaw

theorem batch_trial_pair_law {q : ℕ} [Fact q.Prime] {R : ℕ} (hRq : R < q) (c : ZMod q)
    {Ξ : Type v} [Fintype Ξ] [DecidableEq Ξ] (κ : ZMod q → Ξ → ℝ) (hκ1 : ∀ n, ∑ s, κ n s = 1)
    {w w' : Fin R} (hww : w ≠ w') (a a' : ZMod q) (s s' : Ξ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : (ZMod q × ZMod q) × (Fin R → Ξ) ↦
        c + ω.1.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2 = a ∧ ω.2 w = s ∧
        c + ω.1.1 + (((w' : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2 = a' ∧ ω.2 w' = s'),
      ((q : ℝ)⁻¹) ^ 2 * ∏ w₀ : Fin R,
        κ (c + ω.1.1 + (((w₀ : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2) (ω.2 w₀) =
      ((q : ℝ)⁻¹ * κ a s) * ((q : ℝ)⁻¹ * κ a' s') := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have key : ∀ YZ : ZMod q × ZMod q,
      (∑ ξ : Fin R → Ξ,
        if c + YZ.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a ∧ ξ w = s ∧
            c + YZ.1 + (((w' : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a' ∧ ξ w' = s' then
          ((q : ℝ)⁻¹) ^ 2 * ∏ w₀ : Fin R,
            κ (c + YZ.1 + (((w₀ : ℕ) + 1 : ℕ) : ZMod q) * YZ.2) (ξ w₀) else 0) =
      if c + YZ.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a ∧
          c + YZ.1 + (((w' : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a' then
        ((q : ℝ)⁻¹) ^ 2 * (κ a s * κ a' s') else 0 := by
    intro YZ
    by_cases h : c + YZ.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a ∧
        c + YZ.1 + (((w' : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a'
    · simp only [h.1, h.2, and_self, ite_true, true_and]
      rw [← Finset.sum_filter, ← Finset.mul_sum,
        xi_sum2 (fun (w₀ : Fin R) s => κ (c + YZ.1 + (((w₀ : ℕ) + 1 : ℕ) : ZMod q) * YZ.2) s)
          (fun _ => hκ1 _) w w' hww s s', h.1, h.2]
    · simp only [h, ite_false]
      apply Finset.sum_eq_zero
      intro ξ _
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨h1, _, h2, _⟩
      exact absurd ⟨h1, h2⟩ h
  simp only [key]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard := card_batch_pair hRq c (v := (w : ℕ) + 1) (v' := (w' : ℕ) + 1)
    (by have := w.is_lt; omega) (by have := w'.is_lt; omega)
    (fun h => hww (Fin.ext (by omega))) a a'
  rw [hcard]
  have hq : (q : ℝ) ≠ 0 := by
    have := (Fact.out : q.Prime).pos
    exact_mod_cast this.ne'
  push_cast
  field_simp

theorem batch_trial_law {q : ℕ} [NeZero q] {R : ℕ} (c : ZMod q)
    {Ξ : Type v} [Fintype Ξ] [DecidableEq Ξ] (κ : ZMod q → Ξ → ℝ) (hκ1 : ∀ n, ∑ s, κ n s = 1)
    (w : Fin R) (a : ZMod q) (s : Ξ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : (ZMod q × ZMod q) × (Fin R → Ξ) ↦
        c + ω.1.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2 = a ∧ ω.2 w = s),
      ((q : ℝ)⁻¹) ^ 2 * ∏ w₀ : Fin R,
        κ (c + ω.1.1 + (((w₀ : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2) (ω.2 w₀) =
      (q : ℝ)⁻¹ * κ a s := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have key : ∀ YZ : ZMod q × ZMod q,
      (∑ ξ : Fin R → Ξ,
        if c + YZ.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a ∧ ξ w = s then
          ((q : ℝ)⁻¹) ^ 2 * ∏ w₀ : Fin R,
            κ (c + YZ.1 + (((w₀ : ℕ) + 1 : ℕ) : ZMod q) * YZ.2) (ξ w₀) else 0) =
      if c + YZ.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a then
        ((q : ℝ)⁻¹) ^ 2 * κ a s else 0 := by
    intro YZ
    by_cases h : c + YZ.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a
    · simp only [h, true_and, ite_true]
      rw [← Finset.sum_filter, ← Finset.mul_sum,
        xi_sum1 (fun (w₀ : Fin R) s => κ (c + YZ.1 + (((w₀ : ℕ) + 1 : ℕ) : ZMod q) * YZ.2) s)
          (fun _ => hκ1 _) w s, h]
    · simp only [h, false_and, ite_false]
      exact Finset.sum_const_zero
  simp only [key]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun YZ : ZMod q × ZMod q =>
      c + YZ.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * YZ.2 = a)).card = q := by
    have h0 : (Finset.univ : Finset (ZMod q)).card = q := by simp [ZMod.card]
    refine Eq.trans ?_ h0
    apply Finset.card_nbij' (fun YZ => YZ.2)
      (fun Z => (a - c - (((w : ℕ) + 1 : ℕ) : ZMod q) * Z, Z))
    · intro YZ _; simp
    · intro Z _; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; ring
    · intro YZ hYZ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hYZ
      ext
      · simp only; rw [← hYZ]; ring
      · rfl
    · intro Z _; rfl
  rw [hcard]
  have hq : (q : ℝ) ≠ 0 := by
    have := NeZero.pos q
    exact_mod_cast this.ne'
  field_simp

end MultilinearJumps

end
