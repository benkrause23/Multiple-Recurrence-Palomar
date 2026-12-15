module

public import MultipleRecurrence.Paper.TwoMarksN4
public import MultipleRecurrence.Paper.TwoMarksNorm

/-! # Lemma `twomarks`, part (1): the marked indices and the small remainder

Paper `sources/Multilinear_Jumps_Standalone.tex`, proof of Lemma `twomarks` (lines 877-896):
`J_τ` is the set
of scales whose normalized oscillation has mean at least `e^{-ℓ₀}`; there are polynomially many, and
the remaining means sum to at most `e^{-Λ}` (layer-cake over the levels `ℓ ≥ ℓ₀`). -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace TwoMarksProof


variable {m : ℕ} {q Λ : ℝ} {κ : ℕ}

/-- The complexity `p₀` of the normalized tests. -/
noncomputable def p0def (C3 : ℕ) (q Λ : ℝ) (κ : ℕ) : ℝ :=
  (2 + max 2 (max q ((2 + Λ) ^ κ))) ^ C3

/-- The level `ℓ₀` defining the marked indices. -/
noncomputable def ell0def (C3 m : ℕ) (q Λ : ℝ) (κ : ℕ) : ℕ :=
  ⌈2 * (p0def C3 q Λ κ + m * q + Λ + 2)⌉₊

theorem p0def_nonneg (C3 : ℕ) (q Λ : ℝ) (κ : ℕ) : 0 ≤ p0def C3 q Λ κ := by
  unfold p0def
  have : (2 : ℝ) ≤ max 2 (max q ((2 + Λ) ^ κ)) := le_max_left _ _
  positivity

theorem exp_poly (m e : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ ℓ : ℝ, 0 ≤ ℓ →
    (5 * ℓ + m + 16) ^ e ≤ A * Real.exp (ℓ / 2) := by
  refine ⟨10 ^ e * (e.factorial : ℝ) * Real.exp (((m : ℝ) + 16) / 10), by positivity,
    fun ℓ hℓ => ?_⟩
  set x : ℝ := ℓ / 2 + ((m : ℝ) + 16) / 10 with hx
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx0 : 0 ≤ x := by positivity
  have h1 := Real.pow_div_factorial_le_exp x hx0 e
  have hfac : (0 : ℝ) < e.factorial := by exact_mod_cast e.factorial_pos
  rw [div_le_iff₀ hfac] at h1
  have h2 : 5 * ℓ + m + 16 = 10 * x := by rw [hx]; ring
  rw [h2, mul_pow]
  have h3 : Real.exp x = Real.exp (ℓ / 2) * Real.exp (((m : ℝ) + 16) / 10) := by
    rw [hx, Real.exp_add]
  rw [h3] at h1
  calc 10 ^ e * x ^ e ≤
        10 ^ e * (Real.exp (ℓ / 2) * Real.exp (((m : ℝ) + 16) / 10) * e.factorial) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- The first point of `A⁺`. -/
def plusStart (b : Fin m → ℤ) (s : ℤ) (R : ℕ) : ℤ :=
  s - (10 + 10 * (Paper.bStar b : ℤ)) * 2 ^ R

/-- The number of points of `A⁺`. -/
def plusLen (b : Fin m → ℤ) (R : ℕ) : ℕ := (21 + 20 * Paper.bStar b) * 2 ^ R

theorem plusInterval_eq (b : Fin m → ℤ) (s : ℤ) (R : ℕ) :
    plusInterval b s R = Finset.Ico (plusStart b s R) (plusStart b s R + plusLen b R) := by
  ext y
  simp only [plusInterval, plusStart, plusLen, Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem plusLen_pos (b : Fin m → ℤ) (R : ℕ) : 0 < plusLen b R := by
  unfold plusLen; positivity

theorem two_pow_le_plusLen (b : Fin m → ℤ) (R : ℕ) : 2 ^ R ≤ plusLen b R := by
  unfold plusLen
  nlinarith [Nat.zero_le (Paper.bStar b), Nat.one_le_two_pow (n := R)]

theorem card_plusInterval (b : Fin m → ℤ) (s : ℤ) (R : ℕ) :
    (plusInterval b s R).card = plusLen b R := by
  rw [plusInterval_eq]; simp


/-- The mean over `A⁺` of the normalized oscillation `δ_{τ,k}`. -/
noncomputable def meanOsc (b : Fin m → ℤ) (S : Summands m q Λ κ) (s : ℤ) (R : ℕ)
    (τ : LabelTuple S.Ω) (k : ℕ) : ℝ :=
  (plusLen b R : ℝ)⁻¹ * ∑ y ∈ Finset.Ico (plusStart b s R) (plusStart b s R + plusLen b R),
    scaleOsc (slopeLists b) (normTest S) (2 ^ R) τ k y

theorem meanOsc_nonneg (b : Fin m → ℤ) (S : Summands m q Λ κ) (s : ℤ) (R : ℕ)
    (τ : LabelTuple S.Ω) (k : ℕ) : 0 ≤ meanOsc b S s R τ k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => scaleOsc_nonneg _ _ _ _ _ _)

open Classical in
/-- The marked indices `J_τ`. -/
noncomputable def markSet (C3 : ℕ) (b : Fin m → ℤ) (S : Summands m q Λ κ) (s : ℤ) (R : ℕ)
    (τ : LabelTuple S.Ω) : Finset ℕ :=
  if (∃ i, (τ i).isSome) then (Finset.range (R + 1)).filter
    (fun k => Real.exp (-(ell0def C3 m q Λ κ : ℝ)) ≤ meanOsc b S s R τ k) else ∅

theorem marksSmall_core {C3 C4 : ℕ}
    (hC3 : ∀ (s : ℕ) (p : ℝ), 2 ≤ p → ∀ F : Fin 3 → ℤ → ℝ, (∀ i, F i ∈ Nils s p) →
      (fun n => ∏ i, F i n) ∈ Nils s ((2 + p) ^ C3))
    (hm : 2 ≤ m) (b : Fin m → ℤ) (hS : SepBody (m - 1) m (slopeLists b) C4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q Λ : ℝ) (κ : ℕ) (S : Summands m q Λ κ), 2 ≤ q → 0 ≤ Λ →
      ∀ (s : ℤ) (R : ℕ) (τ : LabelTuple S.Ω), (∃ i, (τ i).isSome) →
      ((markSet C3 b S s R τ).card : ℝ) ≤
        nbound C4 m (p0def C3 q Λ κ + 4 * (ell0def C3 m q Λ κ : ℝ) + m + 10) ∧
      ((2 ^ R : ℕ) : ℝ)⁻¹ * ∑ y ∈ plusInterval b s R,
        ∑ k ∈ Finset.range (R + 1) \ markSet C3 b S s R τ,
          scaleOsc (slopeLists b) S.h (2 ^ R) τ k y ≤ A * Real.exp (-Λ) := by
  obtain ⟨e, he⟩ := nbound_polyB C4 m
  obtain ⟨A', hA'0, hA'⟩ := exp_poly m e
  refine ⟨(21 + 20 * (Paper.bStar b : ℝ)) * 3 * A', by positivity, ?_⟩
  intro q Λ κ S hq hΛ s R τ hτ
  set p0 := p0def C3 q Λ κ with hp0
  set ℓ0 := ell0def C3 m q Λ κ with hℓ0
  have hp0nn : 0 ≤ p0 := p0def_nonneg C3 q Λ κ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hℓ0ge : 2 * (p0 + m * q + Λ + 2) ≤ (ℓ0 : ℝ) := Nat.le_ceil _
  have hψ : ∀ i u, normTest S i u ∈ Nils (m - 1) p0 := fun i u => normTest_mem hC3 hm S i u
  have hmark : markSet C3 b S s R τ = (Finset.range (R + 1)).filter
      (fun k => Real.exp (-(ℓ0 : ℝ)) ≤ meanOsc b S s R τ k) := by
    simp only [markSet, hτ, ↓reduceIte]
    rfl
  have hcount : ∀ ℓ' : ℝ, 0 ≤ ℓ' → (((Finset.range (R + 1)).filter
      (fun k => Real.exp (-ℓ') ≤ meanOsc b S s R τ k)).card : ℝ) ≤
      nbound C4 m (p0 + 4 * ℓ' + m + 10) := fun ℓ' hℓ' =>
    count_marks_le b hS (normTest S) hp0nn hψ (normTest_nonneg S) (normTest_le_one S) R
      (plusStart b s R) (plusLen b R) (two_pow_le_plusLen b R) τ hτ hℓ'
  refine ⟨?_, ?_⟩
  · rw [hmark]
    exact hcount _ (Nat.cast_nonneg _)
  · set X := Finset.range (R + 1) \ markSet C3 b S s R τ with hX
    have hXmem : ∀ k ∈ X, meanOsc b S s R τ k < Real.exp (-(ℓ0 : ℝ)) := by
      intro k hk
      rw [hX, Finset.mem_sdiff, hmark, Finset.mem_filter] at hk
      by_contra hcon
      exact hk.2 ⟨hk.1, not_lt.1 hcon⟩
    have hlc := layer_cake X (meanOsc b S s R τ) (fun k => meanOsc_nonneg b S s R τ k) ℓ0 hXmem A'
      hA'0 (by
        intro ℓ hℓ
        have hℓR : (ℓ0 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
        have hsub : (X.filter (fun k => Real.exp (-((ℓ : ℝ) + 1)) ≤ meanOsc b S s R τ k)) ⊆
            (Finset.range (R + 1)).filter
              (fun k => Real.exp (-((ℓ : ℝ) + 1)) ≤ meanOsc b S s R τ k) := by
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          exact ⟨(Finset.mem_sdiff.1 hk.1).1, hk.2⟩
        have h1 : ((X.filter (fun k => Real.exp (-((ℓ : ℝ) + 1)) ≤ meanOsc b S s R τ k)).card : ℝ)
            ≤ nbound C4 m (p0 + 4 * ((ℓ : ℝ) + 1) + m + 10) :=
          (by exact_mod_cast Finset.card_le_card hsub : _ ≤ (((Finset.range (R + 1)).filter
            (fun k => Real.exp (-((ℓ : ℝ) + 1)) ≤ meanOsc b S s R τ k)).card : ℝ)).trans
            (hcount _ (by positivity))
        refine h1.trans ?_
        have hpℓ : p0 ≤ ℓ := by
          have : 0 ≤ (m : ℝ) * q := by positivity
          linarith
        have hnn : (0 : ℝ) ≤ p0 + 4 * ((ℓ : ℝ) + 1) + m + 10 := by positivity
        have h2 := he ⟨_, hnn⟩
        refine h2.trans ?_
        refine le_trans ?_ (hA' ℓ (Nat.cast_nonneg _))
        exact pow_le_pow_left₀ (by positivity) (by simp only; linarith) e)
    -- assemble
    set N : ℝ := (plusLen b R : ℝ) with hN
    have hNpos : 0 < N := by rw [hN]; exact_mod_cast plusLen_pos b R
    have hNeq : N = (21 + 20 * (Paper.bStar b : ℝ)) * ((2 ^ R : ℕ) : ℝ) := by
      rw [hN]; unfold plusLen; push_cast; ring
    have h2R : (0 : ℝ) < ((2 ^ R : ℕ) : ℝ) := by positivity
    rw [plusInterval_eq, Finset.sum_comm]
    have hstep : ∀ k ∈ X, ∑ y ∈ Finset.Ico (plusStart b s R) (plusStart b s R + plusLen b R),
        scaleOsc (slopeLists b) S.h (2 ^ R) τ k y ≤
        Real.exp (q * m) * (N * meanOsc b S s R τ k) := by
      intro k _
      have h1 : ∑ y ∈ Finset.Ico (plusStart b s R) (plusStart b s R + plusLen b R),
          scaleOsc (slopeLists b) S.h (2 ^ R) τ k y ≤ ∑ y ∈ Finset.Ico (plusStart b s R)
            (plusStart b s R + plusLen b R),
            Real.exp (q * m) * scaleOsc (slopeLists b) (normTest S) (2 ^ R) τ k y :=
        Finset.sum_le_sum fun y _ => scaleOsc_h_le S (by linarith) _ _ k τ y
      rw [← Finset.mul_sum] at h1
      have h2 : N * meanOsc b S s R τ k = ∑ y ∈ Finset.Ico (plusStart b s R)
          (plusStart b s R + plusLen b R), scaleOsc (slopeLists b) (normTest S) (2 ^ R) τ k y := by
        unfold meanOsc
        rw [← hN, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      rw [h2]
      exact h1
    have hsum : ∑ k ∈ X, ∑ y ∈ Finset.Ico (plusStart b s R) (plusStart b s R + plusLen b R),
        scaleOsc (slopeLists b) S.h (2 ^ R) τ k y ≤
        Real.exp (q * m) * N * ∑ k ∈ X, meanOsc b S s R τ k := by
      calc _ ≤ ∑ k ∈ X, Real.exp (q * m) * (N * meanOsc b S s R τ k) :=
            Finset.sum_le_sum hstep
        _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hexp : Real.exp (q * m) * Real.exp (-(ℓ0 : ℝ) / 2) ≤ Real.exp (-Λ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (m : ℝ) * q = q * m := by ring
      linarith
    calc ((2 ^ R : ℕ) : ℝ)⁻¹ * ∑ k ∈ X, ∑ y ∈ Finset.Ico (plusStart b s R)
          (plusStart b s R + plusLen b R), scaleOsc (slopeLists b) S.h (2 ^ R) τ k y
        ≤ ((2 ^ R : ℕ) : ℝ)⁻¹ * (Real.exp (q * m) * N * ∑ k ∈ X, meanOsc b S s R τ k) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (21 + 20 * (Paper.bStar b : ℝ)) * (Real.exp (q * m) * ∑ k ∈ X, meanOsc b S s R τ k) := by
          rw [hNeq]; field_simp
      _ ≤ (21 + 20 * (Paper.bStar b : ℝ)) *
            (Real.exp (q * m) * (3 * A' * Real.exp (-(ℓ0 : ℝ) / 2))) := by
          gcongr
      _ = (21 + 20 * (Paper.bStar b : ℝ)) * (3 * A') *
            (Real.exp (q * m) * Real.exp (-(ℓ0 : ℝ) / 2)) := by ring
      _ ≤ (21 + 20 * (Paper.bStar b : ℝ)) * (3 * A') * Real.exp (-Λ) := by
          gcongr
      _ = _ := by ring


end TwoMarksProof

end MultilinearJumps

end
