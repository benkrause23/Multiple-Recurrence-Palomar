module

public import MultipleRecurrence.Paper.TwoMarksSmall
public import MultipleRecurrence.Paper.TwoMarksPropagate

/-! # Lemma `twomarks` from Property N4

Paper `sources/Multilinear_Jumps_Standalone.tex`, Lemma `twomarks` (lines 859-876) and its proof
(lines 877-902). The two parts of the lemma are proved in `TwoMarksSmall` (the marked indices, their
number, and the small remainder) and `TwoMarksPropagate` (the second assertion from the propagation
theorem); this file collects the polynomial bookkeeping of the parameters and assembles
`twoMarks_of_separation`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace TwoMarksProof


/-- The parameters `(C_*, q, K, ξ)` of Lemma `twomarks`. -/
structure Params where
  Cstar : ℝ
  q : ℝ
  K : ℝ
  ξ : ℝ
  h1 : 1 ≤ Cstar
  h2 : 2 ≤ q
  h3 : 1 ≤ K
  h4 : 0 < ξ
  h5 : ξ < 1

namespace Params

/-- `Q = 2 + q + K + ξ⁻¹`. -/
noncomputable def Q (x : Params) : ℝ := 2 + x.q + x.K + x.ξ⁻¹

/-- `Λ = C_* Q²`. -/
noncomputable def Λ (x : Params) : ℝ := x.Cstar * x.Q ^ 2

/-- `X = 2 + C_* Q`. -/
noncomputable def X (x : Params) : ℝ := 2 + x.Cstar * x.Q

theorem one_lt_inv (x : Params) : 1 < x.ξ⁻¹ := by
  rw [lt_inv_comm₀ (by norm_num) x.h4]; simpa using x.h5

theorem Q_ge (x : Params) : 6 ≤ x.Q := by
  have := x.one_lt_inv
  have := x.h2
  have := x.h3
  unfold Q; linarith

theorem Q_le_CQ (x : Params) : x.Q ≤ x.Cstar * x.Q := by
  have := x.Q_ge
  nlinarith [x.h1]

theorem X_ge (x : Params) : 8 ≤ x.X := by
  have := x.Q_le_CQ
  have := x.Q_ge
  unfold X; linarith

theorem q_le_X (x : Params) : x.q ≤ x.X := by
  have h1 := x.Q_le_CQ
  have h2 := x.one_lt_inv
  have h3 := x.h3
  have h4 : x.q ≤ x.Q := by unfold Q; linarith
  unfold X; linarith

theorem Λ_nonneg (x : Params) : 0 ≤ x.Λ := by
  have := x.Q_ge
  unfold Λ; have := x.h1; positivity

theorem Λ_le_X (x : Params) : x.Λ ≤ x.X ^ 2 := by
  have h1 := x.Q_le_CQ
  have h2 := x.Q_ge
  have h3 := x.h1
  unfold Λ X
  have : x.Cstar * x.Q ^ 2 = (x.Cstar * x.Q) * x.Q := by ring
  rw [this]
  nlinarith [mul_le_mul h1 h1 (by linarith) (by nlinarith)]

end Params

theorem hX2 : ∀ x : Params, (2 : ℝ) ≤ x.X := fun x => by linarith [x.X_ge]

theorem polyB_q : PolyB Params.X (fun x => x.q) :=
  ⟨1, fun x => by simpa using x.q_le_X⟩

theorem polyB_Λ : PolyB Params.X (fun x => x.Λ) := ⟨2, fun x => x.Λ_le_X⟩

theorem polyB_p0 (C3 κ : ℕ) : PolyB Params.X (fun x => p0def C3 x.q x.Λ κ) := by
  have h1 : PolyB Params.X (fun x => (2 + x.Λ) ^ κ) :=
    ((PolyB.const hX2 2).add hX2 polyB_Λ).pow (fun x => by have := x.Λ_nonneg; positivity) κ
  have h2 : PolyB Params.X (fun x => max x.q ((2 + x.Λ) ^ κ)) :=
    PolyB.max hX2 polyB_q h1 (fun x => by have := x.h2; linarith)
      (fun x => by have := x.Λ_nonneg; positivity)
  have h3 : PolyB Params.X (fun x => max 2 (max x.q ((2 + x.Λ) ^ κ))) :=
    PolyB.max hX2 (PolyB.const hX2 2) h2 (fun x => by norm_num)
      (fun x => le_trans (by have := x.h2; linarith) (le_max_left _ _))
  have h4 : PolyB Params.X (fun x => 2 + max 2 (max x.q ((2 + x.Λ) ^ κ))) :=
    (PolyB.const hX2 2).add hX2 h3
  exact h4.pow (fun x => by have : (2 : ℝ) ≤ max 2 (max x.q ((2 + x.Λ) ^ κ)) := le_max_left _ _
                            linarith) C3


theorem polyB_ell0 (C3 m κ : ℕ) :
    PolyB Params.X (fun x => (ell0def C3 m x.q x.Λ κ : ℝ)) := by
  have hX1 : ∀ x : Params, (1 : ℝ) ≤ x.X := fun x => by linarith [x.X_ge]
  have h1 : PolyB Params.X (fun x => p0def C3 x.q x.Λ κ + (m : ℝ) * x.q + x.Λ + 2) :=
    ((((polyB_p0 C3 κ).add hX2 ((PolyB.const hX2 (m : ℝ)).mul hX1 polyB_q
      (fun x => by have := x.h2; linarith))).add hX2 polyB_Λ).add hX2 (PolyB.const hX2 2))
  have hnn : ∀ x : Params, 0 ≤ p0def C3 x.q x.Λ κ + (m : ℝ) * x.q + x.Λ + 2 := fun x => by
    have := p0def_nonneg C3 x.q x.Λ κ
    have := x.Λ_nonneg
    have := x.h2
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    positivity
  have h2 := (PolyB.const hX2 2).mul hX1 h1 hnn
  exact PolyB.ceil hX2 h2 (fun x => by have := hnn x; positivity)

theorem polyB_p4 (C3 m κ : ℕ) :
    PolyB Params.X (fun x => p0def C3 x.q x.Λ κ + 4 * (ell0def C3 m x.q x.Λ κ : ℝ) + m + 10) := by
  have hX1 : ∀ x : Params, (1 : ℝ) ≤ x.X := fun x => by linarith [x.X_ge]
  exact ((((polyB_p0 C3 κ).add hX2 ((PolyB.const hX2 4).mul hX1 (polyB_ell0 C3 m κ)
    (fun x => Nat.cast_nonneg _))).add hX2 (PolyB.const hX2 (m : ℝ))).add hX2
    (PolyB.const hX2 10))

theorem polyB_nbound (C3 C4 m κ : ℕ) :
    PolyB Params.X (fun x => nbound C4 m
      (p0def C3 x.q x.Λ κ + 4 * (ell0def C3 m x.q x.Λ κ : ℝ) + m + 10)) := by
  obtain ⟨e, he⟩ := nbound_polyB C4 m
  have hX1 : ∀ x : Params, (1 : ℝ) ≤ x.X := fun x => by linarith [x.X_ge]
  have hnn : ∀ x : Params, 0 ≤ p0def C3 x.q x.Λ κ + 4 * (ell0def C3 m x.q x.Λ κ : ℝ) + m + 10 :=
    fun x => by
      have := p0def_nonneg C3 x.q x.Λ κ
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      positivity
  have h1 : PolyB Params.X (fun x => (2 + (p0def C3 x.q x.Λ κ + 4 * (ell0def C3 m x.q x.Λ κ : ℝ)
      + m + 10)) ^ e) :=
    ((PolyB.const hX2 2).add hX2 (polyB_p4 C3 m κ)).pow (fun x => by linarith [hnn x]) e
  refine h1.mono fun x => ?_
  exact he ⟨_, hnn x⟩

theorem polyB_prop (C3 C4 m κ : ℕ) :
    PolyB Params.X (fun x => 2 + ((p0def C3 x.q x.Λ κ + 4 * (ell0def C3 m x.q x.Λ κ : ℝ) + m + 10)
        + x.q + 1) +
        (2 + (p0def C3 x.q x.Λ κ + 4 * (ell0def C3 m x.q x.Λ κ : ℝ) + m + 10)) ^ C4) := by
  have hnn : ∀ x : Params, 0 ≤ p0def C3 x.q x.Λ κ + 4 * (ell0def C3 m x.q x.Λ κ : ℝ) + m + 10 :=
    fun x => by
      have := p0def_nonneg C3 x.q x.Λ κ
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      positivity
  exact ((PolyB.const hX2 2).add hX2 ((((polyB_p4 C3 m κ).add hX2 polyB_q).add hX2
    (PolyB.const hX2 1)))).add hX2
    (((PolyB.const hX2 2).add hX2 (polyB_p4 C3 m κ)).pow (fun x => by linarith [hnn x]) C4)


theorem markSet_mem {m : ℕ} {q Λ : ℝ} {κ : ℕ} {C3 : ℕ} {b : Fin m → ℤ} {S : Summands m q Λ κ}
    {s : ℤ} {R : ℕ} {τ : LabelTuple S.Ω} {k : ℕ} (hk : k ∈ markSet C3 b S s R τ) :
    (∃ i, (τ i).isSome) ∧ Real.exp (-(ell0def C3 m q Λ κ : ℝ)) ≤ meanOsc b S s R τ k := by
  unfold markSet at hk
  by_cases hτ : ∃ i, (τ i).isSome
  · simp only [hτ, ↓reduceIte, Finset.mem_filter] at hk
    exact ⟨hτ, hk.2⟩
  · simp [hτ] at hk

theorem pow_le_rpow_of_le {t t' : ℝ} (ht : 1 ≤ t) (htt : t ≤ t') (C : ℕ) (Cs : ℝ)
    (hC : (C : ℝ) ≤ Cs) : t ^ C ≤ t' ^ Cs := by
  calc t ^ C ≤ t' ^ C := pow_le_pow_left₀ (by linarith) htt C
    _ = t' ^ (C : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ t' ^ Cs := Real.rpow_le_rpow_of_exponent_le (by linarith) hC


end TwoMarksProof

open TwoMarksProof in
/-- Lemma `twomarks` from Property N4 at degree `m - 1`. -/
theorem twoMarks_of_separation {m : ℕ} (b : Fin m → ℤ) (κ : ℕ)
    (hsep : SeparationStatement (m - 1) m (slopeLists b)) : TwoMarksStatement b κ := by
  intro hm hinj hb0
  have _ := hb0
  obtain ⟨C4, hS⟩ := (sepStatement_iff _ _ _).1 hsep
  obtain ⟨C3, hC3⟩ := exists_Nils_prod 3
  obtain ⟨A, hA0, hA⟩ := marksSmall_core hC3 hm b hS
  obtain ⟨Cp, hCp1, hcore⟩ := core_all b hinj (max (C4 : ℝ) 1) (le_max_right _ _)
  obtain ⟨E1, hE1⟩ := polyB_nbound C3 C4 m κ
  obtain ⟨E2, hE2⟩ := polyB_prop C3 C4 m κ
  refine ⟨max E1 ⌈((max E2 1 + 1 : ℕ) : ℝ) * Cp⌉₊, A, 1, ?_⟩
  intro Cstar hCstar q K ξ hq hK hξ0 hξ1 S s R
  let x : Params := ⟨Cstar, q, K, ξ, hCstar, hq, hK, hξ0, hξ1⟩
  have hΛ : x.Λ = Cstar * (2 + q + K + ξ⁻¹) ^ 2 := rfl
  have hXdef : x.X = 2 + Cstar * (2 + q + K + ξ⁻¹) := rfl
  have hX8 := x.X_ge
  have hΛ0 := x.Λ_nonneg
  set p0 := p0def C3 q (Cstar * (2 + q + K + ξ⁻¹) ^ 2) κ with hp0
  set ℓ0 := ell0def C3 m q (Cstar * (2 + q + K + ξ⁻¹) ^ 2) κ with hℓ0
  set p4 : ℝ := p0 + 4 * (ℓ0 : ℝ) + m + 10 with hp4
  have hp0nn : 0 ≤ p0 := p0def_nonneg C3 q _ κ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp4ge : 10 ≤ p4 := by rw [hp4]; have : (0 : ℝ) ≤ ℓ0 := Nat.cast_nonneg _; linarith
  have hp0le : p0 ≤ p4 := by
    rw [hp4]; have : (0 : ℝ) ≤ ℓ0 := Nat.cast_nonneg _; linarith
  have hψ0 : ∀ i u, normTest S i u ∈ Nils (m - 1) p0 := fun i u => normTest_mem hC3 hm S i u
  have hψ4 : ∀ i u, normTest S i u ∈ Nils (m - 1) p4 := fun i u =>
    Nils.mono (hψ0 i u) le_rfl hp0le
  obtain ⟨d, hd1, hdle, L, hL, hsepN⟩ := hS S.Ω p4 (by linarith) (normTest S) hψ4 (2 ^ R)
    (by positivity) (plusStart b s R) (plusLen b R) (two_pow_le_plusLen b R)
  have hrec : ∀ τ, ∀ k ∈ markSet C3 b S s R τ, IsRecord (slopeLists b) (normTest S) p4 (2 ^ R)
      (plusStart b s R) (plusLen b R) τ k := by
    intro τ k hk
    obtain ⟨hτ, hmean⟩ := markSet_mem hk
    exact isRecord_of_mean b (normTest S) hp0nn (normTest_nonneg S) (normTest_le_one S) R _ _
      (plusLen_pos b R) τ hτ (Nat.cast_nonneg _) k hmean
  have hmemX : (2 + Cstar * (2 + q + K + ξ⁻¹)) = x.X := rfl
  refine ⟨markSet C3 b S s R, ⟨nbound C4 m p4, ?_, ?_⟩, ?_⟩
  · -- polynomial bound for `J_*`
    rw [hmemX]
    have hE1x : nbound C4 m p4 ≤ x.X ^ E1 := hE1 x
    refine hE1x.trans ?_
    exact pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  · intro τ hτ
    obtain ⟨h1, h2⟩ := hA q _ κ S hq hΛ0 s R τ hτ
    exact ⟨h1, h2⟩
  · rw [marksPropagate_iff]
    intro V hV B D γ hB hD hγ0 hγ1
    have hγinv : 1 < γ⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hγ0]; simpa using hγ1
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hcardO : ∀ i, (Fintype.card (S.Ω i) : ℝ) + 1 ≤ Real.exp (p4 + q + 1) := by
      intro i
      have h1 := S.card_le i
      have h2 : (1 : ℝ) ≤ Real.exp p4 := Real.one_le_exp (by linarith)
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h4 : (1 : ℝ) ≤ Real.exp q := Real.one_le_exp (by linarith)
      have h5 : Real.exp q ≤ Real.exp p4 * Real.exp q :=
        le_mul_of_one_le_left (Real.exp_pos q).le h2
      have h6 : (Real.exp p4 * Real.exp q) * 2 ≤ (Real.exp p4 * Real.exp q) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      rw [Real.exp_add, Real.exp_add]
      linarith
    have hsepJ : ∀ (M : ℕ) (τ : LabelTuple S.Ω) (k : ℕ) (τs : Fin M → LabelTuple S.Ω)
        (ks : Fin M → ℕ), k ∈ markSet C3 b S s R τ → (∀ j, ks j ∈ markSet C3 b S s R (τs j)) →
        (2 + (p4 + q + 1) + d + M) ^ (max (C4 : ℝ) 1) ≤ (k : ℝ) →
        (∀ j, (k : ℝ) + (2 + (p4 + q + 1) + d + M) ^ (max (C4 : ℝ) 1) ≤ ks j) →
        ¬ L τ k ≤ ⨆ j, L (τs j) (ks j) := by
      intro M τ k τs ks hk hks h1 h2
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hle : (2 + p4 + M) ^ C4 ≤ (2 + (p4 + q + 1) + d + M) ^ (max (C4 : ℝ) 1) :=
        pow_le_rpow_of_le (by linarith) (by linarith) C4 _ (le_max_left _ _)
      refine hsepN M τ k τs ks (hrec τ k hk) (fun j => hrec _ _ (hks j)) (hle.trans h1)
        (fun j => ?_)
      have := h2 j
      linarith
    have hcoreApp := hcore S.Ω (p4 + q + 1) d (markSet C3 b S s R) L (by linarith) hd1 hcardO
      hL hsepJ V hV B D γ hB hD hγ0 hγ1
    have hbase1 : 1 ≤ 2 + (p4 + q + 1) + d + B + D + γ⁻¹ := by linarith
    refine ⟨(2 + (p4 + q + 1) + d + B + D + γ⁻¹) ^ Cp, Real.one_le_rpow hbase1 (by linarith), ?_,
      hcoreApp⟩
    -- polynomial bound for `R_*`
    have hE2x : 2 + (p4 + q + 1) + (2 + p4) ^ C4 ≤ x.X ^ E2 := hE2 x
    have hdle' : (d : ℝ) ≤ (2 + p4) ^ C4 := hdle
    set Y : ℝ := 2 + Cstar * (2 + q + K + ξ⁻¹) + B + D + γ⁻¹ with hY
    have hY2 : 2 ≤ Y := by rw [hY]; linarith
    have hXY : x.X ≤ Y := by rw [hXdef, hY]; linarith
    have hY1 : 1 ≤ Y := by linarith
    have hb1 : 2 + (p4 + q + 1) + d + B + D + γ⁻¹ ≤ Y ^ (max E2 1 + 1) := by
      have h1 : x.X ^ E2 ≤ Y ^ (max E2 1) :=
        (pow_le_pow_left₀ (by linarith) hXY E2).trans
          (pow_le_pow_right₀ hY1 (le_max_left _ _))
      have h2 : Y ≤ Y ^ (max E2 1) := by
        calc Y = Y ^ 1 := (pow_one Y).symm
          _ ≤ Y ^ (max E2 1) := pow_le_pow_right₀ hY1 (le_max_right _ _)
      have h3 : 2 + (p4 + q + 1) + d + B + D + γ⁻¹ ≤ Y ^ (max E2 1) + Y := by
        have : 2 + (p4 + q + 1) + (d : ℝ) ≤ x.X ^ E2 := by linarith
        rw [hY] at h2 ⊢
        linarith
      calc _ ≤ Y ^ (max E2 1) + Y := h3
        _ ≤ 2 * Y ^ (max E2 1) := by linarith
        _ ≤ Y * Y ^ (max E2 1) := mul_le_mul_of_nonneg_right hY2 (by positivity)
        _ = Y ^ (max E2 1 + 1) := by ring
    calc (2 + (p4 + q + 1) + d + B + D + γ⁻¹) ^ Cp
        ≤ (Y ^ (max E2 1 + 1)) ^ Cp :=
          Real.rpow_le_rpow (by linarith) hb1 (by linarith)
      _ = Y ^ (((max E2 1 + 1 : ℕ) : ℝ) * Cp) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ Y ^ ((⌈((max E2 1 + 1 : ℕ) : ℝ) * Cp⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (Nat.le_ceil _)
      _ = Y ^ ⌈((max E2 1 + 1 : ℕ) : ℝ) * Cp⌉₊ := Real.rpow_natCast _ _
      _ ≤ Y ^ (max E1 ⌈((max E2 1 + 1 : ℕ) : ℝ) * Cp⌉₊) :=
          pow_le_pow_right₀ hY1 (le_max_right _ _)


end MultilinearJumps

end
