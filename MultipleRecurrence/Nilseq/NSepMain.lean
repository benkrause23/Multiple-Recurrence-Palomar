module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Nilseq.FixPaths
public import MultipleRecurrence.Nilseq.RecordSpace
public import MultipleRecurrence.Nilseq.SeparationMain

/-! # Property N4 layer: the final assembly

`n_sep` (`NS/n:sep`): the three steps are chained.  `n4_fix_label_paths` gives the label models and
padding with complexity `t = (2+p)^{C₁}`; `n4_record_space` turns each record `(τ, k)` with
`k ≥ t' = (t+C₂)^{C₂}` into a `Witness` for the product model of the labels of `τ`; the subspaces
`L τ k` are the annihilators of the witnesses' `U`, and `n4_separation_argument` (gaps
`(2+t'+M)^{C₃}`) gives the non-containment. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MultilinearJumps.Nilseq

namespace W74A

/-- the constant chain: `(2 + t' + M)^{C₃} ≤ (2 + p + M)^C`. -/
theorem const_chain (C₁ C₂ C₃ : ℕ) (hC₂ : 2 ≤ C₂) (p Mn : ℝ) (hp : 2 ≤ p) (hM : 0 ≤ Mn) :
    (2 + (((2 + p) ^ C₁ + C₂) ^ C₂) + Mn) ^ C₃ ≤
      (2 + p + Mn) ^ (((C₁ + C₂ + 1) * C₂ + 1) * C₃) := by
  set X : ℝ := 2 + p + Mn with hX
  have hX4 : 4 ≤ X := by rw [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have ha : (2 + p) ^ C₁ ≤ X ^ C₁ := pow_le_pow_left₀ (by linarith) (by rw [hX]; linarith) _
  have hc : (C₂ : ℝ) ≤ X ^ C₂ := by
    have h1 : (C₂ : ℝ) ≤ 2 ^ C₂ := by exact_mod_cast (Nat.lt_two_pow_self (n := C₂)).le
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have h1 : X ^ C₁ ≤ X ^ (C₁ + C₂) := pow_le_pow_right₀ hX1 (by omega)
  have h2 : X ^ C₂ ≤ X ^ (C₁ + C₂) := pow_le_pow_right₀ hX1 (by omega)
  have hpos : (0 : ℝ) ≤ X ^ (C₁ + C₂) := by positivity
  have h3 : (2 + p) ^ C₁ + C₂ ≤ X ^ (C₁ + C₂ + 1) := by
    calc (2 + p) ^ C₁ + C₂ ≤ X ^ (C₁ + C₂) + X ^ (C₁ + C₂) := by linarith
      _ = 2 * X ^ (C₁ + C₂) := by ring
      _ ≤ X * X ^ (C₁ + C₂) := mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = X ^ (C₁ + C₂ + 1) := by ring
  have h4 : ((2 + p) ^ C₁ + C₂) ^ C₂ ≤ X ^ ((C₁ + C₂ + 1) * C₂) := by
    calc ((2 + p) ^ C₁ + C₂) ^ C₂ ≤ (X ^ (C₁ + C₂ + 1)) ^ C₂ :=
          pow_le_pow_left₀ (by positivity) h3 _
      _ = X ^ ((C₁ + C₂ + 1) * C₂) := (pow_mul _ _ _).symm
  set B : ℕ := (C₁ + C₂ + 1) * C₂ with hB
  have hB1 : 1 ≤ B := by rw [hB]; exact Nat.mul_pos (by omega) (by omega)
  have hXB : X ≤ X ^ B := by
    calc X = X ^ 1 := (pow_one _).symm
      _ ≤ X ^ B := pow_le_pow_right₀ hX1 hB1
  have hMX : Mn ≤ X := by rw [hX]; linarith
  have h5 : 2 + ((2 + p) ^ C₁ + C₂) ^ C₂ + Mn ≤ X ^ (B + 1) := by
    have : 2 + ((2 + p) ^ C₁ + C₂) ^ C₂ + Mn ≤ X + X ^ B := by
      have : (2 : ℝ) + Mn ≤ X := by rw [hX]; linarith
      linarith
    calc _ ≤ X + X ^ B := this
      _ ≤ X ^ B + X ^ B := by linarith
      _ = 2 * X ^ B := by ring
      _ ≤ X * X ^ B := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = X ^ (B + 1) := by ring
  calc (2 + ((2 + p) ^ C₁ + C₂) ^ C₂ + Mn) ^ C₃ ≤ (X ^ (B + 1)) ^ C₃ :=
        pow_le_pow_left₀ (by positivity) h5 _
    _ = X ^ ((B + 1) * C₃) := (pow_mul _ _ _).symm

theorem ann_le {m : ℕ} {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {s : ℕ}
    (M : (Σ i, Ω i) → LabelModel s) {d : ℕ} (P : Padding M d) {N : ℕ} {t : ℝ}
    (τ : MultilinearJumps.LabelTuple Ω) (w : Witness M N t) (h : w.Λe = labelsOf τ) :
    annihilator M P w.U ≤ MultilinearJumps.tupleCoordinates d τ := by
  rcases w with ⟨Λe, k, U, _⟩
  dsimp only at h ⊢
  subst h
  exact annihilator_le_tupleCoordinates M P τ U

end W74A

open MultilinearJumps in
/-- `NS/n:sep` assembled from the three steps (constants chained: `t = (2+p)^{C₁}`, then `(t+C₂)^{C₂}`,
then the gaps `(2+t'+M)^{C₃}`). -/
theorem n_sep (s m : ℕ) (S : Finset (Fin m → ℤ)) : MultilinearJumps.SeparationStatement s m S := by
  classical
  obtain ⟨C₁, hC₁, hfix⟩ := n4_fix_label_paths s m S
  obtain ⟨C₂, hC₂, hrec⟩ := n4_record_space s m S
  obtain ⟨C₃, hC₃, hsep⟩ := n4_separation_argument s m
  refine ⟨((C₁ + C₂ + 1) * C₂ + 1) * C₃, ?_⟩
  intro Ω _ p hp ψ hψ H hH a N hHN
  let _ : ∀ i, DecidableEq (Ω i) := fun _ => Classical.decEq _
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have h2p : (1 : ℝ) ≤ 2 + p := by linarith
  obtain ⟨M, obs, d, P, hLP, hd1, hdle⟩ := hfix Ω p hp ψ hψ a
  set t : ℝ := (2 + p) ^ C₁ with ht
  set t' : ℝ := (t + C₂) ^ C₂ with ht'
  have hCle : C₁ ≤ ((C₁ + C₂ + 1) * C₂ + 1) * C₃ := by
    have : 1 ≤ (C₁ + C₂ + 1) * C₂ := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have hpt : p ≤ t := by
    calc p ≤ 2 + p := by linarith
      _ = (2 + p) ^ 1 := (pow_one _).symm
      _ ≤ t := pow_le_pow_right₀ h2p (by omega)
  have ht2 : 2 ≤ t := hp.trans hpt
  have htt' : t ≤ t' := by
    have h1 : t + C₂ ≤ (t + C₂) ^ C₂ := by
      calc t + C₂ = (t + C₂) ^ 1 := (pow_one _).symm
        _ ≤ (t + C₂) ^ C₂ := pow_le_pow_right₀ (by have : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _; linarith) (by omega)
    have : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
    linarith
  have ht'2 : 2 ≤ t' := ht2.trans htt'
  have hgeo : ∀ ℓ, (M ℓ).D.GeometryComplexityLE t' := fun ℓ =>
    RationalFilteredNilmanifold.GeometryComplexityLE.mono _ (hLP.geometry ℓ) htt'
  have hdcard : ∀ ℓ, Fintype.card (Idx s × Fin ((M ℓ).dim)) ≤ d := fun ℓ => by
    simpa using Fintype.card_le_of_embedding (P.emb ℓ)
  -- the witnesses
  have hex : ∀ (τ : LabelTuple Ω) (k : ℕ), IsRecord S ψ p H a N τ k → t' ≤ k →
      ∃ w : Witness M N t', w.Λe = labelsOf τ ∧ w.k = k := by
    intro τ k hr hk
    have := hrec Ω p t hp hpt ψ a M obs hLP H hH N hHN τ k hr hk
    exact (motionConcl_iff_witness M N k (labelsOf τ) t').1 this
  have h2k : ∀ τ k, IsRecord S ψ p H a N τ k → 2 ^ k ≤ N := by
    intro τ k hr
    obtain ⟨-, c, -, U, hU, -⟩ := hr
    simp only [MultilinearJumps.scaleSet, Finset.mem_filter, Finset.mem_Icc] at hU
    exact hU.1.1.trans (hU.2.trans hHN)
  refine ⟨d, hd1, hdle.trans (pow_le_pow_right₀ h2p hCle), ?_⟩
  let L : LabelTuple Ω → ℕ → Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ) := fun τ k =>
    if h : IsRecord S ψ p H a N τ k ∧ t' ≤ k then
      annihilator M P (Classical.choose (hex τ k h.1 h.2)).U else ⊥
  have hL : ∀ τ k (h : IsRecord S ψ p H a N τ k ∧ t' ≤ k),
      L τ k = annihilator M P (Classical.choose (hex τ k h.1 h.2)).U := fun τ k h => by simp [L, h]
  refine ⟨L, ?_, ?_⟩
  · intro τ k
    by_cases h : IsRecord S ψ p H a N τ k ∧ t' ≤ k
    · rw [hL τ k h]
      exact W74A.ann_le M P τ _ (Classical.choose_spec (hex τ k h.1 h.2)).1
    · have : L τ k = ⊥ := by simp [L, h]
      rw [this]
      exact bot_le
  · intro Mn τ k τs ks hτ hτs hk hks
    have hX : (2 + t' + Mn) ^ C₃ ≤ (2 + p + Mn) ^ (((C₁ + C₂ + 1) * C₂ + 1) * C₃) :=
      W74A.const_chain C₁ C₂ C₃ hC₂ p Mn hp (Nat.cast_nonneg _)
    have hbase : (1 : ℝ) ≤ 2 + t' + Mn := by
      have : (0 : ℝ) ≤ Mn := Nat.cast_nonneg _
      linarith
    have hge : t' ≤ (2 + t' + Mn) ^ C₃ := by
      calc t' ≤ 2 + t' + Mn := by have : (0 : ℝ) ≤ Mn := Nat.cast_nonneg _; linarith
        _ = (2 + t' + Mn) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
    have hk1 : t' ≤ k := hge.trans (hX.trans hk)
    have hks1 : ∀ j, t' ≤ ks j := fun j => by
      have := hks j
      have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith [hge.trans (hX.trans hk)]
    have hk1' : (2 + t' + Mn) ^ C₃ ≤ (k : ℝ) := hX.trans hk
    have hks' : ∀ j, (k : ℝ) + (2 + t' + Mn) ^ C₃ ≤ ks j := fun j => by
      have := hks j
      linarith [hX]
    have hc : ∀ j, IsRecord S ψ p H a N (τs j) (ks j) ∧ t' ≤ (ks j : ℝ) := fun j => ⟨hτs j, hks1 j⟩
    have hcτ : IsRecord S ψ p H a N τ k ∧ t' ≤ (k : ℝ) := ⟨hτ, hk1⟩
    have specτ := Classical.choose_spec (hex τ k hτ hk1)
    have specs := fun j => Classical.choose_spec (hex (τs j) (ks j) (hτs j) (hks1 j))
    have key := hsep M d P t' ht'2 hgeo hdcard N Mn
      (Classical.choose (hex τ k hτ hk1))
      (fun j => Classical.choose (hex (τs j) (ks j) (hτs j) (hks1 j)))
      (by
        rintro w (⟨j, rfl⟩ | rfl)
        · rw [(specs j).1]; exact W73A.labelsOf_card_le _
        · rw [specτ.1]; exact W73A.labelsOf_card_le _)
      (by rw [specτ.2]; exact hk1')
      (fun j => by rw [(specs j).2, specτ.2]; exact hks' j)
      (fun j => by rw [(specs j).2]; exact h2k _ _ (hτs j))
      (by rw [specτ.2]; exact h2k _ _ hτ)
    intro hle
    apply key
    have e : (⨆ j, L (τs j) (ks j)) =
        ⨆ j, annihilator M P (Classical.choose (hex (τs j) (ks j) (hτs j) (hks1 j))).U :=
      iSup_congr fun j => hL _ _ (hc j)
    rw [hL τ k hcτ, e] at hle
    exact hle

end MultilinearJumps.Nilseq

end
