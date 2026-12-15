module

public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidGlue
public import MultipleRecurrence.Paper.AvoidLossTuple
public import MultipleRecurrence.Paper.AvoidLossSetup

/-! # Lemma `avoid`: record-mass bookkeeping for the same-block mass

Nonnegativity, congruence, partition and vanishing of the record mass `recMass`, and the total
mass bound `A₀^{|V|} S⁻¹ ∑ w` of the records of a block with all heights `≤ A₀`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

section

variable (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
  (Lsel : Fin X.L.length → ℕ)

theorem recMass_nonneg (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop) :
    0 ≤ X.recMass V Lsel P := by
  classical
  unfold AvoidCtx.recMass
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun n _ =>
    mul_nonneg (AvoidGlue.coeff_nonneg X a _) (Finset.sum_nonneg fun τ _ => ?_)
  split_ifs
  · exact AvoidGlue.tupleProd_nonneg X a n τ
  · exact le_rfl

theorem recMass_congr {P Q : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop}
    (h : ∀ a n τ, P a n τ ↔ Q a n τ) : X.recMass V Lsel P = X.recMass V Lsel Q := by
  classical
  unfold AvoidCtx.recMass
  simp only [h]

theorem recMass_eq_zero {P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop}
    (h : ∀ a n τ, (∀ i, (τ i).isSome ↔ i ∈ V) → ¬ P a n τ) : X.recMass V Lsel P = 0 := by
  classical
  unfold AvoidCtx.recMass
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun n _ => ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro τ hτ
  have := h a n τ (Finset.mem_filter.1 hτ).2
  simp [this]

open Classical in
theorem recMass_partition {γ : Type} (C : Finset γ)
    (f : Fin X.L.length → ℕ → LabelTuple X.S.Ω → γ)
    (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop) (hf : ∀ a n τ, P a n τ → f a n τ ∈ C) :
    ∑ c ∈ C, X.recMass V Lsel (fun a n τ => P a n τ ∧ f a n τ = c) = X.recMass V Lsel P := by
  unfold AvoidCtx.recMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : P a n τ
  · simp only [h, true_and]
    rw [Finset.sum_ite_eq]
    simp only [hf a n τ h, ↓reduceIte]
  · simp [h]

open Classical in
/-- the records of a block with all heights `≤ A₀` have total mass `≤ A₀^{|V|} S⁻¹ ∑ w`. -/
theorem recMass_block_le (hL1 : ∀ a, 1 ≤ Lsel a) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) (M₀ : ℕ)
    (B : Finset ℤ) (R : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop) :
    (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ k ∈ V, ∑ v, X.S.h k v (X.L[a].center + b k * n) ≤ A₀) ∧ R a n τ) ≤
      A₀ ^ V.card * ((B.card : ℝ)⁻¹ * ∑ a : Fin X.L.length,
        if subdivisionHost X.A X.L M₀ X.L[a] = B then X.L[a].weight else 0) := by
  have hA : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hAB : 0 ≤ (X.A.card / B.card : ℝ) := by positivity
  unfold AvoidCtx.recMass
  have hL1' : ∀ a, (Lsel a : ℝ) ≠ 0 := fun a => by
    have := hL1 a
    exact_mod_cast (by omega : Lsel a ≠ 0)
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun a : Fin X.L.length => (X.L[a].weight / X.A.card) *
      (if subdivisionHost X.A X.L M₀ X.L[a] = B then A₀ ^ V.card else 0)) fun a _ => ?_) hAB)
    (le_of_eq ?_)
  · refine le_trans (Finset.sum_le_sum (g := fun n : ℕ =>
        X.L[a].weight / (X.A.card * Lsel a) *
          (if subdivisionHost X.A X.L M₀ X.L[a] = B then A₀ ^ V.card else 0))
        fun n _ => ?_) (le_of_eq ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (AvoidGlue.coeff_nonneg X a _)
      by_cases hB : subdivisionHost X.A X.L M₀ X.L[a] = B
      · simp only [hB, true_and, ite_true]
        by_cases hh : ∀ k ∈ V, ∑ v, X.S.h k v (X.L[a].center + b k * n) ≤ A₀
        · calc _ ≤ ∑ τ ∈ Finset.univ.filter
                (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
                ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[a].center + b i * n)) := by
                refine Finset.sum_le_sum fun τ _ => ?_
                split_ifs
                · exact le_rfl
                · exact AvoidGlue.tupleProd_nonneg X a n τ
            _ = ∏ i ∈ V, ∑ u, X.S.h i u (X.L[a].center + b i * n) :=
                AvoidLoss.tuple_sum_prod (fun i u => X.S.h i u (X.L[a].center + b i * n)) V
            _ ≤ ∏ i ∈ V, A₀ := Finset.prod_le_prod₀
                (fun k _ => Finset.sum_nonneg fun v _ => X.h_nonneg k v _) hh
            _ = A₀ ^ V.card := by rw [Finset.prod_const]
        · have : ∀ τ : LabelTuple X.S.Ω, ¬ ((∀ k ∈ V,
              ∑ v, X.S.h k v (X.L[a].center + b k * n) ≤ A₀) ∧ R a n τ) :=
            fun τ h' => hh h'.1
          simp only [this, ite_false, Finset.sum_const_zero]
          positivity
      · simp only [hB, false_and, ite_false, Finset.sum_const_zero, le_refl]
    · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have h2 : ((Lsel a + 1 - 1 : ℕ) : ℝ) = Lsel a := by simp
      rw [h2]
      have := hL1' a
      field_simp
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : subdivisionHost X.A X.L M₀ X.L[a] = B
  · simp only [hc, ite_true]
    field_simp
  · simp only [hc, ite_false, mul_zero]

end

end AvoidTuple

end MultilinearJumps

end
