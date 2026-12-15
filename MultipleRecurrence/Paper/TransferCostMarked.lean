module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MultipleRecurrence.Paper.TransferDefs
public import MultipleRecurrence.Paper.AvoidLossBasic

/-! # Proposition `transfer`: the cost of marked tuples

(T5) For marked tuples, `|P_N - P_L| ≤ P_N + P_L` (all factors are nonnegative), and the two
resulting sums are the marked masses at `V = univ`, multiplied by `|A|`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

/-- (T5) marked tuples: positivity at both endpoints, then `avoid` (`V = univ`) twice. -/
theorem marked_cost {q Λ : ℝ} {κ : ℕ} (b : Fin m → ℤ) (S : Summands m q Λ κ)
    (J : LabelTuple S.Ω → Finset ℕ) (A : Finset ℤ) (L : List Paper.Entry) (M : ℕ)
    (N Lsel : Fin L.length → ℕ) (hw : ∀ a ∈ L, 0 ≤ a.weight) (hA : 0 < A.card) :
    ∑ a : Fin L.length, L[a].weight *
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome),
        (if (J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost A L M L[a]).card)).Nonempty then
          |labelProduct S.h b τ (N a) L[a].center - labelProduct S.h b τ (Lsel a) L[a].center|
         else 0) ≤
      A.card * (markedMass b S J Finset.univ A L M N +
        markedMass b S J Finset.univ A L M Lsel) := by
  classical
  have hAr : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have hfil : ∀ τ : LabelTuple S.Ω, ((∀ i, (τ i).isSome ↔ i ∈ (Finset.univ : Finset (Fin m))) ↔
      ∀ i, (τ i).isSome) := fun τ => by simp
  have hmm : ∀ Lx : Fin L.length → ℕ, (A.card : ℝ) * markedMass b S J Finset.univ A L M Lx =
      ∑ a : Fin L.length, L[a].weight *
        ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome),
          (if (J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost A L M L[a]).card)).Nonempty
          then labelProduct S.h b τ (Lx a) L[a].center else 0) := by
    intro Lx
    unfold markedMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hfil]
    field_simp
  rw [mul_add, hmm N, hmm Lsel, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hwa : 0 ≤ L[a].weight := hw _ (List.getElem_mem _)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hwa
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  split_ifs
  · have h1 := AvoidGlue.labelProduct_nonneg S b τ (N a) L[a].center
    have h2 := AvoidGlue.labelProduct_nonneg S b τ (Lsel a) L[a].center
    rw [abs_le]; constructor <;> linarith
  · simp

end MultilinearJumps

end
