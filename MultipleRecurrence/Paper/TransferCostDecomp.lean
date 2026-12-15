module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import MultipleRecurrence.Paper.TransferDefs
public import MultipleRecurrence.Paper.TransferCutExpand
public import MultipleRecurrence.Paper.TransferCostAlg

/-! # Proposition `transfer`: decomposition of the difference of averages

The difference `A_N(W) - A_L(W)` is at most the two cutoff costs plus the expansion of
`A_N(W·cut) - A_L(W·cut)` into label products, split into unmarked and marked tuples. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCost

theorem withCut_avg {q Λ : ℝ} {κ : ℕ} (T : TestSums m q) (cut : ℤ → ℝ)
    (hmem : cut ∈ Nils 1 ((2 + Λ) ^ κ)) (b : Fin m → ℤ) (N : ℕ) (x : ℤ) :
    Paper.intAverage b (fun i y => T.W i y * cut y) N x =
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple (T.withCut cut hmem).Ω => ∀ i, (τ i).isSome),
        (∏ i, (τ i).elim (1 : ℝ)
          (fun u => (SignType.sign ((T.withCut cut hmem).coef i u) : ℝ))) *
          labelProduct (T.withCut cut hmem).h b τ N x := by
  have := intAverage_expand (T.withCut cut hmem) b N x
  rw [← this]
  congr 1
  funext i y
  simp only [TestSums.W, TestSums.withCut, Finset.sum_mul, mul_assoc]
  rfl

theorem ite_split (c : Finset ℕ) (v : ℝ) :
    v = (if c = ∅ then v else 0) + (if c.Nonempty then v else 0) := by
  rcases c.eq_empty_or_nonempty with h | h
  · subst h; simp
  · have : c ≠ ∅ := h.ne_empty
    simp [h, this]

theorem sign_expand_le {q Λ : ℝ} {κ : ℕ} (S : Summands m q Λ κ) (b : Fin m → ℤ) (N L : ℕ) (x : ℤ) :
    |∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome),
        (∏ i, (τ i).elim (1 : ℝ) (fun u => (SignType.sign (S.coef i u) : ℝ))) *
          labelProduct S.h b τ N x -
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome),
        (∏ i, (τ i).elim (1 : ℝ) (fun u => (SignType.sign (S.coef i u) : ℝ))) *
          labelProduct S.h b τ L x| ≤
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome),
        |labelProduct S.h b τ N x - labelProduct S.h b τ L x| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  rw [← mul_sub, abs_mul]
  have h1 : |∏ i, (τ i).elim (1 : ℝ) (fun u => (SignType.sign (S.coef i u) : ℝ))| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    cases τ i with
    | none => simp
    | some u =>
      simp only [Option.elim]
      rcases lt_trichotomy (S.coef i u) 0 with h | h | h <;> simp [h]
  calc _ ≤ 1 * |labelProduct S.h b τ N x - labelProduct S.h b τ L x| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = _ := one_mul _

end TransferCost

open Classical in
/-- Triangle inequality, the sign expansion and the split into unmarked and marked tuples. -/
theorem transfer_decomp {q Λ : ℝ} {κ : ℕ} (b : Fin m → ℤ) (T : TestSums m q) (cut : ℤ → ℝ)
    (hmem : cut ∈ Nils 1 ((2 + Λ) ^ κ)) (J : LabelTuple (T.withCut cut hmem).Ω → Finset ℕ)
    (A : Finset ℤ) (L : List Paper.Entry) (M : ℕ) (hw : ∀ a ∈ L, 0 ≤ a.weight)
    (N Lsel : Fin L.length → ℕ) :
    ∑ a : Fin L.length, L[a].weight *
      |Paper.intAverage b T.W (N a) L[a].center - Paper.intAverage b T.W (Lsel a) L[a].center| ≤
    ∑ a : Fin L.length, L[a].weight *
      |Paper.intAverage b T.W (N a) L[a].center -
        Paper.intAverage b (fun i y => T.W i y * cut y) (N a) L[a].center| +
    ∑ a : Fin L.length, L[a].weight *
      |Paper.intAverage b T.W (Lsel a) L[a].center -
        Paper.intAverage b (fun i y => T.W i y * cut y) (Lsel a) L[a].center| +
    ∑ a : Fin L.length, L[a].weight *
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple (T.withCut cut hmem).Ω => ∀ i, (τ i).isSome),
        (if (J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost A L M L[a]).card)) = ∅ then
          |labelProduct (T.withCut cut hmem).h b τ (N a) L[a].center -
            labelProduct (T.withCut cut hmem).h b τ (Lsel a) L[a].center|
         else 0) +
    ∑ a : Fin L.length, L[a].weight *
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple (T.withCut cut hmem).Ω => ∀ i, (τ i).isSome),
        (if (J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost A L M L[a]).card)).Nonempty then
          |labelProduct (T.withCut cut hmem).h b τ (N a) L[a].center -
            labelProduct (T.withCut cut hmem).h b τ (Lsel a) L[a].center|
         else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hwa : 0 ≤ L[a].weight := hw _ (List.getElem_mem _)
  set x := L[a].center
  rw [← mul_add, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hwa
  have hsum : ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple (T.withCut cut hmem).Ω =>
        ∀ i, (τ i).isSome),
      |labelProduct (T.withCut cut hmem).h b τ (N a) x -
        labelProduct (T.withCut cut hmem).h b τ (Lsel a) x| =
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple (T.withCut cut hmem).Ω => ∀ i, (τ i).isSome),
        (if (J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost A L M L[a]).card)) = ∅ then
          |labelProduct (T.withCut cut hmem).h b τ (N a) x -
            labelProduct (T.withCut cut hmem).h b τ (Lsel a) x|
         else 0) +
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple (T.withCut cut hmem).Ω => ∀ i, (τ i).isSome),
        (if (J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
            (Nat.log 2 (subdivisionHost A L M L[a]).card)).Nonempty then
          |labelProduct (T.withCut cut hmem).h b τ (N a) x -
            labelProduct (T.withCut cut hmem).h b τ (Lsel a) x|
         else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => TransferCost.ite_split _ _
  have e1 := TransferCost.withCut_avg T cut hmem b (N a) x
  have e2 := TransferCost.withCut_avg T cut hmem b (Lsel a) x
  have key := TransferCost.sign_expand_le (T.withCut cut hmem) b (N a) (Lsel a) x
  rw [← e1, ← e2] at key
  calc |Paper.intAverage b T.W (N a) x - Paper.intAverage b T.W (Lsel a) x|
      = |(Paper.intAverage b T.W (N a) x -
            Paper.intAverage b (fun i y => T.W i y * cut y) (N a) x) +
          (Paper.intAverage b (fun i y => T.W i y * cut y) (N a) x -
            Paper.intAverage b (fun i y => T.W i y * cut y) (Lsel a) x) +
          (Paper.intAverage b (fun i y => T.W i y * cut y) (Lsel a) x -
            Paper.intAverage b T.W (Lsel a) x)| := by congr 1; ring
    _ ≤ |Paper.intAverage b T.W (N a) x -
            Paper.intAverage b (fun i y => T.W i y * cut y) (N a) x| +
        |Paper.intAverage b (fun i y => T.W i y * cut y) (N a) x -
            Paper.intAverage b (fun i y => T.W i y * cut y) (Lsel a) x| +
        |Paper.intAverage b (fun i y => T.W i y * cut y) (Lsel a) x -
            Paper.intAverage b T.W (Lsel a) x| := abs_add_three _ _ _
    _ ≤ _ := by
        rw [abs_sub_comm (Paper.intAverage b (fun i y => T.W i y * cut y) (Lsel a) x)]
        linarith

end MultilinearJumps

end
