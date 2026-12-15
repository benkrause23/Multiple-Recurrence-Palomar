module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # Lemma `avoid`: the Cauchy-Schwarz bound for the sub-tuple deletions

Source lines 944-954 of `sources/Multilinear_Jumps_Standalone.tex`: the loss from deleting the
records whose restriction to a smaller tuple `V'` carries a mark is bounded, by Cauchy-Schwarz
after summing out the labels in `V ∖ V'`, by the geometric mean of the `π_{V'}`-mass of the marks
and `∫ ∏_{V'} H_j ∏_{V ∖ V'} H_j² dσ`. -/

@[expose] public section

open scoped ENNReal

namespace MultilinearJumps

namespace SubtupleDeletion

open Classical in
/-- The splitting of a labelling of `V` into its restrictions to `V'` and `V ∖ V'`. -/
private def splitEquiv {m : ℕ} {U : Type*} (V V' : Finset (Fin m)) (hV : V' ⊆ V) :
    (V → U) ≃ (V' → U) × ({j // j ∈ V \ V'} → U) where
  toFun τ := (fun i => τ ⟨i, hV i.2⟩, fun j => τ ⟨j, (Finset.mem_sdiff.1 j.2).1⟩)
  invFun p := fun i =>
    if hi : i.1 ∈ V' then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, hi⟩⟩
  left_inv τ := by
    funext i
    by_cases hi : i.1 ∈ V' <;> simp [hi]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp [i.2]
    · funext j
      have hj : j.1 ∉ V' := (Finset.mem_sdiff.1 j.2).2
      simp [hj]

private lemma prod_split {m : ℕ} {U : Type*} (V V' : Finset (Fin m)) (hV : V' ⊆ V)
    (g : Fin m → U → ℝ) (p : (V' → U) × ({j // j ∈ V \ V'} → U)) :
    ∏ i : V, g i ((splitEquiv V V' hV).symm p i) =
      (∏ i : V', g i (p.1 i)) * ∏ j : {j // j ∈ V \ V'}, g j (p.2 j) := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : V => i.1 ∈ V')]
  congr 1
  · refine Fintype.prod_equiv
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hV y.2⟩, y.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl } _ _ ?_
    intro x
    simp [splitEquiv, x.2]
  · refine Fintype.prod_equiv
      { toFun := fun x => ⟨x.1.1, Finset.mem_sdiff.2 ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, (Finset.mem_sdiff.1 y.2).1⟩, (Finset.mem_sdiff.1 y.2).2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl } _ _ ?_
    intro x
    simp [splitEquiv, x.2]

/-- Summing out the labels of `V ∖ V'` in the record mass. -/
private lemma sum_split {m : ℕ} {ι U : Type*} [Fintype U] (V V' : Finset (Fin m))
    (hV : V' ⊆ V) (h : Fin m → U → ι → ℕ → ℝ)
    (E : (V' → U) → ι → ℕ → Prop) [∀ t a n, Decidable (E t a n)] (a : ι) (n : ℕ) :
    ∑ τ : V → U, (if E (fun i => τ ⟨i, hV i.2⟩) a n then ∏ i : V, h i (τ i) a n else 0) =
      (∑ t : V' → U, if E t a n then ∏ i : V', h i (t i) a n else 0) *
        ∏ j : {j // j ∈ V \ V'}, ∑ u, h j u a n := by
  classical
  rw [← Equiv.sum_comp (splitEquiv V V' hV).symm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum (fun (j : {j // j ∈ V \ V'}) u => h j u a n)]
  have key : ∀ w : {j // j ∈ V \ V'} → U,
      (if E (fun i => (splitEquiv V V' hV).symm (t, w) ⟨i, hV i.2⟩) a n then
        ∏ i : V, h i ((splitEquiv V V' hV).symm (t, w) i) a n else 0) =
      (if E t a n then ∏ i : V', h i (t i) a n else 0) *
        ∏ j : {j // j ∈ V \ V'}, h j (w j) a n := by
    intro w
    have hE : (fun i : V' => (splitEquiv V V' hV).symm (t, w) ⟨i, hV i.2⟩) = t := by
      funext i
      simp [splitEquiv, i.2]
    rw [hE, prod_split V V' hV (fun i u => h i u a n) (t, w)]
    split_ifs <;> simp
  simp_rw [key]
  rw [← Finset.mul_sum]

end SubtupleDeletion

variable {m : ℕ}

open SubtupleDeletion in
theorem subtuple_deletion_cs {ι U : Type*} [Fintype ι] [Fintype U] (V V' : Finset (Fin m))
    (hV : V' ⊆ V) (N : ι → ℕ) (σ : ι → ℕ → ℝ) (hσ : ∀ a n, 0 ≤ σ a n)
    (h : Fin m → U → ι → ℕ → ℝ) (hh : ∀ i u a n, 0 ≤ h i u a n)
    (E : (V' → U) → ι → ℕ → Prop) [∀ t a n, Decidable (E t a n)] :
    ∑ a, ∑ n ∈ Finset.Icc 1 (N a), σ a n * ∑ τ : V → U,
        (if E (fun i => τ ⟨i, hV i.2⟩) a n then ∏ i : V, h i (τ i) a n else 0) ≤
      Real.sqrt (∑ a, ∑ n ∈ Finset.Icc 1 (N a), σ a n * ∑ t : V' → U,
          (if E t a n then ∏ i : V', h i (t i) a n else 0)) *
      Real.sqrt (∑ a, ∑ n ∈ Finset.Icc 1 (N a), σ a n * ∑ t : V' → U,
          ((∏ i : V', h i (t i) a n) *
            ∏ j : {j // j ∈ V \ V'}, (∑ u, h j u a n) ^ 2)) := by
  classical
  set P : ι → ℕ → (V' → U) → ℝ := fun a n t => ∏ i : V', h i (t i) a n with hP
  set Q : ι → ℕ → ℝ := fun a n => ∏ j : {j // j ∈ V \ V'}, ∑ u, h j u a n with hQ
  have hPn : ∀ a n t, 0 ≤ P a n t := fun a n t =>
    Finset.prod_nonneg fun i _ => hh _ _ _ _
  have hQn : ∀ a n, 0 ≤ Q a n := fun a n =>
    Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun u _ => hh _ _ _ _
  let S : Finset (Σ a : ι, Σ _ : ℕ, V' → U) :=
    Finset.univ.sigma fun a => (Finset.Icc 1 (N a)).sigma fun _ => Finset.univ
  have flat : ∀ F : ι → ℕ → (V' → U) → ℝ,
      ∑ a, ∑ n ∈ Finset.Icc 1 (N a), ∑ t : V' → U, F a n t =
        ∑ x ∈ S, F x.1 x.2.1 x.2.2 := by
    intro F
    simp only [S, Finset.sum_sigma]
  have e1 : ∀ a n, σ a n * ∑ τ : V → U,
      (if E (fun i => τ ⟨i, hV i.2⟩) a n then ∏ i : V, h i (τ i) a n else 0) =
      ∑ t : V' → U, σ a n * (if E t a n then P a n t else 0) * Q a n := by
    intro a n
    rw [sum_split V V' hV h E a n, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  have e2 : ∀ a n, σ a n * ∑ t : V' → U, (if E t a n then ∏ i : V', h i (t i) a n else 0) =
      ∑ t : V' → U, σ a n * (if E t a n then P a n t else 0) := by
    intro a n
    rw [Finset.mul_sum]
  have e3 : ∀ a n, σ a n * ∑ t : V' → U,
      ((∏ i : V', h i (t i) a n) *
        ∏ j : {j // j ∈ V \ V'}, (∑ u, h j u a n) ^ 2) =
      ∑ t : V' → U, σ a n * P a n t * Q a n ^ 2 := by
    intro a n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_pow]
    simp only [hP, hQ]
    ring
  simp_rw [e1, e2, e3]
  rw [flat, flat, flat]
  have hx : ∀ x : (Σ a : ι, Σ _ : ℕ, V' → U),
      0 ≤ σ x.1 x.2.1 * (if E x.2.2 x.1 x.2.1 then P x.1 x.2.1 x.2.2 else 0) := fun x =>
    mul_nonneg (hσ _ _) (by split_ifs <;> simp [hPn])
  have hy : ∀ x : (Σ a : ι, Σ _ : ℕ, V' → U), 0 ≤ σ x.1 x.2.1 * P x.1 x.2.1 x.2.2 := fun x =>
    mul_nonneg (hσ _ _) (hPn _ _ _)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    ((Real.sum_mul_le_sqrt_mul_sqrt S
      (fun x => Real.sqrt (σ x.1 x.2.1 * (if E x.2.2 x.1 x.2.1 then P x.1 x.2.1 x.2.2 else 0)))
      (fun x => Real.sqrt (σ x.1 x.2.1 * P x.1 x.2.1 x.2.2) * Q x.1 x.2.1)).trans_eq ?_)
  · by_cases hE : E x.2.2 x.1 x.2.1
    · simp only [hE, ite_true]
      rw [← mul_assoc, Real.mul_self_sqrt (hy x)]
    · simp [hE]
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hx x)
    · congr 1
      exact Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt (hy x)]

end MultilinearJumps

end
