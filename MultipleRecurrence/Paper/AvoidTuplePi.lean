module

public import MultipleRecurrence.Paper.AvoidTupleBlk

/-! # Lemma `avoid`: the block-resolved record masses `π`

The same-block event `pSame`, the masses `piRec τ j` of its records with tuple `τ` and block
number `j` of `k_a`, and their basic properties (nonnegativity, partition, support). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

/-- the same-block event of `same_block_mass'`. -/
def pSame (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m) (M₀ M₁ : ℕ)
    (A₀ : ℝ) (blk : ℕ → ℕ) (B : Finset ℤ) :
    Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop :=
  fun a n τ => subdivisionHost X.A X.L M₀ X.L[a] = B ∧ X.Surv V i M₀ A₀ a n τ ∧
    ∃ l ∈ X.J τ, Nat.log 2 X.L[a].len ≤ l ∧
      l ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card ∧
      blk l = blk (Nat.log 2 X.L[a].len)

/-- the record mass of the same-block event with tuple `τ` and block number `j`. -/
noncomputable def piRec (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (M₀ M₁ : ℕ) (Lsel : Fin X.L.length → ℕ) (A₀ : ℝ) (blk : ℕ → ℕ) (B : Finset ℤ)
    (τ : LabelTuple X.S.Ω) (j : ℕ) : ℝ :=
  (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ' =>
    pSame X V i M₀ M₁ A₀ blk B a n τ' ∧ τ' = τ ∧ blk (Nat.log 2 X.L[a].len) = j)

section

variable (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m) (M₀ M₁ : ℕ)
  (Lsel : Fin X.L.length → ℕ) (A₀ : ℝ) (blk : ℕ → ℕ) (B : Finset ℤ) (L0 : ℕ)

theorem piRec_nonneg (τ : LabelTuple X.S.Ω) (j : ℕ) :
    0 ≤ piRec X V i M₀ M₁ Lsel A₀ blk B τ j := by
  unfold piRec
  exact mul_nonneg (by positivity) (recMass_nonneg X V Lsel _)

/-- partition by block number: the sum over `τ` and `j` of the masses is the mass of the event. -/
theorem sum_piRec (hf : ∀ a n τ, pSame X V i M₀ M₁ A₀ blk B a n τ →
      blk (Nat.log 2 X.L[a].len) < L0 + 1) :
    ∑ τ, ∑ j ∈ Finset.range (L0 + 1), piRec X V i M₀ M₁ Lsel A₀ blk B τ j =
      (X.A.card / B.card : ℝ) * X.recMass V Lsel (pSame X V i M₀ M₁ A₀ blk B) := by
  classical
  have h := recMass_partition X V Lsel
    ((Finset.univ : Finset (LabelTuple X.S.Ω)) ×ˢ Finset.range (L0 + 1))
    (fun a n τ => (τ, blk (Nat.log 2 X.L[a].len))) (pSame X V i M₀ M₁ A₀ blk B)
    (fun a n τ hP => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (hf a n τ hP)⟩)
  simp only [Finset.sum_product] at h
  unfold piRec
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine recMass_congr X V Lsel fun a n τ' => ?_
  simp only [Prod.mk.injEq]

/-- partition by block number for a fixed tuple. -/
theorem sum_piRec_tuple (τ : LabelTuple X.S.Ω)
    (hf : ∀ a n τ', pSame X V i M₀ M₁ A₀ blk B a n τ' →
      blk (Nat.log 2 X.L[a].len) < L0 + 1) :
    ∑ j ∈ Finset.range (L0 + 1), piRec X V i M₀ M₁ Lsel A₀ blk B τ j =
      (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ' =>
        pSame X V i M₀ M₁ A₀ blk B a n τ' ∧ τ' = τ) := by
  classical
  have h := recMass_partition X V Lsel (Finset.range (L0 + 1))
    (fun a n τ' => blk (Nat.log 2 X.L[a].len))
    (fun a n τ' => pSame X V i M₀ M₁ A₀ blk B a n τ' ∧ τ' = τ)
    (fun a n τ' hP => Finset.mem_range.2 (hf a n τ' hP.1))
  unfold piRec
  rw [← Finset.mul_sum, ← h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact recMass_congr X V Lsel fun a n τ' => by tauto

theorem restrict_single_eq {Ω : Fin m → Type} (τ : LabelTuple Ω) (ι : Fin m) (u : Ω ι)
    (h : τ ι = some u) : τ.restrict {ι} = Function.update (fun _ => none) ι (some u) := by
  funext l
  by_cases hl : l = ι
  · subst hl; simp [LabelTuple.restrict, h]
  · simp [LabelTuple.restrict, hl]

/-- the support of the masses `π`. -/
theorem piRec_ne_zero (hlog : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B →
      Nat.log 2 X.L[a].len ≤ L0)
    (hlog1 : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B →
      Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card ≤ L0)
    (hblkL : ∀ k ≤ L0, blk k ≤ k) (τ : LabelTuple X.S.Ω) (j : ℕ)
    (h : piRec X V i M₀ M₁ Lsel A₀ blk B τ j ≠ 0) :
    (∀ l, (τ l).isSome ↔ l ∈ V) ∧ j ≤ L0 ∧ ∃ k ∈ X.J τ, k ≤ L0 ∧ blk k = j := by
  by_contra hcon
  apply h
  unfold piRec
  rw [recMass_eq_zero X V Lsel (fun a n τ'' hτ'' hP => hcon ?_), mul_zero]
  obtain ⟨⟨hhost, hsurv, l, hl, hl1, hl2, hl3⟩, hτ, hj⟩ := hP
  subst hτ
  refine ⟨hτ'', ?_, l, hl, (hl2.trans (hlog1 a hhost)), ?_⟩
  · rw [← hj]; exact (hblkL _ (hlog a hhost)).trans (hlog a hhost)
  · rw [hl3, hj]

/-- bound of the mass of a tuple, from a bound for the unmarked records. -/
theorem piRec_tuple_le (τ : LabelTuple X.S.Ω) (Rb : ℝ)
    (hf : ∀ a n τ', pSame X V i M₀ M₁ A₀ blk B a n τ' →
      blk (Nat.log 2 X.L[a].len) < L0 + 1)
    (hτ : ∀ l, (τ l).isSome ↔ l ∈ V)
    (htb : (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a _ τ' =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧ τ' = τ ∧
        ¬ X.Marked M₀ a (τ.restrict (V.erase i))) ≤ Rb) :
    ∑ j ∈ Finset.range (L0 + 1), piRec X V i M₀ M₁ Lsel A₀ blk B τ j ≤ Rb := by
  have _ := hτ
  rw [sum_piRec_tuple X V i M₀ M₁ Lsel A₀ blk B L0 τ hf]
  refine le_trans (mul_le_mul_of_nonneg_left (recMass_mono X V Lsel _ _ ?_) (by positivity)) htb
  rintro a n τ' ⟨⟨hhost, hsurv, -⟩, hτ'⟩
  subst hτ'
  exact ⟨hhost, rfl, hsurv.2.2⟩

theorem piRec_tuple_zero (τ : LabelTuple X.S.Ω)
    (hf : ∀ a n τ', pSame X V i M₀ M₁ A₀ blk B a n τ' →
      blk (Nat.log 2 X.L[a].len) < L0 + 1)
    (hτ : ¬ ∀ l, (τ l).isSome ↔ l ∈ V) :
    ∑ j ∈ Finset.range (L0 + 1), piRec X V i M₀ M₁ Lsel A₀ blk B τ j = 0 := by
  rw [sum_piRec_tuple X V i M₀ M₁ Lsel A₀ blk B L0 τ hf,
    recMass_eq_zero X V Lsel (fun a _n τ'' hτ'' hP => hτ ?_), mul_zero]
  rw [← hP.2]; exact hτ''

open Classical in
/-- the one-label comparison of the masses `π`, reduced to the records with `k_a = k`. -/
theorem piRec_single (hlog : ∀ a : Fin X.L.length, subdivisionHost X.A X.L M₀ X.L[a] = B →
      Nat.log 2 X.L[a].len ≤ L0)
    (ι : Fin m) (hι : ι ∈ V) (u : X.S.Ω ι) (j : ℕ) :
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => τ ι = some u),
        piRec X V i M₀ M₁ Lsel A₀ blk B τ j ≤
      ∑ k ∈ (Finset.range (L0 + 1)).filter (fun k => blk k = j),
        (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ' =>
          subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k ∧ τ' ι = some u ∧
          (∀ l ∈ V, ∑ v, X.S.h l v (X.L[a].center + b l * n) ≤ A₀) ∧
          ¬ X.Marked M₀ a (Function.update (fun _ => none) ι (some u))) := by
  classical
  set F := Finset.univ.filter (fun τ : LabelTuple X.S.Ω => τ ι = some u) with hF
  set Ck := (Finset.range (L0 + 1)).filter (fun k => blk k = j) with hCk
  have h1 := recMass_partition X V Lsel F (fun a n τ' => τ')
    (fun a n τ' => pSame X V i M₀ M₁ A₀ blk B a n τ' ∧ blk (Nat.log 2 X.L[a].len) = j ∧
      τ' ι = some u)
    (fun a n τ' hP => Finset.mem_filter.2 ⟨Finset.mem_univ _, hP.2.2⟩)
  have h2 : ∑ τ ∈ F, piRec X V i M₀ M₁ Lsel A₀ blk B τ j =
      (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ' =>
        pSame X V i M₀ M₁ A₀ blk B a n τ' ∧ blk (Nat.log 2 X.L[a].len) = j ∧ τ' ι = some u) := by
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτι : τ ι = some u := (Finset.mem_filter.1 hτ).2
    unfold piRec
    congr 1
    refine recMass_congr X V Lsel fun a n τ' => ?_
    constructor
    · rintro ⟨hP, rfl, hj⟩; exact ⟨⟨hP, hj, hτι⟩, rfl⟩
    · rintro ⟨⟨hP, hj, -⟩, rfl⟩; exact ⟨hP, rfl, hj⟩
  rw [h2]
  have h3 : X.recMass V Lsel (fun a n τ' =>
        pSame X V i M₀ M₁ A₀ blk B a n τ' ∧ blk (Nat.log 2 X.L[a].len) = j ∧ τ' ι = some u) ≤
      X.recMass V Lsel (fun a n τ' => subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ l ∈ V, ∑ v, X.S.h l v (X.L[a].center + b l * n) ≤ A₀) ∧
        ¬ X.Marked M₀ a (Function.update (fun _ => none) ι (some u)) ∧
        τ' ι = some u ∧ Nat.log 2 X.L[a].len ∈ Ck) := by
    refine recMass_mono X V Lsel _ _ ?_
    rintro a n τ' ⟨⟨hhost, hsurv, -⟩, hj, hτι⟩
    refine ⟨hhost, hsurv.1, ?_, hτι, ?_⟩
    · have := hsurv.2.1 ι hι
      rwa [restrict_single_eq τ' ι u hτι] at this
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hlog a hhost)), hj⟩
  have h4 := recMass_partition X V Lsel Ck (fun a n τ' => Nat.log 2 X.L[a].len)
    (fun a n τ' => subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ l ∈ V, ∑ v, X.S.h l v (X.L[a].center + b l * n) ≤ A₀) ∧
        ¬ X.Marked M₀ a (Function.update (fun _ => none) ι (some u)) ∧
        τ' ι = some u ∧ Nat.log 2 X.L[a].len ∈ Ck)
    (fun a n τ' hY => hY.2.2.2.2)
  refine le_trans (mul_le_mul_of_nonneg_left (h3.trans (le_of_eq h4.symm)) (by positivity))
    (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  refine recMass_congr X V Lsel fun a n τ' => ?_
  constructor
  · rintro ⟨⟨hhost, hheight, hnm, hτι, -⟩, hk'⟩; exact ⟨hhost, hk', hτι, hheight, hnm⟩
  · rintro ⟨hhost, hk', hτι, hheight, hnm⟩
    exact ⟨⟨hhost, hheight, hnm, hτι, hk' ▸ hk⟩, hk'⟩

end

end AvoidTuple

end MultilinearJumps

end
