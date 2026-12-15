module

public import MultipleRecurrence.Paper.AvoidDefs

/-! # Lemma `avoid`: rescaling and blocks (A8a, A8b)

Removing the errors of the comparisons by rescaling (`rescale_constraints`) and cutting an
`η`-sequence into blocks of mass about `1/D₁` (`exists_blocks`). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidBlock

/-- one step of the rescaling: scale the weights on `T` down so that their sum is `≤ β`. -/
theorem rescale_step {ι : Type} [Fintype ι] (π : ι → ℝ) (hπ : ∀ x, 0 ≤ π x)
    (T : Finset ι) (β e : ℝ) (hβ : 0 ≤ β) (he : 0 ≤ e) (h : ∑ x ∈ T, π x ≤ β + e) :
    ∃ π' : ι → ℝ, (∀ x, 0 ≤ π' x ∧ π' x ≤ π x) ∧
      ∑ x ∈ T, π' x ≤ β ∧ ∑ x, π x - ∑ x, π' x ≤ e := by
  classical
  by_cases hle : ∑ x ∈ T, π x ≤ β
  · exact ⟨π, fun x => ⟨hπ x, le_rfl⟩, hle, by simpa using he⟩
  · have hle' : β < ∑ x ∈ T, π x := not_le.1 hle
    set u := ∑ x ∈ T, π x with hu
    have hu0 : 0 < u := lt_of_le_of_lt hβ hle'
    set lam := β / u with hlam
    have hlam0 : 0 ≤ lam := div_nonneg hβ hu0.le
    have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one hu0]; exact hle'.le
    have hlu : lam * u = β := by rw [hlam, div_mul_cancel₀ _ hu0.ne']
    have hf : ∀ x, (if x ∈ T then lam * π x else π x) =
        π x - (1 - lam) * (if x ∈ T then π x else 0) := by
      intro x; split_ifs <;> ring
    refine ⟨fun x => if x ∈ T then lam * π x else π x, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ T
      · simp only [hx, ↓reduceIte]
        exact ⟨mul_nonneg hlam0 (hπ x), by nlinarith [hπ x]⟩
      · simp only [hx, ↓reduceIte]
        exact ⟨hπ x, le_rfl⟩
    · have : ∑ x ∈ T, (if x ∈ T then lam * π x else π x) = ∑ x ∈ T, lam * π x :=
        Finset.sum_congr rfl fun x hx => by simp [hx]
      rw [this, ← Finset.mul_sum, ← hu, hlu]
    · simp only [hf, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← hu]
      have : (1 - lam) * u = u - β := by rw [sub_mul, one_mul, hlu]
      rw [this]
      linarith

end AvoidBlock

/-- (A8a) removing the errors by rescaling, one comparison at a time. -/
theorem rescale_constraints {ι Cmp : Type} [Fintype ι] [Fintype Cmp] (π : ι → ℝ)
    (hπ : ∀ x, 0 ≤ π x) (T : Cmp → Finset ι) (β e : Cmp → ℝ) (hβ : ∀ c, 0 ≤ β c)
    (he : ∀ c, 0 ≤ e c) (h : ∀ c, ∑ x ∈ T c, π x ≤ β c + e c) :
    ∃ π' : ι → ℝ, (∀ x, 0 ≤ π' x ∧ π' x ≤ π x) ∧ (∀ c, ∑ x ∈ T c, π' x ≤ β c) ∧
      ∑ x, π x - ∑ x, π' x ≤ ∑ c, e c := by
  classical
  have key : ∀ S : Finset Cmp, ∃ π' : ι → ℝ, (∀ x, 0 ≤ π' x ∧ π' x ≤ π x) ∧
      (∀ c ∈ S, ∑ x ∈ T c, π' x ≤ β c) ∧ ∑ x, π x - ∑ x, π' x ≤ ∑ c ∈ S, e c := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨π, fun x => ⟨hπ x, le_rfl⟩, by simp, by simp⟩
    | insert c₀ S hc₀ ih =>
      obtain ⟨π₁, h1, h2, h3⟩ := ih
      have hc : ∑ x ∈ T c₀, π₁ x ≤ β c₀ + e c₀ :=
        (Finset.sum_le_sum fun x _ => (h1 x).2).trans (h c₀)
      obtain ⟨π₂, g1, g3, g4⟩ := AvoidBlock.rescale_step π₁ (fun x => (h1 x).1) (T c₀) (β c₀)
        (e c₀) (hβ c₀) (he c₀) hc
      refine ⟨π₂, fun x => ⟨(g1 x).1, (g1 x).2.trans (h1 x).2⟩, ?_, ?_⟩
      · intro c hc'
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact g3
        · exact (Finset.sum_le_sum fun x _ => (g1 x).2).trans (h2 c hc')
      · rw [Finset.sum_insert hc₀]
        linarith
  obtain ⟨π', h1, h2, h3⟩ := key Finset.univ
  exact ⟨π', h1, fun c => h2 c (Finset.mem_univ c), h3⟩

namespace AvoidBlock

/-- the greedy block construction: `(block number, mass so far in the current block)`. -/
noncomputable def blkSt (η : ℕ → ℝ) (D : ℝ) : ℕ → ℕ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    if 1 / D ≤ (blkSt η D k).2 + η k then ((blkSt η D k).1 + 1, 0)
    else ((blkSt η D k).1, (blkSt η D k).2 + η k)

variable (η : ℕ → ℝ) (D : ℝ)

theorem blkSt_succ_fst_cases (k : ℕ) :
    (blkSt η D (k + 1)).1 = (blkSt η D k).1 + 1 ∨ (blkSt η D (k + 1)).1 = (blkSt η D k).1 := by
  simp only [blkSt]
  split_ifs <;> simp

theorem blkSt_acc_bounds (hη : ∀ k, 0 ≤ η k) (hD : 0 < D) :
    ∀ k, 0 ≤ (blkSt η D k).2 ∧ (blkSt η D k).2 < 1 / D := by
  intro k
  induction k with
  | zero => simp [blkSt, hD]
  | succ k ih =>
    simp only [blkSt]
    split_ifs with h
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨add_nonneg ih.1 (hη k), not_le.1 h⟩

theorem blkSt_mass_le :
    ∀ k, (blkSt η D k).1 / D + (blkSt η D k).2 ≤ ∑ i ∈ Finset.range k, η i := by
  intro k
  induction k with
  | zero => simp [blkSt]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp only [blkSt]
    split_ifs with h
    · push_cast
      have : ((blkSt η D k).1 + 1 : ℝ) / D = (blkSt η D k).1 / D + 1 / D := by ring
      rw [this]
      linarith
    · linarith

theorem blkSt_mono : Monotone (fun k => (blkSt η D k).1) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rcases blkSt_succ_fst_cases η D k with h | h <;> omega

theorem blkSt_acc_eq :
    ∀ k, (blkSt η D k).2 =
      ∑ i ∈ (Finset.range k).filter (fun i => (blkSt η D i).1 = (blkSt η D k).1), η i := by
  intro k
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.filter_empty, Finset.sum_empty]
    rfl
  | succ k ih =>
    by_cases h : 1 / D ≤ (blkSt η D k).2 + η k
    · have e1 : blkSt η D (k + 1) = ((blkSt η D k).1 + 1, 0) := by simp only [blkSt, h, ↓reduceIte]
      rw [e1]
      simp only
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      exfalso
      have hi' := Finset.mem_filter.1 hi
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi'.1)
      have := blkSt_mono η D hik
      simp only at this
      omega
    · have e1 : blkSt η D (k + 1) = ((blkSt η D k).1, (blkSt η D k).2 + η k) := by
        simp only [blkSt, h, ↓reduceIte]
      rw [e1]
      simp only
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [ite_true]
      rw [Finset.sum_insert (by simp), ih]
      ring

end AvoidBlock

/-- (A8b) blocks of `η`-mass about `1/D₁`. -/
theorem exists_blocks (L0 : ℕ) (η : ℕ → ℝ) (hη : ∀ k, 0 ≤ η k)
    (hsum : ∀ t : Finset ℕ, ∑ k ∈ t, η k ≤ 1) (D₁ : ℕ) (hD₁ : 1 ≤ D₁)
    (hatom : ∀ k, η k ≤ 1 / D₁) :
    ∃ blk : ℕ → ℕ, blk 0 = 0 ∧ (∀ k < L0, blk k ≤ blk (k + 1) ∧ blk (k + 1) ≤ blk k + 1) ∧
      blk L0 ≤ D₁ ∧
      ∀ j, ∑ k ∈ (Finset.range (L0 + 1)).filter (fun k => blk k = j), η k ≤ 2 / D₁ := by
  have hD : (0 : ℝ) < D₁ := by exact_mod_cast hD₁
  refine ⟨fun k => (AvoidBlock.blkSt η (D₁ : ℝ) k).1, rfl, ?_, ?_, ?_⟩
  · intro k _
    rcases AvoidBlock.blkSt_succ_fst_cases η (D₁ : ℝ) k with h | h <;> simp only <;> omega
  · have h1 := AvoidBlock.blkSt_mass_le η (D₁ : ℝ) L0
    have h2 := (AvoidBlock.blkSt_acc_bounds η (D₁ : ℝ) hη hD L0).1
    have h3 := hsum (Finset.range L0)
    have h4 : ((AvoidBlock.blkSt η (D₁ : ℝ) L0).1 : ℝ) / D₁ ≤ 1 := by linarith
    rw [div_le_one hD] at h4
    exact_mod_cast h4
  · intro j
    set T := (Finset.range (L0 + 1)).filter (fun k => (AvoidBlock.blkSt η (D₁ : ℝ) k).1 = j)
      with hT
    rcases T.eq_empty_or_nonempty with hE | hne
    · rw [hE, Finset.sum_empty]; positivity
    set ks := T.max' hne with hks
    have hksT : ks ∈ T := Finset.max'_mem T hne
    have hkj : (AvoidBlock.blkSt η (D₁ : ℝ) ks).1 = j := (Finset.mem_filter.1 hksT).2
    have hsub : T ⊆ insert ks ((Finset.range ks).filter
        (fun i => (AvoidBlock.blkSt η (D₁ : ℝ) i).1 = (AvoidBlock.blkSt η (D₁ : ℝ) ks).1)) := by
      intro i hi
      have hile : i ≤ ks := T.le_max' i hi
      rcases hile.eq_or_lt with h | h
      · exact Finset.mem_insert.2 (Or.inl h)
      · refine Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_range.2 h, ?_⟩))
        rw [hkj]; exact (Finset.mem_filter.1 hi).2
    calc ∑ k ∈ T, η k
        ≤ ∑ k ∈ insert ks ((Finset.range ks).filter
          (fun i => (AvoidBlock.blkSt η (D₁ : ℝ) i).1 = (AvoidBlock.blkSt η (D₁ : ℝ) ks).1)), η k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hη i
      _ = η ks + (AvoidBlock.blkSt η (D₁ : ℝ) ks).2 := by
          rw [Finset.sum_insert (by simp), AvoidBlock.blkSt_acc_eq η (D₁ : ℝ) ks]
      _ ≤ 2 / D₁ := by
          have := (AvoidBlock.blkSt_acc_bounds η (D₁ : ℝ) hη hD ks).2
          have := hatom ks
          have e : (2 : ℝ) / D₁ = 1 / D₁ + 1 / D₁ := by ring
          rw [e]; linarith

end MultilinearJumps

end
