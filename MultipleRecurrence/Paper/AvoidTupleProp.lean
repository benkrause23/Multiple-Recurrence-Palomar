module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.MarksStatements

/-! # Lemma `avoid`: propagation with additive errors

(A8a) removing the errors of finitely many comparisons by rescaling (`AvoidTuple.rescale_aux`), and
(A8d) `propagate_with_errors`: `MarksPropagate` with additive errors in the comparisons. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace AvoidTuple

/-- (A8a) removing the errors by rescaling, one comparison at a time, on a finite index set. -/
theorem rescale_aux {ι Cmp : Type} (s : Finset ι) (π : ι → ℝ) (hπ : ∀ x, 0 ≤ π x)
    (cs : Finset Cmp) (T : Cmp → Finset ι) (hT : ∀ c ∈ cs, T c ⊆ s) (β e : Cmp → ℝ)
    (hβ : ∀ c ∈ cs, 0 ≤ β c) (he : ∀ c ∈ cs, 0 ≤ e c)
    (h : ∀ c ∈ cs, ∑ x ∈ T c, π x ≤ β c + e c) :
    ∃ π' : ι → ℝ, (∀ x, 0 ≤ π' x ∧ π' x ≤ π x) ∧ (∀ c ∈ cs, ∑ x ∈ T c, π' x ≤ β c) ∧
      ∑ x ∈ s, π x - ∑ x ∈ s, π' x ≤ ∑ c ∈ cs, e c := by
  classical
  induction cs using Finset.induction_on with
  | empty => exact ⟨π, fun x => ⟨hπ x, le_rfl⟩, by simp, by simp⟩
  | insert c0 cs hc0 ih =>
    obtain ⟨π', hπ', hb, hs⟩ := ih (fun c hc => hT c (Finset.mem_insert_of_mem hc))
      (fun c hc => hβ c (Finset.mem_insert_of_mem hc))
      (fun c hc => he c (Finset.mem_insert_of_mem hc))
      (fun c hc => h c (Finset.mem_insert_of_mem hc))
    have hc0T := hT c0 (Finset.mem_insert_self _ _)
    have hβ0 := hβ c0 (Finset.mem_insert_self _ _)
    have he0 := he c0 (Finset.mem_insert_self _ _)
    have h0 := h c0 (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hc0]
    by_cases hu : ∑ x ∈ T c0, π' x ≤ β c0
    · refine ⟨π', hπ', ?_, by linarith⟩
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hu
      · exact hb c hc
    · push Not at hu
      set u := ∑ x ∈ T c0, π' x with hudef
      have hupos : 0 < u := lt_of_le_of_lt hβ0 hu
      set lam : ℝ := β c0 / u with hlam
      have hlam0 : 0 ≤ lam := div_nonneg hβ0 hupos.le
      have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one hupos]; exact hu.le
      refine ⟨fun x => if x ∈ T c0 then lam * π' x else π' x, ?_, ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ T c0
        · simp only [hx, ite_true]
          exact ⟨mul_nonneg hlam0 (hπ' x).1, (mul_le_of_le_one_left (hπ' x).1 hlam1).trans
            (hπ' x).2⟩
        · simp only [hx, ite_false]; exact hπ' x
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · have : ∑ x ∈ T c, (if x ∈ T c then lam * π' x else π' x) = ∑ x ∈ T c, lam * π' x :=
            Finset.sum_congr rfl fun x hx => by simp [hx]
          rw [this, ← Finset.mul_sum, ← hudef, hlam, div_mul_cancel₀ _ hupos.ne']
        · refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hb c hc)
          by_cases hx : x ∈ T c0
          · simp only [hx, ite_true]
            exact mul_le_of_le_one_left (hπ' x).1 hlam1
          · simp only [hx, ite_false, le_refl]
      · have hdiff : ∑ x ∈ s, π' x - ∑ x ∈ s, (if x ∈ T c0 then lam * π' x else π' x) =
            ∑ x ∈ T c0, (1 - lam) * π' x := by
          rw [← Finset.sum_sub_distrib]
          have : ∀ x ∈ s, π' x - (if x ∈ T c0 then lam * π' x else π' x) =
              if x ∈ T c0 then (1 - lam) * π' x else 0 := by
            intro x _
            split_ifs <;> ring
          rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
          congr 1
          ext x; simp only [Finset.mem_filter]
          exact ⟨fun hx => hx.2, fun hx => ⟨hc0T hx, hx⟩⟩
        have hle : u ≤ ∑ x ∈ T c0, π x :=
          Finset.sum_le_sum fun x _ => (hπ' x).2
        have : ∑ x ∈ T c0, (1 - lam) * π' x = u - β c0 := by
          rw [← Finset.mul_sum, ← hudef, hlam]
          field_simp
        linarith

end AvoidTuple

open Classical in
set_option linter.unusedFintypeInType false in
/-- (A8d) `twomarks` part (2) with additive errors in the comparisons
(rescaling + `MarksPropagate`). -/
theorem propagate_with_errors {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] (b : Fin m → ℤ)
    (J : LabelTuple Ω → Finset ℕ) (C : ℕ) (CQ : ℝ) (hprop : MarksPropagate b J C CQ)
    (V : Finset (Fin m)) (hV : 2 ≤ V.card) (Bc D γ : ℝ) (hB : 1 ≤ Bc) (hD : 1 ≤ D) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) :
    ∃ Rs : ℝ, 1 ≤ Rs ∧ Rs ≤ (2 + CQ + Bc + D + γ⁻¹) ^ C ∧
    ∀ (L0 : ℕ) (blk : ℕ → ℕ), blk 0 = 0 →
      (∀ k < L0, blk k ≤ blk (k + 1) ∧ blk (k + 1) ≤ blk k + 1) →
    ∀ (n₀ : ℕ) [NeZero n₀], n₀.Prime → Rs ≤ n₀ →
    ∀ hs : (i : Fin m) → Ω i → ZMod n₀ → ℝ, (∀ i u y, 0 ≤ hs i u y) → (∀ i y, ∑ u, hs i u y ≤ 1) →
    ∀ (η : ℕ → ℝ) (μ : (i : Fin m) → Ω i → ℝ), (∀ k, 0 ≤ η k) → (∀ t : Finset ℕ, ∑ k ∈ t, η k ≤ 1) →
      (∀ k, η k ≤ 1 / Rs) → (∀ i u, 0 ≤ μ i u) → (∀ i ∈ V, ∑ u, μ i u = 1) →
    ∀ π : LabelTuple Ω → ℕ → ℝ, (∀ τ j, 0 ≤ π τ j) →
      (∀ τ j, π τ j ≠ 0 → (∀ i, (τ i).isSome ↔ i ∈ V) ∧ j ≤ L0 ∧
        ∃ k ∈ J τ, k ≤ L0 ∧ blk k = j) →
      ∑ τ, ∑ j ∈ Finset.range (L0 + 1), π τ j ≤ 1 →
    ∀ (errT : LabelTuple Ω → ℝ) (errL : ℕ → (i : Fin m) → Ω i → ℝ), (∀ τ, 0 ≤ errT τ) →
      (∀ j i u, 0 ≤ errL j i u) →
      (∀ τ, ∑ j ∈ Finset.range (L0 + 1), π τ j ≤
        D * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
          ∏ i, (τ i).elim 1 (fun u => hs i u (x + (b i : ZMod n₀) * n))) + errT τ) →
      (∀ j i, i ∈ V → ∀ u, ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple Ω => τ i = some u),
        π τ j ≤ Bc * η j * μ i u + errL j i u) →
      ∑ τ, ∑ j ∈ Finset.range (L0 + 1), π τ j <
        γ + ∑ τ, errT τ + ∑ j ∈ Finset.range (L0 + 1), ∑ i, ∑ u, errL j i u := by
  obtain ⟨Rs, hRs1, hRs2, H⟩ := hprop V hV Bc D γ hB hD hγ0 hγ1
  refine ⟨Rs, hRs1, hRs2, ?_⟩
  intro L0 blk hblk0 hblk n₀ _ hn₀ hRsn hs hs0 hs1 η μ hη0 hηs hηR hμ0 hμ1 π hπ0 hπsupp hπ1
    errT errL herrT herrL htup hsing
  -- the index set and the comparisons
  let s : Finset (LabelTuple Ω × ℕ) := Finset.univ ×ˢ Finset.range (L0 + 1)
  let cyc : LabelTuple Ω → ℝ := fun τ => (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
    ∏ i, (τ i).elim 1 (fun u => hs i u (x + (b i : ZMod n₀) * n))
  have hcyc : ∀ τ, 0 ≤ cyc τ := by
    intro τ
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun n _ => ?_)
    refine Finset.prod_nonneg fun i _ => ?_
    cases hi : τ i with
    | none => simp
    | some u => simpa using hs0 i u _
  let Cmp := LabelTuple Ω ⊕ (ℕ × Σ i, Ω i)
  let cs : Finset Cmp := (Finset.univ : Finset (LabelTuple Ω)).disjSum
    ((Finset.range (L0 + 1)) ×ˢ (Finset.univ : Finset (Σ i, Ω i)))
  let T : Cmp → Finset (LabelTuple Ω × ℕ) := fun c =>
    match c with
    | Sum.inl τ => s.filter (fun p : LabelTuple Ω × ℕ => p.1 = τ)
    | Sum.inr (j, ⟨i, u⟩) =>
        if i ∈ V then s.filter (fun p : LabelTuple Ω × ℕ => p.1 i = some u ∧ p.2 = j) else ∅
  let β : Cmp → ℝ := fun c =>
    match c with
    | Sum.inl τ => D * cyc τ
    | Sum.inr (j, ⟨i, u⟩) => if i ∈ V then Bc * η j * μ i u else 0
  let e : Cmp → ℝ := fun c =>
    match c with
    | Sum.inl τ => errT τ
    | Sum.inr (j, ⟨i, u⟩) => if i ∈ V then errL j i u else 0
  have hTinl : ∀ τ, T (Sum.inl τ) = Finset.image (fun j => (τ, j)) (Finset.range (L0 + 1)) := by
    intro τ
    ext ⟨τ', j⟩
    simp only [T, s]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hj, rfl⟩; exact ⟨j, hj, rfl, rfl⟩
    · rintro ⟨j', hj', rfl, rfl⟩; exact ⟨hj', rfl⟩
  have hTinr : ∀ j i u, i ∈ V → j < L0 + 1 → T (Sum.inr (j, ⟨i, u⟩)) = Finset.image
      (fun τ => (τ, j)) (Finset.univ.filter (fun τ : LabelTuple Ω => τ i = some u)) := by
    intro j i u hi hj
    ext ⟨τ', j'⟩
    simp only [T, hi, ite_true, s]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h1, rfl⟩; exact ⟨τ', h1, rfl, rfl⟩
    · rintro ⟨τ'', h1, rfl, rfl⟩; exact ⟨hj, h1, rfl⟩
  have hTs : ∀ c ∈ cs, T c ⊆ s := by
    intro c _
    rcases c with τ | ⟨j, ⟨i, u⟩⟩
    · exact Finset.filter_subset _ _
    · simp only [T]; split_ifs
      · exact Finset.filter_subset _ _
      · exact Finset.empty_subset _
  have hβ : ∀ c ∈ cs, 0 ≤ β c := by
    intro c _
    rcases c with τ | ⟨j, ⟨i, u⟩⟩
    · exact mul_nonneg (by linarith) (hcyc τ)
    · simp only [β]; split_ifs
      · exact mul_nonneg (mul_nonneg (by linarith) (hη0 j)) (hμ0 i u)
      · exact le_rfl
  have he : ∀ c ∈ cs, 0 ≤ e c := by
    intro c _
    rcases c with τ | ⟨j, ⟨i, u⟩⟩
    · exact herrT τ
    · simp only [e]; split_ifs
      · exact herrL j i u
      · exact le_rfl
  have hπ' : ∀ x : LabelTuple Ω × ℕ, 0 ≤ π x.1 x.2 := fun x => hπ0 x.1 x.2
  have hinj1 : ∀ τ : LabelTuple Ω, Function.Injective (fun j : ℕ => (τ, j)) :=
    fun τ j j' h => (Prod.mk.inj h).2
  have hinj2 : ∀ j : ℕ, Function.Injective (fun τ : LabelTuple Ω => (τ, j)) :=
    fun j τ τ' h => (Prod.mk.inj h).1
  have hcomp : ∀ c ∈ cs, ∑ x ∈ T c, π x.1 x.2 ≤ β c + e c := by
    intro c hc
    rcases c with τ | ⟨j, ⟨i, u⟩⟩
    · rw [hTinl, Finset.sum_image (fun j _ j' _ hjj => hinj1 τ hjj)]
      exact htup τ
    · have hc' : j < L0 + 1 :=
        Finset.mem_range.1 (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hc)).1
      by_cases hi : i ∈ V
      · rw [hTinr j i u hi hc', Finset.sum_image (fun τ _ τ' _ hjj => hinj2 j hjj)]
        simp only [β, e, hi, ite_true]
        exact hsing j i hi u
      · have hT0 : T (Sum.inr (j, ⟨i, u⟩)) = ∅ := by simp [T, hi]
        rw [hT0, Finset.sum_empty]
        simp [β, e, hi]
  obtain ⟨π', hπ'b, hπ'c, hπ's⟩ := AvoidTuple.rescale_aux s
    (fun x : LabelTuple Ω × ℕ => π x.1 x.2) hπ' cs T hTs β e hβ he hcomp
  have hz : ∀ τ j, ¬ j < L0 + 1 → π τ j = 0 := by
    intro τ j hj
    by_contra hne
    have := (hπsupp τ j hne).2.1
    omega
  have hsum_s : ∀ f : LabelTuple Ω × ℕ → ℝ,
      ∑ x ∈ s, f x = ∑ τ, ∑ j ∈ Finset.range (L0 + 1), f (τ, j) := by
    intro f
    simp only [s]
    rw [Finset.sum_product]
  have hmain := H L0 blk hblk0 hblk n₀ hn₀ hRsn hs hs0 hs1 η μ hη0 hηs hηR hμ0 hμ1
    (fun τ j => π' (τ, j)) (fun τ j => (hπ'b (τ, j)).1)
    (by
      intro τ j hne
      refine hπsupp τ j ?_
      intro h0
      exact hne (le_antisymm (h0 ▸ (hπ'b (τ, j)).2) (hπ'b (τ, j)).1))
    (by
      refine le_trans ?_ hπ1
      exact Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => (hπ'b (τ, j)).2)
    (fun τ => by
      have := hπ'c (Sum.inl τ) (Finset.inl_mem_disjSum.2 (Finset.mem_univ _))
      rw [hTinl, Finset.sum_image (fun j _ j' _ hjj => hinj1 τ hjj)] at this
      simpa [β, cyc] using this)
    (by
      intro j i hi u
      by_cases hj : j < L0 + 1
      · have := hπ'c (Sum.inr (j, ⟨i, u⟩)) (Finset.inr_mem_disjSum.2
          (Finset.mem_product.2 ⟨Finset.mem_range.2 hj, Finset.mem_univ _⟩))
        rw [hTinr j i u hi hj, Finset.sum_image (fun τ _ τ' _ hjj => hinj2 j hjj)] at this
        simpa [β, hi] using this
      · have h0 : ∀ τ, π' (τ, j) = 0 := fun τ =>
          le_antisymm ((hπ'b (τ, j)).2.trans (hz τ j hj).le) (hπ'b (τ, j)).1
        simp only [h0, Finset.sum_const_zero]
        exact mul_nonneg (mul_nonneg (by linarith) (hη0 j)) (hμ0 i u))
  have hse : ∑ c ∈ cs, e c ≤ ∑ τ, errT τ +
      ∑ j ∈ Finset.range (L0 + 1), ∑ i, ∑ u, errL j i u := by
    rw [Finset.sum_disjSum]
    refine add_le_add le_rfl ?_
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => by
      change (if i ∈ V then errL j i u else 0) ≤ errL j i u
      split_ifs
      · exact le_rfl
      · exact herrL j i u
  have h1 := hπ's
  rw [hsum_s, hsum_s] at h1
  simp only at h1
  linarith

end MultilinearJumps

end
