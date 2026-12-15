module

public import MultipleRecurrence.Paper.MarksStatements
public import MultipleRecurrence.Analysis.PropagationTheorem

/-! # Lemma `twomarks`, part (2): the propagation theorem applied to the slots of `V`

Paper `sources/Multilinear_Jumps_Standalone.tex`, proof of Lemma `twomarks` (lines 897-902):
the marked indices
`k ∈ J_τ` with their block numbers `blk k` as ranks, the N4 spaces as the subspaces, and Theorem
`prop:main` (`propagation_on_progression_law`) applied to the slots in `V` (reindexed by
`V.orderEmbOfFin`, with a null label added to every slot) give the second assertion. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace TwoMarksProof


open Classical in
/-- The conclusion of `MarksPropagate` for one `V` and one `Rs`. -/
def PropConcl {m : ℕ} (b : Fin m → ℤ) {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    (J : LabelTuple Ω → Finset ℕ) (V : Finset (Fin m)) (B D γ Rs : ℝ) : Prop :=
  ∀ (L0 : ℕ) (blk : ℕ → ℕ), blk 0 = 0 → (∀ k < L0, blk k ≤ blk (k + 1) ∧ blk (k + 1) ≤ blk k + 1) →
  ∀ (n0 : ℕ) [NeZero n0], n0.Prime → Rs ≤ n0 →
  ∀ hs : (i : Fin m) → Ω i → ZMod n0 → ℝ, (∀ i u y, 0 ≤ hs i u y) → (∀ i y, ∑ u, hs i u y ≤ 1) →
  ∀ (η : ℕ → ℝ) (μ : (i : Fin m) → Ω i → ℝ), (∀ k, 0 ≤ η k) →
    (∀ t : Finset ℕ, ∑ k ∈ t, η k ≤ 1) → (∀ k, η k ≤ 1 / Rs) →
    (∀ i u, 0 ≤ μ i u) → (∀ i ∈ V, ∑ u, μ i u = 1) →
  ∀ π : LabelTuple Ω → ℕ → ℝ, (∀ τ j, 0 ≤ π τ j) →
    (∀ τ j, π τ j ≠ 0 → (∀ i, (τ i).isSome ↔ i ∈ V) ∧ j ≤ L0 ∧
        ∃ k ∈ J τ, k ≤ L0 ∧ blk k = j) →
    ∑ τ, ∑ j ∈ Finset.range (L0 + 1), π τ j ≤ 1 →
    (∀ τ, ∑ j ∈ Finset.range (L0 + 1), π τ j ≤
      D * ((n0 : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n0, ∑ n : ZMod n0,
        ∏ i, (τ i).elim 1 (fun u => hs i u (x + (b i : ZMod n0) * n)))) →
    (∀ j i, i ∈ V → ∀ u, ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple Ω => τ i = some u),
        π τ j ≤ B * η j * μ i u) →
    ∑ τ, ∑ j ∈ Finset.range (L0 + 1), π τ j < γ

theorem marksPropagate_iff {m : ℕ} (b : Fin m → ℤ) {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    (J : LabelTuple Ω → Finset ℕ) (C : ℕ) (CQ : ℝ) :
    MarksPropagate b J C CQ ↔ ∀ V : Finset (Fin m), 2 ≤ V.card → ∀ B D γ : ℝ, 1 ≤ B → 1 ≤ D →
      0 < γ → γ < 1 → ∃ Rs : ℝ, 1 ≤ Rs ∧ Rs ≤ (2 + CQ + B + D + γ⁻¹) ^ C ∧
        PropConcl b J V B D γ Rs := Iff.rfl

theorem PropConcl.mono {m : ℕ} {b : Fin m → ℤ} {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    {J : LabelTuple Ω → Finset ℕ} {V : Finset (Fin m)} {B D γ Rs Rs' : ℝ}
    (h : PropConcl b J V B D γ Rs) (h1 : 0 < Rs) (h2 : Rs ≤ Rs') : PropConcl b J V B D γ Rs' := by
  intro L0 blk hb0 hblk n0 _ hn0 hRs hs hs0 hs1 η μ hη0 hη1 hηle hμ0 hμ1 π hπ0 hπsupp hπ1 hπν hπμ
  refine h L0 blk hb0 hblk n0 hn0 (h2.trans hRs) hs hs0 hs1 η μ hη0 hη1 (fun k => ?_) hμ0 hμ1 π
    hπ0 hπsupp hπ1 hπν hπμ
  refine (hηle k).trans ?_
  exact one_div_le_one_div_of_le h1 h2


section Adapter

variable {m n : ℕ} {Ω : Fin m → Type}

/-- Restriction of label vectors to the slots `e i`, with a null label. -/
noncomputable def phiMap (d : ℕ) (e : Fin n → Fin m) :
    ((Σ i, Ω i) → Fin d → ℝ) →ₗ[ℝ] ((i : Fin n) → Option (Ω (e i)) → Fin d → ℝ) where
  toFun x i o := o.elim 0 (fun u => x ⟨e i, u⟩)
  map_add' := by
    intro x y
    funext i o
    cases o <;> simp
  map_smul' := by
    intro r x
    funext i o
    cases o <;> simp

theorem phiMap_some (d : ℕ) (e : Fin n → Fin m) (x : (Σ i, Ω i) → Fin d → ℝ) (i : Fin n)
    (u : Ω (e i)) : phiMap d e x i (some u) = x ⟨e i, u⟩ := rfl

theorem phiMap_none (d : ℕ) (e : Fin n → Fin m) (x : (Σ i, Ω i) → Fin d → ℝ) (i : Fin n) :
    phiMap d e x i none = 0 := rfl

theorem phiMap_injOn (d : ℕ) (e : Fin n → Fin m) (V : Finset (Fin m))
    (hV : ∀ i, i ∈ V ↔ ∃ i', e i' = i) {x y : (Σ i, Ω i) → Fin d → ℝ}
    (hx : ∀ ℓ : Σ i, Ω i, ℓ.1 ∉ V → x ℓ = 0) (hy : ∀ ℓ : Σ i, Ω i, ℓ.1 ∉ V → y ℓ = 0)
    (hxy : phiMap d e x = phiMap d e y) : x = y := by
  funext ℓ
  obtain ⟨i, u⟩ := ℓ
  by_cases hi : i ∈ V
  · obtain ⟨i', rfl⟩ := (hV i).1 hi
    simpa [phiMap_some] using funext (congrFun (congrFun (congrFun hxy i') (some u)))
  · rw [hx ⟨i, u⟩ hi, hy ⟨i, u⟩ hi]

/-- Vectors supported on the slots of `V`. -/
def supportedOn (Ω : Fin m → Type) (d : ℕ) (V : Finset (Fin m)) :
    Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ) where
  carrier := {x | ∀ ℓ : Σ i, Ω i, ℓ.1 ∉ V → x ℓ = 0}
  add_mem' := by intro x y hx hy ℓ h; simp [hx ℓ h, hy ℓ h]
  zero_mem' := by intro ℓ _; rfl
  smul_mem' := by intro r x hx ℓ h; simp [hx ℓ h]

theorem le_of_map_le (d : ℕ) (e : Fin n → Fin m) (V : Finset (Fin m))
    (hV : ∀ i, i ∈ V ↔ ∃ i', e i' = i) {M : ℕ} (A : Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ))
    (Bs : Fin M → Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ)) (hA : A ≤ supportedOn Ω d V)
    (hB : ∀ j, Bs j ≤ supportedOn Ω d V)
    (h : A.map (phiMap d e) ≤ ⨆ j, (Bs j).map (phiMap d e)) : A ≤ ⨆ j, Bs j := by
  intro x hx
  have h1 : phiMap d e x ∈ ⨆ j, (Bs j).map (phiMap d e) := h (Submodule.mem_map_of_mem hx)
  rw [← Submodule.map_iSup] at h1
  obtain ⟨w, hw, hwx⟩ := Submodule.mem_map.1 h1
  have hwV : w ∈ supportedOn Ω d V := (iSup_le hB) hw
  have := phiMap_injOn d e V hV (x := w) (y := x) hwV (hA hx) hwx
  rw [this] at hw
  exact hw

end Adapter


theorem core_V {m : ℕ} (b : Fin m → ℤ) (hb : Function.Injective b) (Csep : ℝ) (hCsep : 1 ≤ Csep)
    (V : Finset (Fin m)) (hV : 2 ≤ V.card) :
    ∃ C0 : ℝ, ∀ (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] (p : ℝ) (d : ℕ)
      (J : LabelTuple Ω → Finset ℕ) (L : LabelTuple Ω → ℕ → Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ)),
      2 ≤ p → 1 ≤ d → (∀ i, (Fintype.card (Ω i) : ℝ) + 1 ≤ Real.exp p) →
      (∀ τ k, L τ k ≤ tupleCoordinates d τ) →
      (∀ (M : ℕ) (τ : LabelTuple Ω) (k : ℕ) (τs : Fin M → LabelTuple Ω) (ks : Fin M → ℕ),
        k ∈ J τ → (∀ j, ks j ∈ J (τs j)) → (2 + p + d + M) ^ Csep ≤ (k : ℝ) →
        (∀ j, (k : ℝ) + (2 + p + d + M) ^ Csep ≤ ks j) → ¬ L τ k ≤ ⨆ j, L (τs j) (ks j)) →
      ∀ B D γ : ℝ, 1 ≤ B → 1 ≤ D → 0 < γ → γ < 1 →
        PropConcl b J V B D γ ((2 + p + d + B + D + γ⁻¹) ^ C0) := by
  classical
  set e : Fin V.card ↪o Fin m := V.orderEmbOfFin rfl with he
  have hinj : Function.Injective (fun i => b (e i)) := hb.comp e.injective
  obtain ⟨C0, hC0⟩ := propagation_on_progression_law V.card hV (fun i => b (e i)) hinj Csep hCsep
  refine ⟨C0, ?_⟩
  intro Ω _ p d J L hp hd hcard hL hsep B D γ hB hD hγ0 hγ1 L0 blk hb0 hblk n0 _ hn0 hRs hs hs0 hs1
    η μ hη0 hη1 hηle hμ0 hμ1 π hπ0 hπsupp hπ1 hπν hπμ
  have : Fact n0.Prime := ⟨hn0⟩
  have hmemV : ∀ i, i ∈ V ↔ ∃ i', e i' = i := by
    intro i
    constructor
    · intro hi
      have : i ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hi
      exact this
    · rintro ⟨i', rfl⟩; exact Finset.orderEmbOfFin_mem V rfl i'
  let h' : (i : Fin V.card) → Option (Ω (e i)) → ZMod n0 → ℝ := fun i o y =>
    o.elim (1 - ∑ u, hs (e i) u y) (fun u => hs (e i) u y)
  let R := {x : LabelTuple Ω × Fin (L0 + 1) // π x.1 (x.2 : ℕ) ≠ 0}
  have hwit : ∀ x : R, ∃ k ∈ J x.1.1, k ≤ L0 ∧ blk k = (x.1.2 : ℕ) :=
    fun x => (hπsupp _ _ x.2).2.2
  let kw : R → ℕ := fun x => Classical.choose (hwit x)
  have kw_mem : ∀ x : R, kw x ∈ J x.1.1 := fun x => (Classical.choose_spec (hwit x)).1
  have kw_le : ∀ x : R, kw x ≤ L0 := fun x => (Classical.choose_spec (hwit x)).2.1
  have kw_blk : ∀ x : R, blk (kw x) = (x.1.2 : ℕ) := fun x => (Classical.choose_spec (hwit x)).2.2
  have hsupp : ∀ x : R, ∀ i, (x.1.1 i).isSome ↔ i ∈ V := fun x => (hπsupp _ _ x.2).1
  set base : ℝ := 2 + p + d + B + D + γ⁻¹ with hbase
  have hγinv : 1 < γ⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hγ0]; simpa using hγ1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase1 : 1 ≤ base := by rw [hbase]; linarith
  have hbase0 : 0 < base := by linarith
  have hηle' : ∀ k, η k ≤ base ^ (-C0) := by
    intro k
    rw [Real.rpow_neg hbase0.le, ← one_div]
    exact hηle k
  let T : R → (i : Fin V.card) → Option (Ω (e i)) := fun x i => x.1.1 (e i)
  let K : R → ℕ := fun x => (x.1.2 : ℕ)
  let L' : R → Submodule ℝ ((i : Fin V.card) → Option (Ω (e i)) → Fin d → ℝ) :=
    fun x => (L x.1.1 (kw x)).map (phiMap d e)
  let μ' : (i : Fin V.card) → Option (Ω (e i)) → ℝ := fun i o => o.elim 0 (fun u => μ (e i) u)
  let π' : R → ℝ := fun x => π x.1.1 (x.1.2 : ℕ)
  have hsum_eq : ∑ τ, ∑ j ∈ Finset.range (L0 + 1), π τ j = ∑ x : R, π' x := by
    have h1 : ∀ τ : LabelTuple Ω, ∑ j ∈ Finset.range (L0 + 1), π τ j =
        ∑ j : Fin (L0 + 1), π τ (j : ℕ) := fun τ =>
      (Fin.sum_univ_eq_sum_range (fun j => π τ j) (L0 + 1)).symm
    simp_rw [h1]
    rw [← Fintype.sum_prod_type (f := fun z : LabelTuple Ω × Fin (L0 + 1) => π z.1 (z.2 : ℕ))]
    rw [← Finset.sum_filter_ne_zero]
    exact Finset.sum_subtype _ (fun z => by simp) (fun z : LabelTuple Ω × Fin (L0 + 1) =>
      π z.1 (z.2 : ℕ))
  have hcardO : ∀ i : Fin V.card, (Fintype.card (Option (Ω (e i))) : ℝ) ≤ Real.exp p := by
    intro i; rw [Fintype.card_option]; push_cast; exact hcard _
  have hh0 : ∀ (i : Fin V.card) (o : Option (Ω (e i))) (y : ZMod n0), 0 ≤ h' i o y := by
    intro i o y
    cases o with
    | none => simp only [h', Option.elim_none]; linarith [hs1 (e i) y]
    | some u => exact hs0 _ _ _
  have hh1 : ∀ (i : Fin V.card) (y : ZMod n0), ∑ o, h' i o y = 1 := by
    intro i y
    rw [Fintype.sum_option]
    simp [h']
  have hπ'0 : ∀ x : R, 0 ≤ π' x := fun x => hπ0 _ _
  have hπ'1 : ∑ x : R, π' x ≤ 1 := by rw [← hsum_eq]; exact hπ1
  have hLv : ∀ (x : R), ∀ v ∈ L' x, ∀ (i : Fin V.card) (o : Option (Ω (e i))),
      o ≠ T x i → v i o = 0 := by
    intro x v hv i o ho
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
    cases o with
    | none => rfl
    | some u =>
      rw [phiMap_some]
      exact hL _ _ hw ⟨e i, u⟩ (fun h => ho (h.symm))
  have hμ'0 : ∀ (i : Fin V.card) (o : Option (Ω (e i))), 0 ≤ μ' i o := by
    intro i o; cases o with
    | none => simp [μ']
    | some u => exact hμ0 _ _
  have hμ'1 : ∀ i : Fin V.card, ∑ o, μ' i o = 1 := by
    intro i; rw [Fintype.sum_option]; simp [μ', hμ1 (e i) ((hmemV _).2 ⟨i, rfl⟩)]
  have hnone : ∀ (x : R) (i : Fin m), i ∉ V → x.1.1 i = none := by
    intro x i hi
    cases h : x.1.1 i with
    | none => rfl
    | some u => exact absurd ((hsupp x i).1 (by simp [h])) hi
  have htuple : ∀ x y : R, T x = T y → x.1.1 = y.1.1 := by
    intro x y hxy
    funext i
    by_cases hi : i ∈ V
    · obtain ⟨i', rfl⟩ := (hmemV i).1 hi
      exact congrFun hxy i'
    · rw [hnone x i hi, hnone y i hi]
  have hfirst : ∀ τ' : (i : Fin V.card) → Option (Ω (e i)),
      ∑ x ∈ Finset.univ.filter (fun x : R => T x = τ'), π' x ≤
        D * ∑ x : ZMod n0, ∑ n : ZMod n0, (n0 : ℝ)⁻¹ ^ 2 *
          ∏ i, h' i (τ' i) (x + (b (e i) : ZMod n0) * n) := by
    intro τ'
    by_cases hne : ∃ x0 : R, T x0 = τ'
    · obtain ⟨x0, hx0⟩ := hne
      set τ0 := x0.1.1 with hτ0
      set F := Finset.univ.filter (fun x : R => T x = τ') with hFdef
      have hF : ∀ x ∈ F, x.1.1 = τ0 := fun x hx =>
        htuple x x0 (by rw [(Finset.mem_filter.1 hx).2, hx0])
      have hinj : ∀ x ∈ F, ∀ y ∈ F, (x.1.2 : ℕ) = (y.1.2 : ℕ) → x = y := by
        intro x hx y hy hxy
        exact Subtype.ext (Prod.ext ((hF x hx).trans (hF y hy).symm) (Fin.ext hxy))
      have h1 : ∑ x ∈ F, π' x ≤ ∑ j ∈ Finset.range (L0 + 1), π τ0 j := by
        have h2 : ∑ x ∈ F, π' x = ∑ x ∈ F, π τ0 (x.1.2 : ℕ) :=
          Finset.sum_congr rfl (fun x hx => by simp only [π']; rw [hF x hx])
        rw [h2, ← Finset.sum_image (f := fun j => π τ0 j) (g := fun x : R => (x.1.2 : ℕ)) hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hπ0 _ _)
        intro j hj
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hj
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.lt_succ_iff.1 x.1.2.2))
      refine h1.trans ((hπν τ0).trans (le_of_eq ?_))
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      rw [← Finset.prod_subset (Finset.subset_univ V) (fun i _ hi => by
          have h : τ0 i = none := hnone x0 i hi
          rw [h]; rfl)]
      symm
      refine Finset.prod_bij (fun i' _ => e i') (fun i' _ => (hmemV _).2 ⟨i', rfl⟩)
        (fun a _ b _ hab => e.injective hab) (fun i hi => ?_) (fun i' _ => ?_)
      · obtain ⟨i', hi'⟩ := (hmemV i).1 hi
        exact ⟨i', Finset.mem_univ _, hi'⟩
      have hτ' : τ' i' = τ0 (e i') := (congrFun hx0 i').symm
      cases hτ : τ0 (e i') with
      | none =>
        exact absurd ((hsupp x0 (e i')).2 ((hmemV _).2 ⟨i', rfl⟩))
          (by simp [hτ0] at hτ ⊢; simp [hτ])
      | some u => simp [h', hτ', hτ]
    · have hempty : Finset.univ.filter (fun x : R => T x = τ') = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        exact hne ⟨x, hx⟩
      rw [hempty, Finset.sum_empty]
      refine mul_nonneg (by linarith) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun n _ => ?_)
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hh0 _ _ _)
  have hsecond : ∀ (k : ℕ) (i : Fin V.card) (o : Option (Ω (e i))),
      ∑ x ∈ Finset.univ.filter (fun x : R => K x = k ∧ T x i = o), π' x ≤ B * η k * μ' i o := by
    intro k i o
    cases o with
    | none =>
      have : Finset.univ.filter (fun x : R => K x = k ∧ T x i = none) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        have := (hsupp x (e i)).2 ((hmemV _).2 ⟨i, rfl⟩)
        have h2 : x.1.1 (e i) = none := hx.2
        rw [h2] at this
        simp at this
      rw [this, Finset.sum_empty]
      simp [μ']
    | some u =>
      set F := Finset.univ.filter (fun x : R => K x = k ∧ T x i = some u) with hFdef
      have hinj : ∀ x ∈ F, ∀ y ∈ F, x.1.1 = y.1.1 → x = y := by
        intro x hx y hy hxy
        have hx2 := (Finset.mem_filter.1 hx).2.1
        have hy2 := (Finset.mem_filter.1 hy).2.1
        exact Subtype.ext (Prod.ext hxy (Fin.ext (hx2.trans hy2.symm)))
      have h1 : ∑ x ∈ F, π' x = ∑ τ ∈ F.image (fun x : R => x.1.1), π τ k := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [π']
        rw [(Finset.mem_filter.1 hx).2.1.symm]
      rw [h1]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun τ _ _ => hπ0 _ _))
        (hπμ k (e i) ((hmemV _).2 ⟨i, rfl⟩) u)
      intro τ hτ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hτ
      simpa using (Finset.mem_filter.1 hx).2.2
  have hcoord : ∀ x : R, tupleCoordinates d x.1.1 ≤ supportedOn Ω d V := by
    intro x v hv ℓ hℓ
    refine hv ℓ ?_
    rw [hnone x ℓ.1 hℓ]
    simp
  have hblk_mono : ∀ n a : ℕ, a + n ≤ L0 → blk a ≤ blk (a + n) ∧ blk (a + n) ≤ blk a + n := by
    intro n
    induction n with
    | zero => intro a _; simp
    | succ n ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a (by omega)
      have := hblk (a + n) (by omega)
      have e1 : a + (n + 1) = a + n + 1 := by omega
      rw [e1]
      constructor <;> omega
  have hsep' : ∀ (x : R) (M : ℕ) (xs : Fin M → R),
      (2 + p + d + M) ^ Csep ≤ (K x : ℝ) →
      (∀ j, (K x : ℝ) + (2 + p + d + M) ^ Csep ≤ K (xs j)) → ¬ L' x ≤ ⨆ j, L' (xs j) := by
    intro x M xs h1 h2 hle
    have hgap : 0 < (2 + p + d + M : ℝ) ^ Csep := by
      apply Real.rpow_pos_of_pos
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith
    have hKx : K x = blk (kw x) := (kw_blk x).symm
    have hkx : (K x : ℝ) ≤ kw x := by
      have := (hblk_mono (kw x) 0 (by simpa using kw_le x)).2
      simp only [hb0, zero_add] at this
      rw [hKx]; exact_mod_cast this
    have hkj : ∀ j, (kw x : ℝ) + (2 + p + d + M) ^ Csep ≤ kw (xs j) := by
      intro j
      have hj := h2 j
      have hKj : K (xs j) = blk (kw (xs j)) := (kw_blk (xs j)).symm
      have hlt : kw x < kw (xs j) := by
        by_contra hcon
        rw [not_lt] at hcon
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hcon
        have := (hblk_mono n (kw (xs j)) (by rw [← hn]; exact kw_le x)).1
        rw [← hn] at this
        have h3 : (K (xs j) : ℝ) ≤ K x := by
          rw [hKj, hKx]; exact_mod_cast this
        linarith
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hlt.le
      have h4 := (hblk_mono n (kw x) (by rw [← hn]; exact kw_le _)).2
      rw [← hn] at h4
      have h5 : (K (xs j) : ℝ) ≤ K x + n := by
        rw [hKj, hKx]; exact_mod_cast h4
      have h6 : (kw (xs j) : ℝ) = kw x + n := by rw [hn]; push_cast; ring
      linarith
    exact hsep M x.1.1 (kw x) (fun j => (xs j).1.1) (fun j => kw (xs j)) (kw_mem x)
      (fun j => kw_mem (xs j)) (h1.trans hkx) hkj
      (le_of_map_le d e V hmemV _ _ ((hL _ _).trans (hcoord x))
        (fun j => (hL _ _).trans (hcoord (xs j))) hle)
  have hmain := hC0 p d (fun i => Option (Ω (e i))) n0 h' R π' T K L' B D (base ^ (-C0)) γ μ' η
    hp hd hcardO hh0 hh1 hπ'0 hπ'1 hLv hB hD hμ'0 hμ'1 hη0 hη1 hηle' hfirst hsecond hsep'
    hγ0 hγ1 le_rfl hRs
  · rw [hsum_eq]; exact hmain


theorem core_all {m : ℕ} (b : Fin m → ℤ) (hb : Function.Injective b) (Csep : ℝ) (hCsep : 1 ≤ Csep) :
    ∃ Cp : ℝ, 1 ≤ Cp ∧ ∀ (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] (p : ℝ) (d : ℕ)
      (J : LabelTuple Ω → Finset ℕ) (L : LabelTuple Ω → ℕ → Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ)),
      2 ≤ p → 1 ≤ d → (∀ i, (Fintype.card (Ω i) : ℝ) + 1 ≤ Real.exp p) →
      (∀ τ k, L τ k ≤ tupleCoordinates d τ) →
      (∀ (M : ℕ) (τ : LabelTuple Ω) (k : ℕ) (τs : Fin M → LabelTuple Ω) (ks : Fin M → ℕ),
        k ∈ J τ → (∀ j, ks j ∈ J (τs j)) → (2 + p + d + M) ^ Csep ≤ (k : ℝ) →
        (∀ j, (k : ℝ) + (2 + p + d + M) ^ Csep ≤ ks j) → ¬ L τ k ≤ ⨆ j, L (τs j) (ks j)) →
      ∀ V : Finset (Fin m), 2 ≤ V.card → ∀ B D γ : ℝ, 1 ≤ B → 1 ≤ D → 0 < γ → γ < 1 →
        PropConcl b J V B D γ ((2 + p + d + B + D + γ⁻¹) ^ Cp) := by
  have h : ∀ V : Finset (Fin m), ∃ C0 : ℝ, 2 ≤ V.card → ∀ (Ω : Fin m → Type)
      [∀ i, Fintype (Ω i)] (p : ℝ) (d : ℕ) (J : LabelTuple Ω → Finset ℕ)
      (L : LabelTuple Ω → ℕ → Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ)),
      2 ≤ p → 1 ≤ d → (∀ i, (Fintype.card (Ω i) : ℝ) + 1 ≤ Real.exp p) →
      (∀ τ k, L τ k ≤ tupleCoordinates d τ) →
      (∀ (M : ℕ) (τ : LabelTuple Ω) (k : ℕ) (τs : Fin M → LabelTuple Ω) (ks : Fin M → ℕ),
        k ∈ J τ → (∀ j, ks j ∈ J (τs j)) → (2 + p + d + M) ^ Csep ≤ (k : ℝ) →
        (∀ j, (k : ℝ) + (2 + p + d + M) ^ Csep ≤ ks j) → ¬ L τ k ≤ ⨆ j, L (τs j) (ks j)) →
      ∀ B D γ : ℝ, 1 ≤ B → 1 ≤ D → 0 < γ → γ < 1 →
        PropConcl b J V B D γ ((2 + p + d + B + D + γ⁻¹) ^ C0) := by
    intro V
    by_cases hV : 2 ≤ V.card
    · obtain ⟨C0, hC0⟩ := core_V b hb Csep hCsep V hV
      exact ⟨C0, fun _ => hC0⟩
    · exact ⟨0, fun h => absurd h hV⟩
  choose C0 hC0 using h
  obtain ⟨M, hM⟩ := Finite.exists_le C0
  refine ⟨max M 1, le_max_right _ _, ?_⟩
  intro Ω _ p d J L hp hd hcard hL hsep V hV B D γ hB hD hγ0 hγ1
  have hconcl := hC0 V hV Ω p d J L hp hd hcard hL hsep B D γ hB hD hγ0 hγ1
  have hγinv : 1 < γ⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hγ0]; simpa using hγ1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase1 : 1 ≤ 2 + p + d + B + D + γ⁻¹ := by linarith
  refine hconcl.mono (Real.rpow_pos_of_pos (by linarith) _) ?_
  exact Real.rpow_le_rpow_of_exponent_le hbase1 ((hM V).trans (le_max_left _ _))


end TwoMarksProof

end MultilinearJumps

end
