module

public import MultipleRecurrence.Paper.MarksStatements
public import MultipleRecurrence.Paper.Subdivision
public import MultipleRecurrence.Analysis.Maximal
public import MultipleRecurrence.Paper.RecordMass

/-! # Lemma `avoid`: definitions of the decomposition and proved glue

`AvoidCtx`, `recMass`, the U-form induction predicates `AvoidUpToU`/`AvoidCoreUpToU`, the
block and label objects, the tolerance bundle `StepData` and `StepData.Budget`, and auxiliary lemmas. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps


variable {m : ℕ}

/-- Data of Lemma `avoid`: root, summands (with cutoff), marks, entries. -/
structure AvoidCtx (b : Fin m → ℤ) (C₀ : ℝ) (κ C : ℕ) (C₁ Cstar q K ξ : ℝ) where
  S : Summands m q (Cstar * (2 + q + K + ξ⁻¹) ^ 2) κ
  s : ℤ
  e : ℕ
  J : LabelTuple S.Ω → Finset ℕ
  marks : IsMarkSystem b C C₁ Cstar q K ξ S s e J
  hK : ∀ i, avgNorm (Finset.Icc s (s + 2 ^ e - 1)) (100 * (m : ℝ)) (fun y => ∑ u, S.h i u y) ≤ K
  hsupp : ∀ i u, ∀ y ∈ plusInterval b s e, y ∉ Finset.Icc s (s + 2 ^ e - 1) → S.h i u y = 0
  L : List Paper.Entry
  hL : ∀ a ∈ L, a.IsValid b C₀ (Finset.Icc s (s + 2 ^ e - 1))
  hsite : Paper.SiteCondition (Finset.Icc s (s + 2 ^ e - 1)) L

variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

/-- The root `A`. -/
abbrev AvoidCtx.A (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) : Finset ℤ :=
  Finset.Icc X.s (X.s + 2 ^ X.e - 1)

/-- `J_τ ∩ [k_a, log₂|B_M(a)|] ≠ ∅`. -/
def AvoidCtx.Marked (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M : ℕ) (a : Fin X.L.length)
    (τ : LabelTuple X.S.Ω) : Prop :=
  (X.J τ ∩ Finset.Icc (Nat.log 2 X.L[a].len)
    (Nat.log 2 (subdivisionHost X.A X.L M X.L[a]).card)).Nonempty

open Classical in
/-- Record mass `π_V` restricted to the records `(a, n, τ)` satisfying `P`:
`∑_a ∑_{n ≤ L_a} w_a/(H L_a) ∑_{τ on V} 1_P ∏_{i ∈ V} h_{i,τ_i}(x_a + b_i n)`. -/
noncomputable def AvoidCtx.recMass (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (Lsel : Fin X.L.length → ℕ)
    (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop) : ℝ :=
  ∑ a : Fin X.L.length, ∑ n ∈ Finset.Icc 1 (Lsel a),
    (X.L[a].weight / (X.A.card * Lsel a)) *
      ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
        if P a n τ then ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[a].center + b i * n)) else 0

/-! ### shared definitions for the induction step -/

/-- `e_τ(y) = ∑_{k ∉ J_τ} Δ_{τ,k}(y)`. -/
noncomputable def AvoidCtx.errTuple (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (τ : LabelTuple X.S.Ω)
    (y : ℤ) : ℝ :=
  ∑ k ∈ Finset.range (X.e + 1) \ X.J τ, scaleOsc (slopeLists b) X.S.h (2 ^ X.e) τ k y

open Classical in
/-- `E_* = ∑_τ e_τ`, over all nonempty tuples. -/
noncomputable def AvoidCtx.Estar (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (y : ℤ) : ℝ :=
  ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∃ i, (τ i).isSome), X.errTuple τ y

/-- The tuple `τ` restricted to the slots of `V'` (other slots become `none`). -/
def LabelTuple.restrict {Ω : Fin m → Type} (V' : Finset (Fin m)) (τ : LabelTuple Ω) :
    LabelTuple Ω := fun j => if j ∈ V' then τ j else none

/-- The `c`-neighbourhood of a finite set of integers. -/
def enlarge (B : Finset ℤ) (c : ℕ) : Finset ℤ := B.biUnion fun y => Finset.Icc (y - c) (y + c)

/-- Reduction mod `n₀` of a function supported on `B'`, as a function on `ZMod n₀`
(injective on `B'` when `|B'| ≤ n₀`). -/
noncomputable def cycleCopy (B' : Finset ℤ) (n₀ : ℕ) (f : ℤ → ℝ) : ZMod n₀ → ℝ :=
  fun y => ∑ z ∈ B', if ((z : ℤ) : ZMod n₀) = y then f z else 0

/-- Generic constant of `reads` with `t = 2m`, `s = 100m`. -/
noncomputable def readsK (b : Fin m → ℤ) (K : ℝ) : ℝ :=
  max 1 (readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ)) * K)


/-! ### bridge and shared lemmas -/

/-! ### (A3) sub-tuple deletion -/

/-! ### (A4) size truncation -/

/-! ### (A5) overlaps -/

/-- the set of `y ∈ A⁺` lying in a block `B` with a large `4m`-th moment of some `H_j` or large
mean of `E_*` on `B*` -/
def AvoidCtx.BadBlock (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (A₁ Λ : ℝ) (B : Finset ℤ) : Prop :=
  (∃ j, A₁ ^ (4 * m) < (B.card : ℝ)⁻¹ *
      ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), (∑ u, X.S.h j u y) ^ (4 * m)) ∨
  Real.exp (-Λ / 2) < (B.card : ℝ)⁻¹ *
      ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.Estar y

/-! ### (A2) one slot -/

open Classical in
/-- `U_l = ∑_{u : l ∈ J_{(u)}} h_{i,u}`. -/
noncomputable def AvoidCtx.Ul (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (i : Fin m) (l : ℕ)
    (y : ℤ) : ℝ :=
  ∑ u : X.S.Ω i, if l ∈ X.J (Function.update (fun _ => none) i (some u)) then X.S.h i u y else 0

/-! ### (A6) the one-label bound, per block -/

open Classical in
/-- the entries of the block `B` (those with `B_{M₀}(a) = B`) with `k_a = k`, weight sum over `S` -/
noncomputable def AvoidCtx.etaB (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ) (B : Finset ℤ)
    (k : ℕ) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ a : Fin X.L.length,
    if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then X.L[a].weight else 0

/-- `μ_j(u)` before normalization: `S⁻¹ ∑_{B*} h_{j,u}` -/
noncomputable def AvoidCtx.muB (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (B : Finset ℤ) (j : Fin m)
    (u : X.S.Ω j) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ y ∈ enlarge B ((4 + 4 * Paper.bStar b) * B.card), X.S.h j u y

/-! ### (A7) the tuple bound, per block -/

theorem sub_mem_slopeLists (b : Fin m → ℤ) (i : Fin m) :
    (fun j => b j - b i) ∈ slopeLists b := by
  simp [slopeLists]

/-! ### (A8) blocks and propagation -/

/-! ### (A9) the induction step -/

/-- the surviving records of the induction step: bounded `H_k`, no mark of a singleton, no mark of
the complementary tuple (in the window up to `B_{M₀}(a)`). -/
def AvoidCtx.Surv (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (M₀ : ℕ) (A₀ : ℝ) (a : Fin X.L.length) (n : ℕ) (τ : LabelTuple X.S.Ω) : Prop :=
  (∀ k ∈ V, ∑ v, X.S.h k v (X.L[a].center + b k * n) ≤ A₀) ∧
  (∀ j ∈ V, ¬ X.Marked M₀ a (τ.restrict {j})) ∧ ¬ X.Marked M₀ a (τ.restrict (V.erase i))

/-! # D8: assembly of `avoidCore_step` and `avoidCore_one`

A bound `R0 ≤ Q ^ CR` with `CR` depending on `Cstar` would be too weak.
The step needs to absorb the exponentially small
terms `e^{-Cstar Q²/2}` against the factor `R·M₀` (with `M₀ ≤ ∏ R0_j` the product of the induction
subdivisions) and against `J̄ = (2 + Cstar Q)^C`; this forces `CR` to be independent of `Cstar` and
the polynomial bound to be in `W = Cstar * Q`. The uniform predicates `AvoidUpToU` and
`AvoidCoreUpToU` below enforce this bound. `AvoidStatement` follows from
`AvoidUpToU m` by `avoidStatement_of_upToU`.  The uniform forms also record `1 ≤ R0`. -/

/-! ### D8.0 uniform forms -/

/-- Uniform persistent form: `Cstar₀` and `CR` are chosen before `Cstar`, the bound is
`R0 ≤ (Cstar * Q) ^ CR`, and `1 ≤ R0`. -/
def AvoidUpToU (b : Fin m → ℤ) (C₀ : ℝ) (κ : ℕ) (C : ℕ) (C₁ : ℝ) (n : ℕ) : Prop :=
  2 ≤ m → Function.Injective b → (∀ i, b i ≠ 0) → 8 * (Paper.bStar b : ℝ) ≤ C₀ →
  ∀ a_star : ℝ, 0 < a_star → ∃ Cstar₀ : ℝ, 1 ≤ Cstar₀ ∧ ∃ CR : ℕ, ∀ Cstar : ℝ, Cstar₀ ≤ Cstar →
  ∀ (V : Finset (Fin m)) (q K ξ ε : ℝ), V.Nonempty → V.card ≤ n → 2 ≤ q → 1 ≤ K →
    0 < ξ → ξ < 1 → 0 < ε → ε < 1 → ε⁻¹ ≤ (2 + q + K + ξ⁻¹) ^ a_star →
  ∃ R0 : ℝ, 1 ≤ R0 ∧ R0 ≤ (Cstar * (2 + q + K + ξ⁻¹)) ^ CR ∧
  ∀ X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ,
    (∀ I ∈ Paper.occupiedHosts X.L, max (density X.L I) ((I.card : ℝ)⁻¹) ≤ 1 / R0) →
  ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ R0 ∧ ∀ t : ℕ, 1 ≤ t →
    ∀ Lsel : Fin X.L.length → ℕ, (∀ a : Fin X.L.length, X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L (t * M) X.L[a]).card) →
    markedMass b X.S X.J V X.A X.L (t * M) Lsel ≤ ε

/-- Uniform core form (one subdivision `M`, lengths allowed at `M`). -/
def AvoidCoreUpToU (b : Fin m → ℤ) (C₀ : ℝ) (κ : ℕ) (C : ℕ) (C₁ : ℝ) (n : ℕ) : Prop :=
  2 ≤ m → Function.Injective b → (∀ i, b i ≠ 0) → 8 * (Paper.bStar b : ℝ) ≤ C₀ →
  ∀ a_star : ℝ, 0 < a_star → ∃ Cstar₀ : ℝ, 1 ≤ Cstar₀ ∧ ∃ CR : ℕ, ∀ Cstar : ℝ, Cstar₀ ≤ Cstar →
  ∀ (V : Finset (Fin m)) (q K ξ ε : ℝ), V.Nonempty → V.card ≤ n → 2 ≤ q → 1 ≤ K →
    0 < ξ → ξ < 1 → 0 < ε → ε < 1 → ε⁻¹ ≤ (2 + q + K + ξ⁻¹) ^ a_star →
  ∃ R0 : ℝ, 1 ≤ R0 ∧ R0 ≤ (Cstar * (2 + q + K + ξ⁻¹)) ^ CR ∧
  ∀ X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ,
    (∀ I ∈ Paper.occupiedHosts X.L, max (density X.L I) ((I.card : ℝ)⁻¹) ≤ 1 / R0) →
  ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ R0 ∧
    ∀ Lsel : Fin X.L.length → ℕ, (∀ a : Fin X.L.length, X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M X.L[a]).card) →
    markedMass b X.S X.J V X.A X.L M Lsel ≤ ε

/-! ### D8.1 elementary glue (proved) -/

theorem one_le_bStar (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) :
    1 ≤ Paper.bStar b := by
  have h1 : 1 ≤ (b ⟨0, hm⟩).natAbs := Int.natAbs_pos.2 (hb0 _)
  exact h1.trans (Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))

theorem AvoidCtx.isDyadicRoot (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) : Paper.IsDyadicRoot X.A :=
  ⟨X.s, X.e, rfl⟩

theorem AvoidCtx.mem_L (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (a : Fin X.L.length) :
    X.L[a] ∈ X.L := List.getElem_mem a.isLt

theorem AvoidCtx.len_pos (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (a : Fin X.L.length) :
    1 ≤ X.L[a].len := (X.hL _ (X.mem_L a)).2.2.1.1

theorem AvoidCtx.center_mem_host (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (a : Fin X.L.length) :
    X.L[a].center ∈ X.L[a].host := (X.hL _ (X.mem_L a)).2.2.1.2.1

theorem AvoidCtx.card_pos (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) : 0 < X.A.card := by
  have : 1 ≤ (2 : ℤ) ^ X.e := one_le_pow₀ (by norm_num)
  simp only [AvoidCtx.A, Int.card_Icc]
  omega

theorem AvoidCtx.host_subset (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M : ℕ)
    (a : Fin X.L.length) : subdivisionHost X.A X.L M X.L[a] ⊆ X.A :=
  (Subdivision.mem_dyadicGrid.1
    (subdivisionHost_spec b C₀ X.A X.isDyadicRoot X.L X.hL M _ (X.mem_L a)).1).1

theorem AvoidCtx.host_card_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M : ℕ)
    (a : Fin X.L.length) : (subdivisionHost X.A X.L M X.L[a]).card ≤ X.A.card :=
  Finset.card_le_card (X.host_subset M a)

theorem AvoidCtx.Estar_nonneg (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (y : ℤ) :
    0 ≤ X.Estar y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _

theorem recMass_false (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (Lsel : Fin X.L.length → ℕ) : X.recMass V Lsel (fun _ _ _ => False) = 0 := by
  simp [AvoidCtx.recMass]

/-! ### D8.2 glue tasks for the induction step: (i), (iii), partition, bad fraction, (A9a') -/

/-- the indices `l ∈ [1, L0]` at which `blk` increases (the block boundaries). -/
def blkBoundary (blk : ℕ → ℕ) (L0 : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L0).filter fun l => blk (l - 1) < blk l

/-- (D8-iii b) if `k ≤ l ≤ L0` lie in different blocks, some boundary `l₀` satisfies
`k < l₀ ≤ l`. -/
theorem blk_cross (blk : ℕ → ℕ) (L0 : ℕ)
    (hstep : ∀ k < L0, blk k ≤ blk (k + 1) ∧ blk (k + 1) ≤ blk k + 1) (k l : ℕ) (hkl : k ≤ l)
    (hl : l ≤ L0) (hne : blk l ≠ blk k) : ∃ l₀ ∈ blkBoundary blk L0, k < l₀ ∧ l₀ ≤ l := by
  induction l, hkl using Nat.le_induction with
  | base => exact absurd rfl hne
  | succ l hkl ih =>
    by_cases h : blk l = blk k
    · refine ⟨l + 1, ?_, by omega, le_rfl⟩
      have h1 := (hstep l (by omega)).1
      have h2 : blk l ≠ blk (l + 1) := fun h' => hne (h'.symm.trans h)
      simp only [blkBoundary, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, hl⟩, ?_⟩
      simp only [Nat.add_sub_cancel]
      omega
    · obtain ⟨l₀, h1, h2, h3⟩ := ih (by omega) h
      exact ⟨l₀, h1, h2, by omega⟩

open Classical in
/-- the union of the bad blocks (the set `U` removed by `overlap_loss`). -/
noncomputable def AvoidCtx.badUnion (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (A₁ Λ : ℝ) :
    Finset ℤ :=
  ((Paper.occupiedHosts X.L).filter fun B => B ∈ dyadicGrid X.A ∧ X.BadBlock A₁ Λ B).biUnion id

/-- the bound on the fraction `|U|/|A|` of the bad set. -/
noncomputable def badFracBound (m : ℕ) (cb K A₁ q C₁p lam : ℝ) : ℝ :=
  cb * ((m : ℝ) * (K / A₁) ^ (4 * m) +
    Real.exp (lam / 2) * ((Real.exp q + 1) ^ m * C₁p * Real.exp (-lam)))

/-! ### D8.3 one good block: assembly of (A8c), (A9a') and the boundary glue -/

/-! ### D8.4 the tolerances of the induction step, as explicit functions of the data -/

/-- The numerical data of the induction step: constants fixed before `Cstar`
(`m`, `C`, `cb = 3(9+8b_*)`, `cC = 2 + log₂ C₀`, `c₂` from (A9a')), the parameters
`Cstar q K ξ ε`, `r = readsK b K`, and `Mb`, a bound for the product `M₀` of the induction
subdivisions. -/
structure StepData where
  m : ℕ
  C : ℕ
  cb : ℝ
  cC : ℝ
  c₂ : ℝ
  Cstar : ℝ
  q : ℝ
  K : ℝ
  ξ : ℝ
  ε : ℝ
  r : ℝ
  Mb : ℝ

namespace StepData

variable (d : StepData)

/-- `Q = 2 + q + K + ξ⁻¹`. -/
noncomputable def Q : ℝ := 2 + d.q + d.K + d.ξ⁻¹
/-- `W = Cstar * Q`: all polynomial bounds are in `W`. -/
noncomputable def W : ℝ := d.Cstar * d.Q
/-- `Λ = Cstar Q²`. -/
noncomputable def lam : ℝ := d.Cstar * d.Q ^ 2
/-- the bound `J̄ = (2 + Cstar Q)^C` for `J_*`. -/
noncomputable def Jb : ℝ := (2 + d.W) ^ d.C
/-- tolerance `ε' = (ε / (6 (m+1) r^m))²` of the induction hypothesis (A3 total `≤ ε/6`). -/
noncomputable def eps' : ℝ := (d.ε / (6 * ((d.m : ℝ) + 1) * d.r ^ d.m)) ^ 2
/-- size truncation `R`: `r^m/√Rt ≤ ε/12`. -/
noncomputable def Rt : ℕ := ⌈(12 * d.r ^ d.m / d.ε) ^ 2⌉₊
/-- height truncation: `m r^{m+1}/A₀ ≤ ε/12`. -/
noncomputable def A₀ : ℝ := max 1 (12 * d.m * d.r ^ (d.m + 1) / d.ε)
/-- target for `|U|/|A|`: `r^m √τU = ε/6`. -/
noncomputable def τU : ℝ := (d.ε / (6 * d.r ^ d.m)) ^ 2
/-- moment threshold: `cb m (K/A₁)^{4m} ≤ τU/2`. -/
noncomputable def A₁ : ℝ := d.K * (2 * d.cb * d.m / d.τU)
/-- target for the per-block error: `Rt Mb A₀^m τE = ε/6`. -/
noncomputable def τE : ℝ := d.ε / (6 * d.Rt * d.Mb * d.A₀ ^ d.m)
/-- label truncation height: `c₂(1+J̄)A₂⁻¹(1+A₁)^{m+1} ≤ τE/3`. -/
noncomputable def A₂ : ℝ := max 1 (3 * d.c₂ * (1 + d.Jb) * (1 + d.A₁) ^ (d.m + 1) / d.τE)
/-- the target `γ` of `propagate_with_errors`: `γ ≤ τE/3`. -/
noncomputable def γ : ℝ := min (1 / 2) (d.τE / 3)
/-- the polynomial bound of (A9a') for `Rs`. -/
noncomputable def P : ℝ :=
  (2 + d.W + d.c₂ * d.A₁ * d.A₀ ^ d.m + d.c₂ * (1 + d.Jb) * d.A₂ ^ d.m + d.γ⁻¹) ^ d.C
/-- number of blocks: `D₁ ≥ 2P`. -/
noncomputable def D₁ : ℕ := ⌈2 * d.P⌉₊
/-- the multiple `M₁ = t₁ M₀`: `Rt A₀^m D₁ cC / t₁ ≤ ε/12`. -/
noncomputable def t₁ : ℕ := max 1 ⌈12 * d.Rt * d.A₀ ^ d.m * d.D₁ * d.cC / d.ε⌉₊
/-- the density threshold `R0 = 1/h`. -/
noncomputable def R0 : ℝ :=
  max (max d.P (d.cC * d.D₁))
    (max (12 * d.Rt * d.Mb * d.A₀ ^ d.m * d.D₁ * d.cC / d.ε) (d.t₁ * d.Mb))
/-- the per-block error of (A9a') on a good block (after `E_*` on `B*` is replaced by
`e^{-Λ/2}`). -/
noncomputable def Eb : ℝ :=
  d.γ + (d.c₂ * (1 + d.Jb) * Real.exp d.q + 1) * Real.exp (-d.lam / 2) +
    d.c₂ * (1 + d.Jb) * d.A₂⁻¹ * (1 + d.A₁) ^ (d.m + 1)

/-- The inequalities that the explicit choices must satisfy (the budget of the step):
`n1` singleton + complementary deletions, `n2` size and height truncation, `n3` overlaps,
`n4` different-block cost (with `h = 1/R0`), `n5` same-block cost; each `≤ ε/6`. -/
structure Budget (C₁p : ℝ) : Prop where
  hr : 1 ≤ d.r
  hε0 : 0 < d.ε
  hA₀ : 1 ≤ d.A₀
  hA₁ : 1 ≤ d.A₁
  hA₂ : 1 ≤ d.A₂
  hγ0 : 0 < d.γ
  hγ1 : d.γ < 1
  hRt : 0 < d.Rt
  ht₁ : 1 ≤ d.t₁
  hMb : 1 ≤ d.Mb
  hJb0 : 0 ≤ d.Jb
  hR0 : 1 ≤ d.R0
  hP : d.P ≤ d.R0
  h2P : 2 * d.P ≤ d.D₁
  hD : d.cC * (1 / d.R0) ≤ 1 / d.D₁
  n1 : ((d.m : ℝ) + 1) * Real.sqrt d.eps' * d.r ^ d.m ≤ d.ε / 6
  n2 : d.r ^ d.m / Real.sqrt d.Rt + d.m * d.r ^ (d.m + 1) / d.A₀ ≤ d.ε / 6
  n3 : d.r ^ d.m * Real.sqrt (badFracBound d.m d.cb d.K d.A₁ d.q C₁p d.lam) ≤ d.ε / 6
  n4 : d.Rt * d.A₀ ^ d.m * d.D₁ * d.cC / d.t₁ +
    d.Rt * d.Mb * d.A₀ ^ d.m * d.D₁ * d.cC * (1 / d.R0) ≤ d.ε / 6
  n5 : d.Rt * d.Mb * d.A₀ ^ d.m * d.Eb ≤ d.ε / 6

end StepData

/-- the step data attached to a context. -/
noncomputable def stepData (b : Fin m → ℤ) (C₀ : ℝ) (C : ℕ) (c₂ Cstar q K ξ ε Mb : ℝ) : StepData :=
  ⟨m, C, 3 * (9 + 8 * (Paper.bStar b : ℝ)), 2 + Real.logb 2 C₀, c₂, Cstar, q, K, ξ, ε,
    readsK b K, Mb⟩

/-! ### D8.5 the decomposition of the marked mass at `M₁` -/

/-- (D8) `Marked M₀` of the singleton restriction `{j}`. -/
def AvoidCtx.EvSing (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ) (j : Fin m) :
    Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop :=
  fun a _ τ => X.Marked M₀ a (τ.restrict {j})

/-- (D8) `Marked M₀` of the complementary restriction `V ∖ {i}`. -/
def AvoidCtx.EvComp (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (M₀ : ℕ) : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop :=
  fun a _ τ => X.Marked M₀ a (τ.restrict (V.erase i))

/-- (D8) large `t_{I_a}` or a large height (the event of `size_truncation_loss`). -/
def AvoidCtx.EvTrunc (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (Rt : ℕ)
    (A₀ : ℝ) : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop :=
  fun a n _ => (Rt : ℝ) ≤ pathSum X.A X.L X.L[a].host ∨
    ∃ j ∈ V, A₀ < ∑ u, X.S.h j u (X.L[a].center + b j * n)

/-- (D8) the center lies in the bad set `U` (the event of `overlap_loss`). -/
def AvoidCtx.EvBad (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (U : Finset ℤ) :
    Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop :=
  fun a _ _ => X.L[a].center ∈ U

/-- (D8) the remaining records: marked at `M₁`, surviving, `t_{I_a} < Rt`, center outside `U`. -/
def AvoidCtx.EvRem (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (M₀ M₁ Rt : ℕ) (A₀ : ℝ) (U : Finset ℤ) :
    Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop :=
  fun a n τ => X.Marked M₁ a τ ∧ X.Surv V i M₀ A₀ a n τ ∧
    pathSum X.A X.L X.L[a].host < (Rt : ℝ) ∧ X.L[a].center ∉ U

theorem marked_decomp (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (i : Fin m)
    (M₀ M₁ Rt : ℕ) (A₀ : ℝ) (U : Finset ℤ) (a : Fin X.L.length) (n : ℕ)
    (τ : LabelTuple X.S.Ω) (h : X.Marked M₁ a τ) :
    (∃ j ∈ V, X.EvSing M₀ j a n τ) ∨ X.EvComp V i M₀ a n τ ∨ X.EvTrunc V Rt A₀ a n τ ∨
      X.EvBad U a n τ ∨ X.EvRem V i M₀ M₁ Rt A₀ U a n τ := by
  classical
  by_cases h1 : ∃ j ∈ V, X.Marked M₀ a (τ.restrict {j})
  · exact Or.inl h1
  by_cases h2 : X.Marked M₀ a (τ.restrict (V.erase i))
  · exact Or.inr (Or.inl h2)
  by_cases h3 : (Rt : ℝ) ≤ pathSum X.A X.L X.L[a].host ∨
      ∃ j ∈ V, A₀ < ∑ u, X.S.h j u (X.L[a].center + b j * n)
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : X.L[a].center ∈ U
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h, ⟨?_, ?_, h2⟩, ?_, h4⟩)))
  · intro k hk
    by_contra hlt
    exact h3 (Or.inr ⟨k, hk, not_le.1 hlt⟩)
  · intro j hj hmk
    exact h1 ⟨j, hj, hmk⟩
  · by_contra hge
    exact h3 (Or.inl (not_lt.1 hge))

/-- the arithmetic of the surviving part. -/
theorem rem_numeric (Rt M₀ Mb A₀m Eb D₁ cC t₁ R0 ε : ℝ) (hRt : 0 ≤ Rt) (hM₀ : 0 < M₀)
    (hMb : M₀ ≤ Mb) (hA : 0 ≤ A₀m) (hEb : 0 ≤ Eb) (hD : 0 ≤ D₁) (hcC : 0 ≤ cC) (ht : 0 < t₁)
    (hR : 0 < R0)
    (n4 : Rt * A₀m * D₁ * cC / t₁ + Rt * Mb * A₀m * D₁ * cC * (1 / R0) ≤ ε / 6)
    (n5 : Rt * Mb * A₀m * Eb ≤ ε / 6) :
    (Rt * M₀) * (A₀m * Eb + A₀m * D₁ * cC * ((t₁ * M₀)⁻¹ + 1 / R0)) ≤ ε / 3 := by
  have e1 : (Rt * M₀) * (A₀m * Eb) ≤ Rt * Mb * A₀m * Eb := by
    have : 0 ≤ Rt * (A₀m * Eb) := by positivity
    nlinarith
  have e2 : (Rt * M₀) * (A₀m * D₁ * cC * (t₁ * M₀)⁻¹) = Rt * A₀m * D₁ * cC / t₁ := by
    field_simp
  have e3 : (Rt * M₀) * (A₀m * D₁ * cC * (1 / R0)) ≤ Rt * Mb * A₀m * D₁ * cC * (1 / R0) := by
    have : 0 ≤ Rt * (A₀m * D₁ * cC * (1 / R0)) := by positivity
    nlinarith
  have e4 : (Rt * M₀) * (A₀m * Eb + A₀m * D₁ * cC * ((t₁ * M₀)⁻¹ + 1 / R0)) =
      (Rt * M₀) * (A₀m * Eb) + (Rt * M₀) * (A₀m * D₁ * cC * (t₁ * M₀)⁻¹) +
        (Rt * M₀) * (A₀m * D₁ * cC * (1 / R0)) := by ring
  rw [e4, e2]
  linarith

/-! ### D8.6 tolerance tasks (iv) -/

/-- (D8-iv a) `readsK b K ≤ cr * Q` with `cr = max 1 (readsConst …)`. -/
theorem readsK_le (b : Fin m → ℤ) (q K ξ : ℝ) (hq : 2 ≤ q) (hK : 1 ≤ K) (hξ : 0 < ξ) :
    1 ≤ readsK b K ∧ readsK b K ≤
      max 1 (readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ))) * (2 + q + K + ξ⁻¹) := by
  have hQ : K ≤ 2 + q + K + ξ⁻¹ := by
    have : 0 ≤ ξ⁻¹ := inv_nonneg.2 hξ.le
    linarith
  have hcr : 1 ≤ max 1 (readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ))) :=
    le_max_left _ _
  refine ⟨le_max_left _ _, max_le ?_ ?_⟩
  · nlinarith
  · have h1 : readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ)) ≤
        max 1 (readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ))) := le_max_right _ _
    calc readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ)) * K
        ≤ max 1 (readsConst (Paper.bStar b) (100 * (m : ℝ)) (2 * (m : ℝ))) * K :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by linarith)

theorem AvoidCtx.card_host_pos (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (I : Finset ℤ)
    (hI : I ∈ Paper.occupiedHosts X.L) : 0 < I.card := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hI)
  exact Subdivision.card_pos_of_isDyadicIn (X.hL a ha).2.1

/-! ### D8.7 the induction step -/

/-! ### D8.8 the one-slot case -/

/-- the polynomial bound for `∑_l H⁻¹ ∑_y 𝓜U_l`, with `Jb` a bound for `J_*`. -/
noncomputable def oneSlotPhi (q K Jb : ℝ) : ℝ := 40 * (Jb + 1) * (K + 1) * (1 + q + Jb)

/-- the subdivision `M` of the one-slot case: `cst Phi / M ≤ ε/2`. -/
noncomputable def oneM (cst Phi ε : ℝ) : ℕ := max 1 ⌈2 * cst * Phi / ε⌉₊

/-- the density threshold of the one-slot case: `cst Phi / R0 ≤ ε/2`. -/
noncomputable def oneR0 (cst Phi ε : ℝ) : ℝ := max (oneM cst Phi ε) (2 * cst * Phi / ε)

theorem one_le_oneM (cst Phi ε : ℝ) : 1 ≤ oneM cst Phi ε := le_max_left _ _

theorem one_le_oneR0 (cst Phi ε : ℝ) : 1 ≤ oneR0 cst Phi ε :=
  le_trans (by exact_mod_cast one_le_oneM cst Phi ε) (le_max_left _ _)

theorem oneM_le_oneR0 (cst Phi ε : ℝ) : (oneM cst Phi ε : ℝ) ≤ oneR0 cst Phi ε := le_max_left _ _

/-! ### D8.9 the skeleton in the uniform form -/


end MultilinearJumps

end
