module

public import MultipleRecurrence.Tests.Records
public import MultipleRecurrence.Paper.AvoidTruncation
public import MultipleRecurrence.Basic.Norms
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Statements of Lemmas `twomarks` and `avoid`, with their definitions

Paper `sources/Multilinear_Jumps_Standalone.tex`: the setting of Proposition `transfer` and
Lemma `twomarks` (lines 838–876), Lemma `avoid` (lines 904–927). New definitions:
the slope family `slopeLists`, the oscillation `scaleOsc`, the summands `Summands`, the enlarged
root `plusInterval`, the two parts of `twomarks` (`MarksSmall`, `MarksPropagate`, `IsMarkSystem`)
and the marked mass `markedMass`.
-/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

/-- The collection `𝒮` of slope lists (paper lines 846-850). -/
def slopeLists (b : Fin m → ℤ) : Finset (Fin m → ℤ) :=
  insert b (Finset.univ.image fun i => fun j => b j - b i)

/-- `Δ_{τ,k}(y)` (paper lines 851-854), zero for an empty scale. -/
noncomputable def scaleOsc (S : Finset (Fin m → ℤ)) {Ω : Fin m → Type}
    (h : (i : Fin m) → Ω i → ℤ → ℝ) (H : ℕ) (τ : LabelTuple Ω) (k : ℕ) (y : ℤ) : ℝ :=
  (((S ×ˢ (scaleSet H k ×ˢ scaleSet H k)).sup fun x =>
    Real.toNNReal |labelProduct h x.1 τ x.2.1 y - labelProduct h x.1 τ x.2.2 y| : NNReal) : ℝ)

/-- The summands. -/
structure Summands (m : ℕ) (q Λ : ℝ) (κ : ℕ) where
  Ω : Fin m → Type
  [fin : ∀ i, Fintype (Ω i)]
  coef : (i : Fin m) → Ω i → ℝ
  ψ : (i : Fin m) → Ω i → ℤ → ℝ
  cut : ℤ → ℝ
  ψ_mem : ∀ i u, ψ i u ∈ Nils (m - 1) q
  cut_mem : cut ∈ Nils 1 ((2 + Λ) ^ κ)
  card_le : ∀ i, (Fintype.card (Ω i) : ℝ) ≤ Real.exp q
  coef_sum : ∀ i, ∑ u, |coef i u| ≤ Real.exp q

attribute [instance] Summands.fin

/-- `h_{i,u} = |c_{iu}| ψ_{iu} · cut`. -/
noncomputable def Summands.h {q Λ : ℝ} {κ : ℕ} (S : Summands m q Λ κ) (i : Fin m)
    (u : S.Ω i) (y : ℤ) : ℝ :=
  |S.coef i u| * S.ψ i u y * S.cut y

/-- `A⁺`. -/
def plusInterval (b : Fin m → ℤ) (s : ℤ) (R : ℕ) : Finset ℤ :=
  Finset.Icc (s - (10 + 10 * (Paper.bStar b : ℤ)) * 2 ^ R)
    (s + 2 ^ R - 1 + (10 + 10 * (Paper.bStar b : ℤ)) * 2 ^ R)

/-- Part (1). -/
def MarksSmall (b : Fin m → ℤ) {q Λ : ℝ} {κ : ℕ} (S : Summands m q Λ κ) (s : ℤ) (R : ℕ)
    (J : LabelTuple S.Ω → Finset ℕ) (Jstar C₁ : ℝ) : Prop :=
  (∀ τ : LabelTuple S.Ω, (∃ i, (τ i).isSome) → ((J τ).card : ℝ) ≤ Jstar ∧
    ((2 ^ R : ℕ) : ℝ)⁻¹ * ∑ y ∈ plusInterval b s R,
      ∑ k ∈ Finset.range (R + 1) \ J τ,
        scaleOsc (slopeLists b) S.h (2 ^ R) τ k y ≤ C₁ * Real.exp (-Λ))

open Classical in
/-- Part (2). The label laws `μ i` are probabilities for the slots `i ∈ V` only (paper
L868–871: the marginal constraint is for `i ∈ V`); requiring them on every slot made the
property vacuous when some `Ω j`, `j ∉ V`, is empty (repair 2026-12-15, W64-F). -/
def MarksPropagate (b : Fin m → ℤ) {Ω : Fin m → Type} [∀ i, Fintype (Ω i)]
    (J : LabelTuple Ω → Finset ℕ) (C : ℕ) (CQ : ℝ) : Prop :=
  ∀ V : Finset (Fin m), 2 ≤ V.card → ∀ B D γ : ℝ, 1 ≤ B → 1 ≤ D → 0 < γ → γ < 1 →
  ∃ Rs : ℝ, 1 ≤ Rs ∧ Rs ≤ (2 + CQ + B + D + γ⁻¹) ^ C ∧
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

/-- The conclusion of Lemma `twomarks` for one choice of marks: part (1) with a polynomial bound
`J_*` and part (2) (paper lines 859-875). -/
def IsMarkSystem (b : Fin m → ℤ) (C : ℕ) (C₁ Cstar q K ξ : ℝ) {κ : ℕ}
    (S : Summands m q (Cstar * (2 + q + K + ξ⁻¹) ^ 2) κ) (s : ℤ) (R : ℕ)
    (J : LabelTuple S.Ω → Finset ℕ) : Prop :=
  (∃ Jstar : ℝ, Jstar ≤ (2 + Cstar * (2 + q + K + ξ⁻¹)) ^ C ∧ MarksSmall b S s R J Jstar C₁) ∧
    MarksPropagate b J C (Cstar * (2 + q + K + ξ⁻¹))

/-- Lemma `twomarks`. -/
def TwoMarksStatement (b : Fin m → ℤ) (κ : ℕ) : Prop :=
  2 ≤ m → Function.Injective b → (∀ i, b i ≠ 0) →
  ∃ (C : ℕ) (C₁ Cstar₀ : ℝ), ∀ Cstar : ℝ, Cstar₀ ≤ Cstar →
  ∀ q K ξ : ℝ, 2 ≤ q → 1 ≤ K → 0 < ξ → ξ < 1 →
  ∀ (S : Summands m q (Cstar * (2 + q + K + ξ⁻¹) ^ 2) κ) (s : ℤ) (R : ℕ),
  ∃ J : LabelTuple S.Ω → Finset ℕ, IsMarkSystem b C C₁ Cstar q K ξ S s R J

open Classical in
/-- `π_V{J_τ ∩ [k_a, log₂|B_M(a)|] ≠ ∅}`. -/
noncomputable def markedMass (b : Fin m → ℤ) {q Λ : ℝ} {κ : ℕ} (S : Summands m q Λ κ)
    (J : LabelTuple S.Ω → Finset ℕ) (V : Finset (Fin m)) (A : Finset ℤ) (L : List Paper.Entry)
    (M : ℕ) (Lsel : Fin L.length → ℕ) : ℝ :=
  ∑ a : Fin L.length, (L[a].weight / A.card) *
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
      if (J τ ∩ Finset.Icc (Nat.log 2 L[a].len)
          (Nat.log 2 (subdivisionHost A L M L[a]).card)).Nonempty
      then labelProduct S.h b τ (Lsel a) L[a].center else 0

/-- Lemma `avoid`. -/
def AvoidStatement (b : Fin m → ℤ) (C₀ : ℝ) (κ : ℕ) (C : ℕ) (C₁ : ℝ) : Prop :=
  2 ≤ m → Function.Injective b → (∀ i, b i ≠ 0) → 8 * (Paper.bStar b : ℝ) ≤ C₀ →
  ∀ a_star : ℝ, 0 < a_star → ∃ Cstar₀ : ℝ, ∀ Cstar : ℝ, Cstar₀ ≤ Cstar →
  ∃ CR : ℕ, ∀ (V : Finset (Fin m)) (q K ξ ε : ℝ), V.Nonempty → 2 ≤ q → 1 ≤ K → 0 < ξ → ξ < 1 →
    0 < ε → ε < 1 → ε⁻¹ ≤ (2 + q + K + ξ⁻¹) ^ a_star →
  ∃ R0 : ℝ, R0 ≤ (2 + q + K + ξ⁻¹) ^ CR ∧
  ∀ (S : Summands m q (Cstar * (2 + q + K + ξ⁻¹) ^ 2) κ) (s : ℤ) (R : ℕ)
    (J : LabelTuple S.Ω → Finset ℕ), IsMarkSystem b C C₁ Cstar q K ξ S s R J →
    (∀ i, avgNorm (Finset.Icc s (s + 2 ^ R - 1)) (100 * (m : ℝ)) (fun y => ∑ u, S.h i u y) ≤ K) →
    (∀ i u, ∀ y ∈ plusInterval b s R, y ∉ Finset.Icc s (s + 2 ^ R - 1) → S.h i u y = 0) →
  ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b C₀ (Finset.Icc s (s + 2 ^ R - 1))) →
    Paper.SiteCondition (Finset.Icc s (s + 2 ^ R - 1)) L →
    (∀ I ∈ Paper.occupiedHosts L, max (density L I) ((I.card : ℝ)⁻¹) ≤ 1 / R0) →
  ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ R0 ∧ ∀ t : ℕ, 1 ≤ t →
    ∀ Lsel : Fin L.length → ℕ, (∀ a : Fin L.length, L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost (Finset.Icc s (s + 2 ^ R - 1)) L (t * M) L[a]).card) →
    markedMass b S J V (Finset.Icc s (s + 2 ^ R - 1)) L (t * M) Lsel ≤ ε

end MultilinearJumps

end
