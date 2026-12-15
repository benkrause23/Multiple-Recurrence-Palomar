module

public import MultipleRecurrence.Paper.TransferDefs
public import MultipleRecurrence.Paper.MarksStatements
public import MultipleRecurrence.Paper.OneIncreaseStatement
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.Subdivision
public import MultipleRecurrence.Paper.StoppedDiscard
public import MultipleRecurrence.Paper.Telescope
public import MultipleRecurrence.Paper.TwoEndsBound
public import MultipleRecurrence.Paper.SparseDiscard
public import MultipleRecurrence.Paper.PathBound
public import MultipleRecurrence.Paper.AvoidTruncation
public import MultipleRecurrence.Paper.EnergyIncrement
public import MultipleRecurrence.Paper.SignedAdjoint

/-! # Lemma 4.1: interface objects of the proof

`Update`, `TestHolds`, `ChainValid`, `ChainOutcome`, `ModelOutcome`, `Stage3`, `Plan` and helpers.
 -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

/-- `X := 2 + p + ε⁻¹`, `a₀ = ε/100`, `T_* = ∑ T_i`, `p_* = p + log((1+∏B_i)/a₀)`. -/
noncomputable def oiTstar (m : ℕ) (C₀ a₀ : ℝ) : ℕ := ∑ i ∈ Finset.range m, tolT m C₀ a₀ (i + 1)

noncomputable def oiPstar (m : ℕ) (C₀ a₀ p : ℝ) : ℝ :=
  p + Real.log ((1 + ∏ i ∈ Finset.range m, tolB m C₀ a₀ (i + 1)) / a₀)

/-- One update of Step 2: slot, interval `J`, set `F` of centers, lengths, signs, other
functions. -/
structure Update (m : ℕ) where
  slot : Fin m
  J : Finset ℤ
  F : Finset ℤ
  N : ℤ → ℕ
  χ : ℤ → ℝ
  u : Fin m → ℤ → ℝ

/-- The adjoint `D` of an update. -/
noncomputable def Update.D (b : Fin m → ℤ) (up : Update m) : ℤ → ℝ :=
  signedAdjoint b up.slot up.J up.F up.N up.χ up.u

/-- An update is legitimate: dyadic `J`, many distinct centers with admissible lengths, one-bounded
data (the hypotheses of `signedAdjoint_spec`, `abs_signedAdjoint_le` and `AdjStatement`). -/
def Update.Valid (b : Fin m → ℤ) (C₀ pstar : ℝ) (P : Finset ℤ) (up : Update m) : Prop :=
  up.J ∈ dyadicGrid P ∧ up.F ⊆ up.J ∧ up.F.Nonempty ∧
    Real.exp (-pstar) * up.J.card ≤ up.F.card ∧
    (∀ x ∈ up.F, Paper.Admissible b C₀ up.J x (up.N x)) ∧ (∀ x ∈ up.F, |up.χ x| ≤ 1) ∧
    (∀ j, j ≠ up.slot → ∀ y ∈ up.J, |up.u j y| ≤ 1)

/-- Display (test) on `J` for the model `g`, with tolerances `a`. -/
def TestHolds (b : Fin m → ℤ) (C₀ pstar : ℝ) (a : Fin m → ℝ) (v g : Fin m → ℤ → ℝ)
    (J : Finset ℤ) : Prop :=
  ∀ (i : Fin m) (F : Finset ℤ) (N : ℤ → ℕ) (u : Fin m → ℤ → ℝ), F ⊆ J →
    Real.exp (-pstar) * J.card ≤ F.card → (∀ x ∈ F, Paper.Admissible b C₀ J x (N x)) →
    (∀ j y, |u j y| ≤ 1) →
    (F.card : ℝ)⁻¹ * ∑ x ∈ F, |(N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
      (v i (x + b i * n) - g i (x + b i * n)) * ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)|
        ≤ a i

/-- one update applied to a model (`λ_i = lam i`). -/
noncomputable def applyUpdate (b : Fin m → ℤ) (lam : Fin m → ℝ) (g : Fin m → ℤ → ℝ)
    (up : Update m) : Fin m → ℤ → ℝ :=
  fun i y => g i y + if i = up.slot ∧ y ∈ up.J then lam i * up.D b y else 0

/-- A sequence of updates in which every update strictly correlates with the current residual. -/
inductive ChainValid (b : Fin m → ℤ) (C₀ pstar : ℝ) (P : Finset ℤ) (a lam : Fin m → ℝ)
    (v : Fin m → ℤ → ℝ) : (Fin m → ℤ → ℝ) → List (Update m) → Prop
  | nil (g : Fin m → ℤ → ℝ) : ChainValid b C₀ pstar P a lam v g []
  | cons (g : Fin m → ℤ → ℝ) (up : Update m) (ups : List (Update m)) :
      up.Valid b C₀ pstar P →
      a up.slot * up.J.card < ∑ y ∈ up.J, (v up.slot y - g up.slot y) * up.D b y →
      ChainValid b C₀ pstar P a lam v (applyUpdate b lam g up) ups →
      ChainValid b C₀ pstar P a lam v g (up :: ups)

/-- The output of Step 2 (display (mass), the test, the stopped branches). `Hs` is the set of
sparse hosts of size `≥ exp Q₀` that are visited, `a₀` the tolerance; slots are `Fin m` and the
tolerances are `tolA m C₀ a₀ (i+1)` etc. -/
structure ChainOutcome (b : Fin m → ℤ) (C₀ a₀ pstar : ℝ) (P : Finset ℤ)
    (v : Fin m → ℤ → ℝ) (Hs : Finset (Finset ℤ)) where
  groups : Finset (Finset ℤ)
  grp : Finset ℤ → Finset ℤ
  stopped : Finset (Finset ℤ)
  g : Finset ℤ → Fin m → ℤ → ℝ
  ups : Finset ℤ → Fin m → List (Update m)
  allUps : Fin m → List (Update m)
  groups_sub : ∀ A ∈ groups, A ∈ dyadicGrid P
  grp_mem : ∀ I ∈ Hs, I ∉ stopped → grp I ∈ groups ∧ I ⊆ grp I
  grp_min : ∀ I ∈ Hs, I ∉ stopped → ∀ A ∈ groups, I ⊆ A → grp I ⊆ A
  groups_used : ∀ A ∈ groups, ∃ I ∈ Hs, I ∉ stopped ∧ grp I = A
  mass : ∀ y, (((groups.filter fun A => y ∈ A).card : ℕ) : ℝ) ≤ oiTstar m C₀ a₀ + 1
  bound : ∀ A ∈ groups, ∀ i, ∀ y ∈ A, |g A i y| ≤ tolB m C₀ a₀ (i + 1)
  test : ∀ I ∈ Hs, I ∉ stopped → ∀ J ∈ dyadicGrid P, I ⊆ J → J ⊆ grp I →
    TestHolds b C₀ pstar (fun i => tolA m C₀ a₀ (i + 1)) v (g (grp I)) J
  ups_valid : ∀ A ∈ groups, ∀ i, ∀ up ∈ ups A i,
    up.Valid b C₀ pstar P ∧ up.slot = i ∧ A ⊆ up.J ∧ up ∈ allUps i
  ups_len : ∀ A ∈ groups, ∀ i, (ups A i).length ≤ tolT m C₀ a₀ (i + 1)
  g_eq : ∀ A ∈ groups, ∀ i, ∀ y ∈ A,
    g A i y = ((ups A i).map fun up => tolLam m C₀ a₀ (i + 1) * up.D b y).sum
  size : ∀ i, ((allUps i).map fun up => (up.J.card : ℝ)).sum ≤
    C₀ ^ 2 / tolA m C₀ a₀ (i + 1) ^ 2 * P.card
  stopped_cover : ∀ I ∈ stopped, ∀ y ∈ I, ∃ i : Fin m, tolT m C₀ a₀ (i + 1) + 1 ≤
    ((allUps i).filter fun up => decide (y ∈ up.J)).length

open Classical in
/-- The entries grouped at `A`: seeds that were not stopped, with `grp = A`. -/
noncomputable def groupEntries (Hs stopped : Finset (Finset ℤ)) (grp : Finset ℤ → Finset ℤ)
    (L : List Paper.Entry) (A : Finset ℤ) : List Paper.Entry :=
  L.filter fun a => decide (a.host ∈ Hs ∧ a.host ∉ stopped ∧ grp a.host = A)

/-- The output of Step 3: the kept groups, the approximating sums `W^A`, the majorant bound, and
the model estimate (display (model)), uniformly in the lengths. -/
structure ModelOutcome (b : Fin m → ℤ) (C₀ a₀ pstar : ℝ) (P : Finset ℤ) (v : Fin m → ℤ → ℝ)
    (Hs : Finset (Finset ℤ)) (co : ChainOutcome b C₀ a₀ pstar P v Hs) (qq K : ℝ)
    (L : List Paper.Entry) where
  good : Finset (Finset ℤ)
  W : Finset ℤ → TestSums m qq
  good_sub : good ⊆ co.groups
  Hbound : ∀ A ∈ good, ∀ i, avgNorm A (100 * (m : ℝ)) ((W A).H i) ≤ K
  bad_weight : ((L.filter fun a => decide (a.host ∈ Hs ∧ a.host ∉ co.stopped ∧
      co.grp a.host ∉ good)).map Paper.Entry.weight).sum ≤ a₀ * P.card
  model : ∀ lens : Fin L.length → ℕ,
    (∀ a, (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped) → ∀ i,
      L[a].center + b i * lens a ∈ co.grp L[a].host) →
    ∑ a : Fin L.length, (if L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧ co.grp L[a].host ∈ good
      then L[a].weight * |Paper.intAverage b (co.g (co.grp L[a].host)) (lens a) L[a].center -
        Paper.intAverage b (W (co.grp L[a].host)).W (lens a) L[a].center| else 0) ≤
      a₀ * P.card

/-- Everything produced by Steps 1-3 and the application of `transfer`. -/
structure Stage3 (b : Fin m → ℤ) (C₀ a₀ pstar qq K R : ℝ) (P : Finset ℤ) (v : Fin m → ℤ → ℝ)
    (L : List Paper.Entry) where
  Hs : Finset (Finset ℤ)
  co : ChainOutcome b C₀ a₀ pstar P v Hs
  mo : ModelOutcome b C₀ a₀ pstar P v Hs co qq K L
  Mf : Finset ℤ → ℕ
  Mf_le : ∀ A ∈ mo.good, 1 ≤ Mf A ∧ (Mf A : ℝ) ≤ R
  trans : ∀ lens : Fin L.length → ℕ,
    (∀ a, (L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧ co.grp L[a].host ∈ mo.good) →
      L[a].len ≤ lens a ∧
      lens a ≤ (subdivisionHost (co.grp L[a].host)
        (groupEntries Hs co.stopped co.grp L (co.grp L[a].host)) (Mf (co.grp L[a].host))
        L[a]).card ∧ ∀ i, L[a].center + b i * lens a ∈ co.grp L[a].host) →
    ∑ a : Fin L.length, (if L[a].host ∈ Hs ∧ L[a].host ∉ co.stopped ∧
        co.grp L[a].host ∈ mo.good then L[a].weight *
        |Paper.intAverage b (mo.W (co.grp L[a].host)).W L[a].len L[a].center -
          Paper.intAverage b (mo.W (co.grp L[a].host)).W (lens a) L[a].center| else 0) ≤
      a₀ * P.card

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

/-- `a` is a surviving sparse entry of a kept group. -/
def Stage3.Grouped (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (a : Paper.Entry) : Prop :=
  a.host ∈ S3.Hs ∧ a.host ∉ S3.co.stopped ∧ S3.co.grp a.host ∈ S3.mo.good

/-- `B(a) = B_M(a)` computed with the entries of the group of `a`. -/
noncomputable def Stage3.Bof (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (a : Paper.Entry) :
    Finset ℤ :=
  subdivisionHost (S3.co.grp a.host) (groupEntries S3.Hs S3.co.stopped S3.co.grp L
    (S3.co.grp a.host)) (S3.Mf (S3.co.grp a.host)) a

/-- `t_{I_a}` computed in the group of `a`. -/
noncomputable def Stage3.tOf (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (a : Paper.Entry) : ℝ :=
  pathSum (S3.co.grp a.host) (groupEntries S3.Hs S3.co.stopped S3.co.grp L (S3.co.grp a.host))
    a.host

/-- `J` lies on a boundary chain of `B` (a left or right chain of halves). -/
def OnChain (B J : Finset ℤ) : Prop := ∃ lo hi : ℤ, B = Finset.Icc lo hi ∧ (lo ∈ J ∨ hi ∈ J)

/-- `I` lies in the middle half of the dyadic interval `J`. -/
def InMiddleHalf (J I : Finset ℤ) : Prop :=
  ∃ (l : ℤ) (k : ℕ), J = Finset.Icc l (l + 2 ^ k - 1) ∧
    ∀ y ∈ I, l + 2 ^ k / 4 ≤ y ∧ y ≤ l + 2 ^ k - 1 - 2 ^ k / 4

open Classical in
/-- The plan of Steps 4 and 5. -/
structure Plan (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (p p' : ℝ) where
  fate : Fin L.length → Paper.Fate
  allowed : ∀ a, (fate a).IsAllowed b C₀ P L[a]
  ordered : Paper.HostsOrdered (Paper.applyFates b L (List.ofFn fate))
  dense : ∀ I ∈ Paper.occupiedHosts (Paper.applyFates b L (List.ofFn fate)),
    Real.exp (-p') ≤ density (Paper.applyFates b L (List.ofFn fate)) I
  deleted_weight : ∑ a, (if fate a = Paper.Fate.deleted then L[a].weight else 0) ≤
    6 * a₀ * P.card
  moved_between : ∀ a J, fate a = Paper.Fate.moved J →
    S3.Grouped L[a] ∧ L[a].host ⊆ J ∧ J ⊆ S3.Bof L[a]
  moved_collection : ∀ a J, fate a = Paper.Fate.moved J →
    Real.exp (-p) * J.card ≤ ∑ a', (if fate a' = Paper.Fate.moved J ∧
      S3.co.grp L[a'].host = S3.co.grp L[a].host then L[a'].weight else 0)
  dense_kept : ∀ a, Real.exp (-p') ≤ density L L[a].host → fate a = Paper.Fate.kept

end MultilinearJumps

end
