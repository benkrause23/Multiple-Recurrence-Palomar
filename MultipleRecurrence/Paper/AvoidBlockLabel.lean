module

public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidSlotMain
public import MultipleRecurrence.Paper.AvoidLossSetup
public import MultipleRecurrence.Paper.AvoidLossTuple
public import MultipleRecurrence.Paper.AvoidLossBasic
public import MultipleRecurrence.Paper.AvoidBlockEta

/-! # Lemma `avoid`: the one-label bound for a block (A6.2)

For a block `B = B_{M₀}(a)`, a label `u` in slot `j` and a scale class `k`, the mass of the
surviving records is at most `A₀^{|V|-1} η_B(k) μ_j(u)` plus the singleton error: sum out the other
labels, compare the mean at the length `L_a` with the mean at `|B|` using the unmarked octaves, and
bound the latter by `μ_j(u)` since the `|B|` sampled points are distinct and lie in `B*`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidBlock

theorem alg_mean (w A c L S : ℝ) (hA : A ≠ 0) (hL : L ≠ 0) :
    (w / (A * L)) * (c * S) = (w / A) * c * (L⁻¹ * S) := by
  field_simp

theorem alg_ident (A B c R μ e : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    (A / B) * ((R / A) * c * (μ + e)) = c * B⁻¹ * R * μ + c / B * (R * e) := by
  field_simp

open Classical in
/-- one fixed point `(a, n)`: the sum over the tuples on `V` with `τ j = u` of the product
is at most `A₀^{|V|-1} h_{j,u}(y_j)`. -/
theorem tuple_bound (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (j : Fin m)
    (hj : j ∈ V) (u : X.S.Ω j) (y : Fin m → ℤ) (A₀ : ℝ)
    (hb : ∀ i ∈ V, ∑ v, X.S.h i v (y i) ≤ A₀) :
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
      (if τ j = some u then ∏ i, (τ i).elim 1 (fun v => X.S.h i v (y i)) else 0) ≤
    A₀ ^ (V.card - 1) * X.S.h j u (y j) := by
  have hVj : {j} ⊆ V := Finset.singleton_subset_iff.2 hj
  have h1 : ∀ τ ∈ Finset.univ.filter
      (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
      (if τ j = some u then ∏ i, (τ i).elim 1 (fun v => X.S.h i v (y i)) else 0) =
      (if (τ.restrict {j}) j = some u then
        ∏ i, ((τ.restrict {j}) i).elim 1 (fun v => X.S.h i v (y i)) else 0) *
      ∏ i, ((τ.restrict (V \ {j})) i).elim 1 (fun v => X.S.h i v (y i)) := by
    intro τ hτ
    have hτ' := (Finset.mem_filter.1 hτ).2
    have hp := AvoidLoss.prod_restrict_split (fun i v => X.S.h i v (y i)) V {j} hVj τ hτ'
    have hr : (τ.restrict {j}) j = τ j := by simp [LabelTuple.restrict]
    rw [hp, hr]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1]
  rw [AvoidLoss.sum_split V {j} hVj
    (fun τ => if τ j = some u then ∏ i, (τ i).elim 1 (fun v => X.S.h i v (y i)) else 0)
    (fun τ => ∏ i, (τ i).elim 1 (fun v => X.S.h i v (y i)))]
  rw [AvoidSlot.filter_single j]
  have e1 : ∑ u' : X.S.Ω j,
      (if (Function.update (fun j => (none : Option (X.S.Ω j))) j (some u')) j = some u then
        ∏ i, ((Function.update (fun j => (none : Option (X.S.Ω j))) j (some u')) i).elim 1
          (fun v => X.S.h i v (y i)) else 0) = X.S.h j u (y j) := by
    rw [Finset.sum_eq_single u]
    · simp only [Function.update_self, ↓reduceIte]
      rw [Finset.prod_eq_single j]
      · simp [Function.update_self]
      · intro i _ hi; simp [Function.update_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro u' _ hu'
      simp only [Function.update_self, Option.some.injEq, hu', ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [e1, AvoidLoss.tuple_sum_prod (fun i v => X.S.h i v (y i)) (V \ {j})]
  rw [mul_comm]
  have hcard : (V \ {j}).card = V.card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hj]
  have hnn : 0 ≤ X.S.h j u (y j) := AvoidGlue.h_nonneg X.S j u _
  refine mul_le_mul_of_nonneg_right ?_ hnn
  rw [← hcard, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun v _ => AvoidGlue.h_nonneg X.S i v _)
    fun i hi => hb i (Finset.mem_sdiff.1 hi).1

/-- the mean over `S = |B|` consecutive sampled points is at most `μ_j(u)`. -/
theorem mean_le_muB (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hb0 : ∀ i, b i ≠ 0) (j : Fin m)
    (u : X.S.Ω j) (B : Finset ℤ) (x : ℤ) (hx : x ∈ B) :
    (B.card : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 B.card, X.S.h j u (x + b j * n) ≤ X.muB B j u := by
  unfold AvoidCtx.muB
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  have hinj : Set.InjOn (fun n : ℕ => x + b j * (n : ℤ)) (Finset.Icc 1 B.card : Set ℕ) := by
    intro n _ n' _ h
    have h1 : b j * (n : ℤ) = b j * (n' : ℤ) := by simpa using h
    exact_mod_cast mul_left_cancel₀ (hb0 j) h1
  rw [← Finset.sum_image (f := fun y => X.S.h j u y) (g := fun n : ℕ => x + b j * (n : ℤ))
    (fun n hn n' hn' h => hinj hn hn' h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => AvoidGlue.h_nonneg X.S j u y)
  intro y hy
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
  have hn' := Finset.mem_Icc.1 hn
  unfold enlarge
  rw [Finset.mem_biUnion]
  refine ⟨x, hx, ?_⟩
  have hb := AvoidSlot.abs_b_le (b := b) j
  have h1 : |b j * (n : ℤ)| ≤ ((4 + 4 * Paper.bStar b) * B.card : ℕ) := by
    rw [abs_mul, Nat.abs_cast]
    have h2 : (n : ℤ) ≤ B.card := by exact_mod_cast hn'.2
    have h3 : (0 : ℤ) ≤ n := Nat.cast_nonneg _
    push_cast
    have h4 : (0 : ℤ) ≤ (Paper.bStar b : ℤ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul hb h2 h3 h4, (Nat.cast_nonneg B.card : (0 : ℤ) ≤ B.card)]
  rw [abs_le] at h1
  rw [Finset.mem_Icc]
  constructor <;> linarith [h1.1, h1.2]

theorem per_entry (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hb0 : ∀ i, b i ≠ 0) (j : Fin m)
    (u : X.S.Ω j) (M₀ : ℕ) (a : Fin X.L.length) (N : ℕ) (hN1 : 1 ≤ X.L[a].len)
    (hlen : X.L[a].len ≤ N) (hNS : N ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card)
    (B : Finset ℤ) (hB : subdivisionHost X.A X.L M₀ X.L[a] = B)
    (hunm : ¬ X.Marked M₀ a (Function.update (fun _ => none) j (some u))) :
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, X.S.h j u (X.L[a].center + b j * n) ≤
      X.muB B j u + X.errTuple (Function.update (fun _ => none) j (some u)) X.L[a].center := by
  set τu : LabelTuple X.S.Ω := Function.update (fun _ => none) j (some u) with hτu
  set x := X.L[a].center with hxdef
  have hS : B.card = (subdivisionHost X.A X.L M₀ X.L[a]).card := by rw [hB]
  have hSA : B.card ≤ 2 ^ X.e := by
    have h1 := X.host_card_le M₀ a
    rw [hB] at h1
    have h2 : X.A.card = 2 ^ X.e := by exact_mod_cast AvoidSlot.card_A X
    omega
  have hN1' : 1 ≤ N := hN1.trans hlen
  have hNS' : N ≤ B.card := hS ▸ hNS
  have hdiff := labelProduct_diff_le X.S.h (slopeLists b) b (Finset.mem_insert_self _ _) τu X.e N
    B.card hN1' hNS' hSA x
  have hsum : ∑ k ∈ Finset.Icc (Nat.log 2 N) (Nat.log 2 B.card),
      scaleOsc (slopeLists b) X.S.h (2 ^ X.e) τu k x ≤ X.errTuple τu x := by
    unfold AvoidCtx.errTuple
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => AvoidLoss.scaleOsc_nonneg _ _ _ _ _ _)
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_sdiff, Finset.mem_range]
    have hlog := AvoidSlot.log_host_le X M₀ a
    rw [hB] at hlog
    refine ⟨by omega, fun hkJ => hunm ⟨k, Finset.mem_inter.2 ⟨hkJ, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩⟩⟩
    · have := Nat.log_mono_right (b := 2) hlen
      omega
    · rw [hB]; exact hk.2
  have hx : x ∈ B := hB ▸ (subdivisionHost_spec b C₀ X.A X.isDyadicRoot X.L X.hL M₀ _
    (X.mem_L a)).2.1 (X.center_mem_host a)
  have hmu := mean_le_muB X hb0 j u B x hx
  have e1 : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, X.S.h j u (x + b j * n) =
      labelProduct X.S.h b τu N x := (AvoidSlot.labelProduct_single X.S b j u N x).symm
  have e2 : (B.card : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 B.card, X.S.h j u (x + b j * n) =
      labelProduct X.S.h b τu B.card x := (AvoidSlot.labelProduct_single X.S b j u B.card x).symm
  rw [e1]
  rw [e2] at hmu
  have := le_abs_self (labelProduct X.S.h b τu N x - labelProduct X.S.h b τu B.card x)
  linarith

open Classical in
/-- one record `(a, n)`: the sum over the label tuples with `τ j = u` and bounded heights. -/
theorem label_point (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (j : Fin m)
    (hj : j ∈ V) (u : X.S.Ω j) (a : Fin X.L.length) (n : ℕ) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
    (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (hP : ∀ τ, P a n τ → τ j = some u ∧
      ∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) :
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
      (if P a n τ then ∏ i, (τ i).elim 1
        (fun v => X.S.h i v (X.L[a].center + b i * n)) else 0) ≤
    A₀ ^ (V.card - 1) * X.S.h j u (X.L[a].center + b j * n) := by
  by_cases hb : ∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀
  · refine le_trans (Finset.sum_le_sum fun τ _ => ?_)
      (tuple_bound X V j hj u (fun i => X.L[a].center + b i * n) A₀ hb)
    by_cases hPτ : P a n τ
    · have : τ j = some u := (hP τ hPτ).1
      simp only [hPτ, this, ↓reduceIte, le_refl]
    · simp only [hPτ, ↓reduceIte]
      split_ifs
      · exact AvoidGlue.prod_nonneg' X.S τ _
      · exact le_rfl
  · have : ∀ τ : LabelTuple X.S.Ω, ¬ P a n τ := fun τ hPτ => hb (hP τ hPτ).2
    simp only [this, ↓reduceIte, Finset.sum_const_zero]
    exact mul_nonneg (pow_nonneg hA₀ _) (AvoidGlue.h_nonneg X.S j u _)

theorem combine {ι : Type} [Fintype ι] (R e : ι → ℝ) (A B c μ : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    (A / B) * ∑ a, (R a / A) * c * (μ + e a) =
      c * (B⁻¹ * ∑ a, R a) * μ + (c / B) * ∑ a, R a * e a := by
  rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ => alg_ident A B c (R a) μ (e a) hA hB,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

open Classical in
/-- one entry `a` of the block: its contribution to the record mass. -/
theorem label_entry (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hb0 : ∀ i, b i ≠ 0)
    (V : Finset (Fin m)) (j : Fin m) (hj : j ∈ V) (M₀ : ℕ) (Lsel : Fin X.L.length → ℕ)
    (A₀ : ℝ) (hA₀ : 1 ≤ A₀) (B : Finset ℤ) (k : ℕ) (u : X.S.Ω j)
    (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (hP : ∀ a n τ, P a n τ → subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k ∧
        τ j = some u ∧ (∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) ∧
        ¬ X.Marked M₀ a (Function.update (fun _ => none) j (some u)))
    (a : Fin X.L.length) (h1 : 1 ≤ X.L[a].len) (h2 : X.L[a].len ≤ Lsel a)
    (h3 : Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card) :
    ∑ n ∈ Finset.Icc 1 (Lsel a), (X.L[a].weight / (X.A.card * Lsel a)) *
        ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
          (if P a n τ then ∏ i, (τ i).elim 1
            (fun v => X.S.h i v (X.L[a].center + b i * n)) else 0) ≤
      (((if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then
          X.L[a].weight else 0) / X.A.card) * A₀ ^ (V.card - 1)) *
        (X.muB B j u + X.errTuple (Function.update (fun _ => none) j (some u)) X.L[a].center) := by
  have hc0 : 0 ≤ A₀ ^ (V.card - 1) := pow_nonneg (by linarith) _
  have hApos : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hw := (AvoidLoss.weight_pos X a).le
  have hμ0 : 0 ≤ X.muB B j u := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun y _ => AvoidGlue.h_nonneg X.S j u y)
  have he0 := errTuple_nonneg X (Function.update (fun _ => none) j (some u)) X.L[a].center
  by_cases hQ : subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k ∧
      ¬ X.Marked M₀ a (Function.update (fun _ => none) j (some u))
  · have hRa : (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then
        X.L[a].weight else 0) = X.L[a].weight := by
      simp only [hQ.1, hQ.2.1, and_self, ↓reduceIte]
    have hL1 : (0 : ℝ) < Lsel a := by exact_mod_cast h1.trans h2
    have hn : ∀ n ∈ Finset.Icc 1 (Lsel a),
        (X.L[a].weight / (X.A.card * Lsel a)) *
          ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
            (if P a n τ then ∏ i, (τ i).elim 1
              (fun v => X.S.h i v (X.L[a].center + b i * n)) else 0) ≤
        (X.L[a].weight / (X.A.card * Lsel a)) *
          (A₀ ^ (V.card - 1) * X.S.h j u (X.L[a].center + b j * n)) := fun n _ =>
      mul_le_mul_of_nonneg_left (label_point X V j hj u a n A₀ (by linarith) P
        fun τ hτ => ⟨(hP a n τ hτ).2.2.1, (hP a n τ hτ).2.2.2.1⟩)
        (div_nonneg hw (mul_nonneg hApos.le hL1.le))
    refine (Finset.sum_le_sum hn).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hmean := per_entry X hb0 j u M₀ a (Lsel a) h1 h2 h3 B hQ.1 hQ.2.2
    rw [hRa]
    calc (X.L[a].weight / (X.A.card * Lsel a)) *
          (A₀ ^ (V.card - 1) * ∑ n ∈ Finset.Icc 1 (Lsel a), X.S.h j u (X.L[a].center + b j * n))
        = (X.L[a].weight / X.A.card) * A₀ ^ (V.card - 1) *
          ((Lsel a : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (Lsel a), X.S.h j u (X.L[a].center + b j * n)) :=
          alg_mean _ _ _ _ _ hApos.ne' hL1.ne'
      _ ≤ (X.L[a].weight / X.A.card) * A₀ ^ (V.card - 1) *
          (X.muB B j u + X.errTuple (Function.update (fun _ => none) j (some u))
            X.L[a].center) :=
          mul_le_mul_of_nonneg_left hmean (mul_nonneg (div_nonneg hw hApos.le) hc0)
  · have hno : ∀ n (τ : LabelTuple X.S.Ω), ¬ P a n τ := fun n τ hPτ =>
      hQ ⟨(hP a n τ hPτ).1, (hP a n τ hPτ).2.1, (hP a n τ hPτ).2.2.2.2⟩
    simp only [hno, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    have hR0 : 0 ≤ (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then
        X.L[a].weight else 0) := by
      split_ifs
      · exact hw
      · exact le_rfl
    exact mul_nonneg (mul_nonneg (div_nonneg hR0 hApos.le) hc0) (add_nonneg hμ0 he0)

open Classical in
theorem one_label_aux (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hb0 : ∀ i, b i ≠ 0)
    (V : Finset (Fin m)) (j : Fin m) (hj : j ∈ V) (M₀ : ℕ) (Lsel : Fin X.L.length → ℕ)
    (hLsel : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card)
    (A₀ : ℝ) (hA₀ : 1 ≤ A₀) (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L)
    (k : ℕ) (u : X.S.Ω j) (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (hP : ∀ a n τ, P a n τ → subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k ∧
        τ j = some u ∧ (∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) ∧
        ¬ X.Marked M₀ a (Function.update (fun _ => none) j (some u))) :
    (X.A.card / B.card : ℝ) * X.recMass V Lsel P ≤
      A₀ ^ (V.card - 1) * X.etaB M₀ B k * X.muB B j u +
        (A₀ ^ (V.card - 1) / B.card) *
          ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
              Nat.log 2 X.L[a].len = k then X.L[a].weight else 0) *
            X.errTuple (Function.update (fun _ => none) j (some u)) X.L[a].center := by
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast X.card_host_pos B hB
  have hApos : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hrec : X.recMass V Lsel P ≤ ∑ a : Fin X.L.length,
      (((if subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k then
          X.L[a].weight else 0) / X.A.card) * A₀ ^ (V.card - 1)) *
        (X.muB B j u + X.errTuple (Function.update (fun _ => none) j (some u))
          X.L[a].center) := by
    unfold AvoidCtx.recMass
    exact Finset.sum_le_sum fun a _ => label_entry X hb0 V j hj M₀ Lsel A₀ hA₀ B k u P hP a
      (hLsel a).1 (hLsel a).2.1 (hLsel a).2.2
  have hfin := mul_le_mul_of_nonneg_left hrec (div_nonneg hApos.le hBpos.le)
  refine hfin.trans (le_of_eq ?_)
  have := combine (fun a : Fin X.L.length => if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
      Nat.log 2 X.L[a].len = k then X.L[a].weight else 0)
    (fun a : Fin X.L.length => X.errTuple (Function.update (fun _ => none) j (some u))
      X.L[a].center) (X.A.card : ℝ) (B.card : ℝ) (A₀ ^ (V.card - 1)) (X.muB B j u)
    hApos.ne' hBpos.ne'
  refine this.trans ?_
  rfl

end AvoidBlock
/-- (A6.2) one-label bound for a block `B = B_{M₀}(a)`. -/
theorem one_label_bound (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0)
    (V : Finset (Fin m)) (j : Fin m) (hj : j ∈ V) (M₀ : ℕ) (Lsel : Fin X.L.length → ℕ)
    (hLsel : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card)
    (A₀ : ℝ) (hA₀ : 1 ≤ A₀) (B : Finset ℤ) (hB : B ∈ Paper.occupiedHosts X.L)
    (k : ℕ) (u : X.S.Ω j) :
    (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧ Nat.log 2 X.L[a].len = k ∧ τ j = some u ∧
        (∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) ∧
        ¬ X.Marked M₀ a (Function.update (fun _ => none) j (some u))) ≤
      A₀ ^ (V.card - 1) * X.etaB M₀ B k * X.muB B j u +
        (A₀ ^ (V.card - 1) / B.card) *
          ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
              Nat.log 2 X.L[a].len = k then X.L[a].weight else 0) *
            X.errTuple (Function.update (fun _ => none) j (some u)) X.L[a].center := by
  have _ := hm
  exact AvoidBlock.one_label_aux X hb0 V j hj M₀ Lsel hLsel A₀ hA₀ B hB k u _ (fun _ _ _ h => h)

end MultilinearJumps

end
