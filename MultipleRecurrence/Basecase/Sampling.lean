module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import MultipleRecurrence.Basecase.Local
public import MultipleRecurrence.Analysis.SecondAlternative
public import MultipleRecurrence.Analysis.SelectionExpectation
public import MultipleRecurrence.Analysis.TranslateSample
public import MultipleRecurrence.Analysis.BohrRegular

/-! # The second alternative: sampling

`second_alternative_sampling`: from the large `q`-th moment of `R_F` produce kept sets
`A₁ ⊆ S`, `A₂ ⊆ s₀ + S'` of relative density `≥ (2M²)^{-q}/2` with at most a `c₂/100` fraction of
bad pairs.  The finite probability space is `(Fin q → L⁺) × S.powerset × T.powerset`, with the
product-Bernoulli weights `wt`.  Helpers live in `W58A`. -/

@[expose] public section

open scoped TensorProduct
open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ}
namespace W58A

/-- Product-Bernoulli weight of the kept set `A ⊆ U` with keep probabilities `p`. -/
noncomputable def wt (U : Finset (ZMod N)) (p : ZMod N → ℝ) (A : Finset (ZMod N)) : ℝ :=
  ∏ a ∈ U, if a ∈ A then p a else 1 - p a

lemma wt_insert_not {a : ZMod N} {U : Finset (ZMod N)} (ha : a ∉ U) (p : ZMod N → ℝ)
    {A : Finset (ZMod N)} (hA : A ⊆ U) :
    wt (insert a U) p A = (1 - p a) * wt U p A := by
  unfold wt
  have hnA : a ∉ A := fun h => ha (hA h)
  rw [Finset.prod_insert ha]
  simp [hnA]

lemma wt_insert_mem {a : ZMod N} {U : Finset (ZMod N)} (ha : a ∉ U) (p : ZMod N → ℝ)
    (A : Finset (ZMod N)) :
    wt (insert a U) p (insert a A) = p a * wt U p A := by
  unfold wt
  rw [Finset.prod_insert ha]
  simp only [Finset.mem_insert_self, ite_true]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  have : b ≠ a := fun h => ha (h ▸ hb)
  simp [this]

lemma wt_sum (p g : ZMod N → ℝ) (U : Finset (ZMod N)) :
    ∑ A ∈ U.powerset, wt U p A = 1 ∧
    ∑ A ∈ U.powerset, wt U p A * ∑ a ∈ A, g a = ∑ a ∈ U, g a * p a := by
  induction U using Finset.induction_on with
  | empty => simp [wt]
  | insert a U ha ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : ∑ A ∈ U.powerset, wt (insert a U) p A = (1 - p a) * ∑ A ∈ U.powerset, wt U p A := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A hA => wt_insert_not ha p (Finset.mem_powerset.1 hA)
    have e2 : ∑ A ∈ U.powerset, wt (insert a U) p (insert a A) =
        p a * ∑ A ∈ U.powerset, wt U p A := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => wt_insert_mem ha p A
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_powerset_insert ha, e1, e2, h1]; ring
    · rw [Finset.sum_powerset_insert ha]
      have e3 : ∑ A ∈ U.powerset, wt (insert a U) p A * ∑ b ∈ A, g b =
          (1 - p a) * ∑ A ∈ U.powerset, wt U p A * ∑ b ∈ A, g b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [wt_insert_not ha p (Finset.mem_powerset.1 hA)]; ring
      have e4 : ∑ A ∈ U.powerset, wt (insert a U) p (insert a A) *
          ∑ b ∈ insert a A, g b =
          p a * (g a * ∑ A ∈ U.powerset, wt U p A +
            ∑ A ∈ U.powerset, wt U p A * ∑ b ∈ A, g b) := by
        have : ∑ A ∈ U.powerset, wt (insert a U) p (insert a A) *
            ∑ b ∈ insert a A, g b =
            ∑ A ∈ U.powerset, p a * (g a * wt U p A + wt U p A * ∑ b ∈ A, g b) := by
          refine Finset.sum_congr rfl fun A hA => ?_
          have hAU := Finset.mem_powerset.1 hA
          have : a ∉ A := fun h => ha (hAU h)
          rw [wt_insert_mem ha p A, Finset.sum_insert this]; ring
        rw [this, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [e3, e4, Finset.sum_insert ha, h1, h2]; ring

lemma exp_pairs (S T : Finset (ZMod N)) (pS pT : ZMod N → ℝ) (h : ZMod N × ZMod N → ℝ) :
    ∑ A₁ ∈ S.powerset, ∑ A₂ ∈ T.powerset,
        wt S pS A₁ * wt T pT A₂ * ∑ x ∈ A₁ ×ˢ A₂, h x =
      ∑ x ∈ S ×ˢ T, h x * (pS x.1 * pT x.2) := by
  have inner : ∀ a : ZMod N, ∑ A₂ ∈ T.powerset, wt T pT A₂ * ∑ b ∈ A₂, h (a, b) =
      ∑ b ∈ T, h (a, b) * pT b := fun a => (wt_sum pT (fun b => h (a, b)) T).2
  have step : ∀ A₁ ∈ S.powerset, ∑ A₂ ∈ T.powerset,
      wt S pS A₁ * wt T pT A₂ * ∑ x ∈ A₁ ×ˢ A₂, h x =
      wt S pS A₁ * ∑ a ∈ A₁, ∑ b ∈ T, h (a, b) * pT b := by
    intro A₁ _
    have : ∀ A₂ ∈ T.powerset, wt S pS A₁ * wt T pT A₂ * ∑ x ∈ A₁ ×ˢ A₂, h x =
        wt S pS A₁ * ∑ a ∈ A₁, wt T pT A₂ * ∑ b ∈ A₂, h (a, b) := by
      intro A₂ _
      rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun a _ => inner a
  rw [Finset.sum_congr rfl step, (wt_sum pS (fun a => ∑ b ∈ T, h (a, b) * pT b) S).2,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring


variable [NeZero N]

/-- Keep probability `∏ i, F (z i + a) / M` of the point `a` for the sample `z`. -/
noncomputable def pz (F : ZMod N → ℝ) (M : ℝ) {q : ℕ} (z : Fin q → ZMod N) (a : ZMod N) : ℝ :=
  ∏ i, F (z i + a) / M

omit [NeZero N] in
lemma pz_bounds {F : ZMod N → ℝ} {M : ℝ} (hM : 0 < M) (hF0 : ∀ x, 0 ≤ F x)
    (hFM : ∀ x, F x ≤ M) {q : ℕ} (z : Fin q → ZMod N) (a : ZMod N) :
    0 ≤ pz F M z a ∧ pz F M z a ≤ 1 := by
  unfold pz
  refine ⟨Finset.prod_nonneg fun i _ => div_nonneg (hF0 _) hM.le,
    Finset.prod_le_one₀ (fun i _ => div_nonneg (hF0 _) hM.le) fun i _ => ?_⟩
  rw [div_le_one hM]; exact hFM _

omit [NeZero N] in
lemma wt_nonneg (U : Finset (ZMod N)) {p : ZMod N → ℝ} (h0 : ∀ a, 0 ≤ p a) (h1 : ∀ a, p a ≤ 1)
    (A : Finset (ZMod N)) : 0 ≤ wt U p A :=
  Finset.prod_nonneg fun a _ => by
    split_ifs
    · exact h0 a
    · linarith [h1 a]

/-- The finite probability space of the random choices. -/
noncomputable def outcomes (Lp S T : Finset (ZMod N)) (q : ℕ) :
    Finset ((Fin q → ZMod N) × Finset (ZMod N) × Finset (ZMod N)) :=
  Fintype.piFinset (fun _ : Fin q => Lp) ×ˢ (S.powerset ×ˢ T.powerset)

/-- The product weights of the outcomes. -/
noncomputable def ow (F : ZMod N → ℝ) (M : ℝ) (Lp S T : Finset (ZMod N)) (q : ℕ)
    (i : (Fin q → ZMod N) × Finset (ZMod N) × Finset (ZMod N)) : ℝ :=
  ((Lp.card : ℝ)⁻¹) ^ q * (wt S (pz F M i.1) i.2.1 * wt T (pz F M i.1) i.2.2)

omit [NeZero N] in
lemma sum_outcomes (Lp S T : Finset (ZMod N)) (q : ℕ)
    (Φ : (Fin q → ZMod N) → Finset (ZMod N) → Finset (ZMod N) → ℝ) :
    ∑ i ∈ outcomes Lp S T q, Φ i.1 i.2.1 i.2.2 =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin q => Lp), ∑ A₁ ∈ S.powerset, ∑ A₂ ∈ T.powerset,
        Φ z A₁ A₂ := by
  simp [outcomes, Finset.sum_product]

omit [NeZero N] in
lemma ow_nonneg {F : ZMod N → ℝ} {M : ℝ} (hM : 0 < M) (hF0 : ∀ x, 0 ≤ F x)
    (hFM : ∀ x, F x ≤ M) (Lp S T : Finset (ZMod N)) (q : ℕ) (i) :
    0 ≤ ow F M Lp S T q i := by
  unfold ow
  have h0 := fun a => (pz_bounds hM hF0 hFM i.1 a).1
  have h1 := fun a => (pz_bounds hM hF0 hFM i.1 a).2
  exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    (mul_nonneg (wt_nonneg S h0 h1 _) (wt_nonneg T h0 h1 _))

omit [NeZero N] in
lemma ow_sum (F : ZMod N → ℝ) (M : ℝ) (Lp S T : Finset (ZMod N)) (q : ℕ)
    (hLp : 0 < (Lp.card : ℝ)) :
    ∑ i ∈ outcomes Lp S T q, ow F M Lp S T q i = 1 := by
  have := sum_outcomes Lp S T q
    (fun z A₁ A₂ => ((Lp.card : ℝ)⁻¹) ^ q * (wt S (pz F M z) A₁ * wt T (pz F M z) A₂))
  unfold ow
  rw [this]
  have e : ∀ z : Fin q → ZMod N, ∑ A₁ ∈ S.powerset, ∑ A₂ ∈ T.powerset,
      ((Lp.card : ℝ)⁻¹) ^ q * (wt S (pz F M z) A₁ * wt T (pz F M z) A₂) =
      ((Lp.card : ℝ)⁻¹) ^ q := by
    intro z
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, (wt_sum (pz F M z) (fun _ => 0) S).1,
      (wt_sum (pz F M z) (fun _ => 0) T).1]
    ring
  simp_rw [e]
  rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ hLp.ne', one_pow]


lemma RF_nonneg {F : ZMod N → ℝ} (hF0 : ∀ x, 0 ≤ F x) (L : Finset (ZMod N)) (t : ZMod N) :
    0 ≤ RF L F t :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (hF0 _) (hF0 _))

/-- Averaging over the shifts `z`: the probability of keeping the pair `(a₁, a₂)`. -/
lemma pair_prob {F : ZMod N → ℝ} {M : ℝ} (L Lp : Finset (ZMod N)) (hLpos : 0 < (L.card : ℝ))
    (hFsupp : ∀ x ∉ L, F x = 0) (q : ℕ) (a₁ a₂ : ZMod N) (h : ∀ x ∈ L, x - a₂ ∈ Lp) :
    ((Lp.card : ℝ)⁻¹) ^ q * ∑ z ∈ Fintype.piFinset (fun _ : Fin q => Lp),
        pz F M z a₁ * pz F M z a₂ =
      ((L.card : ℝ) / (Lp.card * M ^ 2) * RF L F (a₁ - a₂)) ^ q := by
  have := keep_pair_expectation (G := ZMod N) L Lp F hFsupp (M := M) q a₂ a₁ h
  have e : ∀ z : Fin q → ZMod N, pz F M z a₁ * pz F M z a₂ =
      ∏ i, (F (z i + a₂) / M) * (F (z i + a₁) / M) := by
    intro z
    unfold pz
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  simp_rw [e]
  rw [this]
  congr 1
  unfold RF
  field_simp

lemma ow_exp {F : ZMod N → ℝ} {M : ℝ} (S T L Lp : Finset (ZMod N)) (hLpos : 0 < (L.card : ℝ))
    (hFsupp : ∀ x ∉ L, F x = 0) (q : ℕ) (hcont : ∀ a ∈ T, ∀ x ∈ L, x - a ∈ Lp)
    (h : ZMod N × ZMod N → ℝ) :
    ∑ i ∈ outcomes Lp S T q, ow F M Lp S T q i * ∑ x ∈ i.2.1 ×ˢ i.2.2, h x =
      ∑ x ∈ S ×ˢ T, h x * ((L.card : ℝ) / (Lp.card * M ^ 2) * RF L F (x.1 - x.2)) ^ q := by
  have := sum_outcomes Lp S T q
    (fun z A₁ A₂ => ((Lp.card : ℝ)⁻¹) ^ q * (wt S (pz F M z) A₁ * wt T (pz F M z) A₂) *
      ∑ x ∈ A₁ ×ˢ A₂, h x)
  unfold ow
  rw [this]
  have e : ∀ z : Fin q → ZMod N, ∑ A₁ ∈ S.powerset, ∑ A₂ ∈ T.powerset,
      ((Lp.card : ℝ)⁻¹) ^ q * (wt S (pz F M z) A₁ * wt T (pz F M z) A₂) *
        ∑ x ∈ A₁ ×ˢ A₂, h x =
      ((Lp.card : ℝ)⁻¹) ^ q * ∑ x ∈ S ×ˢ T, h x * (pz F M z x.1 * pz F M z x.2) := by
    intro z
    rw [← exp_pairs S T (pz F M z) (pz F M z) h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A₂ _ => by ring
  simp_rw [e]
  have e2 : ∀ x ∈ S ×ˢ T, h x * ((L.card : ℝ) / (Lp.card * M ^ 2) * RF L F (x.1 - x.2)) ^ q =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin q => Lp),
        ((Lp.card : ℝ)⁻¹) ^ q * (h x * (pz F M z x.1 * pz F M z x.2)) := by
    intro x hx
    rw [← pair_prob L Lp hLpos hFsupp q x.1 x.2 (hcont _ (Finset.mem_product.1 hx).2),
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl e2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]


/-- The sampling argument on an abstract finite configuration. -/
theorem core (S T L Lp K : Finset (ZMod N)) (F : ZMod N → ℝ) {M c₂ : ℝ} {q : ℕ}
    (hM : 0 < M) (hc₂ : 0 < c₂) (hF0 : ∀ x, 0 ≤ F x) (hFM : ∀ x, F x ≤ M)
    (hFsupp : ∀ x ∉ L, F x = 0) (hLpos : 0 < (L.card : ℝ)) (hLp : (Lp.card : ℝ) ≤ 2 * L.card)
    (hcont : ∀ a ∈ T, ∀ x ∈ L, x - a ∈ Lp) (hS : S.Nonempty) (hT : T.Nonempty)
    (hmom : (1 + c₂) ^ q ≤ ((S ×ˢ T).card : ℝ)⁻¹ * ∑ x ∈ S ×ˢ T, (RF L F (x.1 - x.2)) ^ q)
    (hK : ∀ x ∈ S ×ˢ T, x.1 - x.2 ∉ K → RF L F (x.1 - x.2) < 1 + c₂ / 2)
    (hjc : ((1 + c₂ / 2) / (1 + c₂)) ^ q ≤ c₂ / 1000) :
    ∃ A₁ A₂ : Finset (ZMod N), A₁ ⊆ S ∧ A₂ ⊆ T ∧
      (2 * M ^ 2) ^ (-(q : ℤ)) / 2 * S.card ≤ A₁.card ∧
      (2 * M ^ 2) ^ (-(q : ℤ)) / 2 * T.card ≤ A₂.card ∧
      1 - c₂ / 100 ≤ (((A₁ ×ˢ A₂).filter fun a => a.1 - a.2 ∈ K).card : ℝ) /
        (A₁.card * A₂.card) := by
  classical
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hLpne : Lp.Nonempty := by
    obtain ⟨a, ha⟩ := hT
    obtain ⟨x, hx⟩ : L.Nonempty := Finset.card_pos.1 (by exact_mod_cast hLpos)
    exact ⟨x - a, hcont a ha x hx⟩
  have hLpc : (0 : ℝ) < Lp.card := by exact_mod_cast hLpne.card_pos
  set P := S ×ˢ T with hP
  set D : ℝ := (S.card : ℝ) * T.card with hD
  have hDpos : 0 < D := mul_pos hSc hTc
  have hPcard : (P.card : ℝ) = D := by rw [hP, Finset.card_product]; push_cast; rfl
  set κ : ℝ := (L.card : ℝ) / (Lp.card * M ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : (2 * M ^ 2)⁻¹ ≤ κ := by
    rw [hκ, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg M, mul_le_mul_of_nonneg_right hLp (sq_nonneg M)]
  set R : ZMod N × ZMod N → ℝ := fun x => RF L F (x.1 - x.2) with hR
  have hR0 : ∀ i ∈ P, 0 ≤ R i := fun i _ => RF_nonneg hF0 L _
  obtain ⟨hlow, hup⟩ := kept_fraction_bounds P R hR0 hκ0 hc₂ (q := q) hmom
  -- the statistics
  let Zf : (Fin q → ZMod N) × Finset (ZMod N) × Finset (ZMod N) → ℝ :=
    fun i => ∑ x ∈ i.2.1 ×ˢ i.2.2, (1 / D)
  let Zbf : (Fin q → ZMod N) × Finset (ZMod N) × Finset (ZMod N) → ℝ :=
    fun i => ∑ x ∈ i.2.1 ×ˢ i.2.2, if x.1 - x.2 ∈ K then 0 else 1 / D
  have hEZ : ∑ i ∈ outcomes Lp S T q, ow F M Lp S T q i * Zf i =
      (P.card : ℝ)⁻¹ * ∑ x ∈ P, (κ * R x) ^ q := by
    have := ow_exp S T L Lp hLpos hFsupp q hcont (F := F) (M := M) (fun _ => 1 / D)
    simp only [Zf]
    rw [this, hPcard, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp only [hR, hκ]; ring
  have hEZb : ∑ i ∈ outcomes Lp S T q, ow F M Lp S T q i * Zbf i ≤
      (P.card : ℝ)⁻¹ * ∑ x ∈ P.filter (fun i => R i < 1 + c₂ / 2), (κ * R x) ^ q := by
    have := ow_exp S T L Lp hLpos hFsupp q hcont (F := F) (M := M)
      (fun x => if x.1 - x.2 ∈ K then 0 else 1 / D)
    simp only [Zbf]
    rw [this, hPcard, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases hxK : x.1 - x.2 ∈ K
    · simp only [hxK, ite_true, zero_mul]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact pow_nonneg (mul_nonneg hκ0 (hR0 x hx)) _
      · exact le_rfl
    · have : R x < 1 + c₂ / 2 := hK x hx hxK
      simp only [hxK, ite_false, this, ite_true]
      rw [one_div]
  have hEZge : ((2 * M ^ 2) ^ q)⁻¹ ≤ ∑ i ∈ outcomes Lp S T q, ow F M Lp S T q i * Zf i := by
    rw [hEZ]
    calc ((2 * M ^ 2) ^ q)⁻¹ = ((2 * M ^ 2)⁻¹) ^ q := (inv_pow _ _).symm
      _ ≤ κ ^ q := pow_le_pow_left₀ (by positivity) hκ1 q
      _ = κ ^ q * 1 := (mul_one _).symm
      _ ≤ κ ^ q * (1 + c₂) ^ q :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
      _ ≤ _ := hlow
  have hθ : (0 : ℝ) < ((2 * M ^ 2) ^ q)⁻¹ := by positivity
  have hbad : ∑ i ∈ outcomes Lp S T q, ow F M Lp S T q i * Zbf i ≤
      c₂ / 1000 * ∑ i ∈ outcomes Lp S T q, ow F M Lp S T q i * Zf i := by
    refine hEZb.trans (hup.trans ?_)
    rw [← hEZ]
    exact mul_le_mul_of_nonneg_right hjc (hθ.le.trans hEZge)
  have hZ : ∀ i ∈ outcomes Lp S T q, 0 ≤ Zf i := fun i _ =>
    Finset.sum_nonneg fun x _ => by positivity
  obtain ⟨⟨z, A₁, A₂⟩, hi, hmain⟩ := exists_outcome_of_bad_fraction (outcomes Lp S T q)
    (ow F M Lp S T q) Zf Zbf (fun i _ => ow_nonneg hM hF0 hFM Lp S T q i)
    (ow_sum F M Lp S T q hLpc) hZ hc₂ hbad
  have hmem : A₁ ⊆ S ∧ A₂ ⊆ T := by
    simp only [outcomes, Finset.mem_product, Finset.mem_powerset] at hi
    exact ⟨hi.2.1, hi.2.2⟩
  have hZe : Zf (z, A₁, A₂) = (A₁.card : ℝ) * A₂.card / D := by
    simp only [Zf, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    push_cast; ring
  have hne : ∀ x : ZMod N × ZMod N, (if x.1 - x.2 ∈ K then (0 : ℝ) else 1 / D) =
      if x.1 - x.2 ∉ K then 1 / D else 0 := by
    intro x; by_cases h : x.1 - x.2 ∈ K <;> simp [h]
  have hZbe : Zbf (z, A₁, A₂) =
      (((A₁ ×ˢ A₂).filter fun x => x.1 - x.2 ∉ K).card : ℝ) / D := by
    simp only [Zbf, hne]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hGB : (((A₁ ×ˢ A₂).filter fun x => x.1 - x.2 ∈ K).card : ℝ) +
      (((A₁ ×ˢ A₂).filter fun x => x.1 - x.2 ∉ K).card : ℝ) = (A₁.card : ℝ) * A₂.card := by
    have := Finset.card_filter_add_card_filter_not (s := A₁ ×ˢ A₂) (fun x => x.1 - x.2 ∈ K)
    rw [Finset.card_product] at this
    exact_mod_cast this
  rw [hZe, hZbe] at hmain
  generalize hG : (((A₁ ×ˢ A₂).filter fun x => x.1 - x.2 ∈ K).card : ℝ) = G at hGB ⊢
  generalize hB : (((A₁ ×ˢ A₂).filter fun x => x.1 - x.2 ∉ K).card : ℝ) = B at hGB hmain
  have hB0 : 0 ≤ B := by rw [← hB]; positivity
  have ha0 : (0 : ℝ) ≤ A₁.card := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ A₂.card := Nat.cast_nonneg _
  have hu : ((2 * M ^ 2) ^ q)⁻¹ / 2 ≤ (A₁.card : ℝ) * A₂.card / D := by
    have : 0 ≤ 100 * (B / D) / c₂ := by positivity
    linarith
  have hab : 0 < (A₁.card : ℝ) * A₂.card := by
    have : 0 < (A₁.card : ℝ) * A₂.card / D := lt_of_lt_of_le (by positivity) hu
    exact (div_pos_iff_of_pos_right hDpos).1 this
  have hBle : B ≤ c₂ * ((A₁.card : ℝ) * A₂.card) / 100 := by
    have h2 : 100 * (B / D) / c₂ ≤ (A₁.card : ℝ) * A₂.card / D := by linarith
    rw [div_le_iff₀ hc₂, ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hDpos] at h2
    linarith
  have hθe : (2 * M ^ 2) ^ (-(q : ℤ)) / 2 = ((2 * M ^ 2) ^ q)⁻¹ / 2 := by
    rw [zpow_neg, zpow_natCast]
  have hu' : ((2 * M ^ 2) ^ q)⁻¹ / 2 * D ≤ (A₁.card : ℝ) * A₂.card := by
    rwa [le_div_iff₀ hDpos] at hu
  have hA₁c : (A₁.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hmem.1
  have hA₂c : (A₂.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hmem.2
  refine ⟨A₁, A₂, hmem.1, hmem.2, ?_, ?_, ?_⟩
  · rw [hθe]
    refine le_of_mul_le_mul_right ?_ hTc
    calc ((2 * M ^ 2) ^ q)⁻¹ / 2 * S.card * T.card = ((2 * M ^ 2) ^ q)⁻¹ / 2 * D := by
          rw [hD]; ring
      _ ≤ (A₁.card : ℝ) * A₂.card := hu'
      _ ≤ A₁.card * T.card := mul_le_mul_of_nonneg_left hA₂c ha0
  · rw [hθe]
    refine le_of_mul_le_mul_right ?_ hSc
    calc ((2 * M ^ 2) ^ q)⁻¹ / 2 * T.card * S.card = ((2 * M ^ 2) ^ q)⁻¹ / 2 * D := by
          rw [hD]; ring
      _ ≤ (A₁.card : ℝ) * A₂.card := hu'
      _ = A₂.card * A₁.card := mul_comm _ _
      _ ≤ A₂.card * S.card := mul_le_mul_of_nonneg_left hA₁c hb0
  · rw [le_div_iff₀ hab]
    nlinarith [hBle, hGB]


lemma pow_gap {c : ℝ} (hc : 0 ≤ c) {q : ℕ} (hq : 1 ≤ q) : (1 + c) ^ q + c ≤ (1 + 2 * c) ^ q := by
  induction q, hq using Nat.le_induction with
  | base => simp only [pow_one]; linarith
  | succ n hn ih =>
    have h1 : 0 ≤ (1 + c) ^ n := pow_nonneg (by linarith) n
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + 2 * c),
      mul_nonneg hc h1, mul_nonneg hc hc]

end W58A

variable [NeZero N]

theorem second_alternative_sampling (par : Par) {Ω : Finset (ZMod N)} {ω ωS ωS' : ℝ}
    (hΩ : Ω.Nonempty) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr Creg N Ω ω)
    (hS : DilAt par Ω ω ωS) (hS' : DilAt par Ω ωS ωS') {F : ZMod N → ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hFM : ∀ x, F x ≤ par.M)
    (hFsupp : ∀ x ∉ bohrSet N Ω ω, F x = 0) (hFmean : ∑ x, F x = (bohrSet N Ω ω).card)
    {q : ℕ} (hq : Even q) (hq1 : 2 * par.j ≤ q) (hqs : q ≤ 2 * par.R₀ * par.j)
    (hmom : (1 + 2 * par.c₂) ^ q ≤ ((bohrSet N Ω ωS).card : ℝ)⁻¹ ^ 2 *
      ∑ s ∈ bohrSet N Ω ωS, ∑ s' ∈ bohrSet N Ω ωS, |RF (bohrSet N Ω ω) F (s + s')| ^ q) :
    ∃ s₀ ∈ bohrSet N Ω ωS, ∃ A₁ A₂ : Finset (ZMod N),
      A₁ ⊆ bohrSet N Ω ωS ∧ A₂ ⊆ (bohrSet N Ω ωS').image (s₀ + ·) ∧
      (2 * par.M ^ 2) ^ (-(q : ℤ)) / 2 * (bohrSet N Ω ωS).card ≤ A₁.card ∧
      (2 * par.M ^ 2) ^ (-(q : ℤ)) / 2 * (bohrSet N Ω ωS').card ≤ A₂.card ∧
      1 - par.c₂ / 100 ≤ (((A₁ ×ˢ A₂).filter fun a =>
          a.1 - a.2 ∈ Kset par (bohrSet N Ω ω) (bohrSet N Ω ωS) (bohrSet N Ω ωS') F s₀).card : ℝ) /
        (A₁.card * A₂.card) := by
  have _ := hq
  obtain ⟨sa, ⟨hsa1, hsa2⟩, hωS, hregS⟩ := hS
  obtain ⟨sb, ⟨hsb1, hsb2⟩, hωS', hregS'⟩ := hS'
  have hCreg : Creg = 400 := rfl
  have hD1 : (1 : ℝ) ≤ Ω.card := by exact_mod_cast hΩ.card_pos
  have hCD : 0 < Creg * (Ω.card : ℝ) := by rw [hCreg]; positivity
  set τ : ℝ := 1 / (Creg * Ω.card) with hτ
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one hCD, hCreg]; nlinarith
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  have hsa0 : 0 < sa := lt_of_lt_of_le (by positivity) hsa1
  have hsa1' : sa ≤ τ / 500 := by
    refine hsa2.trans ?_
    have : τ * par.ζ ≤ τ := mul_le_of_le_one_right hτ0.le hζ1
    linarith
  have hωS0 : 0 < ωS := by rw [hωS]; positivity
  have hωSω : ωS ≤ τ / 500 * ω := by
    rw [hωS]; exact mul_le_mul_of_nonneg_right hsa1' hω0.le
  have hωS1 : ωS ≤ 1 := by
    refine hωSω.trans ?_
    have : τ / 500 * ω ≤ 1 * 1 := mul_le_mul (by linarith) hω1 hω0.le (by norm_num)
    linarith
  have hsb0 : 0 < sb := lt_of_lt_of_le (by positivity) hsb1
  have hωS'0 : 0 < ωS' := by rw [hωS']; positivity
  have hsb1' : sb ≤ 1 := by
    refine hsb2.trans ?_
    have : τ * par.ζ ≤ τ := mul_le_of_le_one_right hτ0.le hζ1
    linarith
  have hωS'S : ωS' ≤ ωS := by
    rw [hωS']; exact mul_le_of_le_one_left hωS0.le hsb1'
  have hωS'dil : ωS' ≤ τ * (par.ζ / 500) * ωS := by
    rw [hωS']
    have : sb ≤ τ * (par.ζ / 500) := by
      refine hsb2.trans (le_of_eq ?_); ring
    exact mul_le_mul_of_nonneg_right this hωS0.le
  have hsumω : ωS + ωS' ≤ τ * ω := by
    have : ωS + ωS' ≤ 2 * ωS := by linarith
    have h2 : 2 * ωS ≤ 2 * (τ / 500 * ω) := by linarith
    have h3 : 0 ≤ τ * ω := by positivity
    nlinarith
  -- basic positivity facts
  have hκ0 := par.hκ0
  have hκ1 := par.hκ1
  have hM400 : par.M = (c0 * par.κ)⁻¹ := par.hM
  have hM1 : 1 ≤ par.M := by
    rw [hM400, one_le_inv₀ (by unfold c0; positivity)]
    unfold c0
    nlinarith
  have hM0 : 0 < par.M := by linarith
  have hδ0 : 0 < par.δ := by rw [par.hδ]; have := par.hε0; positivity
  have hc₂0 : 0 < par.c₂ := by rw [par.hc₂]; positivity
  have hq1' : 1 ≤ q := by have := par.hj; omega
  have hLpos : 0 < ((bohrSet N Ω ω).card : ℝ) := BohrRegular.cardR_pos Ω hω0.le
  have hS'ne : (bohrSet N Ω ωS').Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet Ω hωS'0.le⟩
  have hSne : (bohrSet N Ω ωS).Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet Ω hωS0.le⟩
  -- bound on `R_F`
  have hRFM : ∀ t, RF (bohrSet N Ω ω) F t ≤ par.M := by
    intro t
    unfold RF
    have h1 : ∑ x, F (x + t) * F x ≤ ∑ x, par.M * F x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hFM _) (hF0 _)
    rw [← Finset.mul_sum, hFmean] at h1
    calc ((bohrSet N Ω ω).card : ℝ)⁻¹ * ∑ x, F (x + t) * F x
        ≤ ((bohrSet N Ω ω).card : ℝ)⁻¹ * (par.M * (bohrSet N Ω ω).card) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hLpos.le)
      _ = par.M := by field_simp
  -- translating the second sample
  obtain ⟨s₀, hs₀, hts⟩ := translate_second_sample Creg (by rw [hCreg]; norm_num) N Ω hΩ ωS
    hωS0 hωS1 hregS (bohrSet N Ω ωS') hS'ne (ζ := par.ζ / 500) (by positivity)
    (by linarith)
    (BohrRegular.bohrSet_mono Ω hωS'dil)
    (fun t => |RF (bohrSet N Ω ω) F t| ^ q) (fun t => by positivity) (K := par.M ^ q)
    (fun t => by
      rw [abs_of_nonneg (W58A.RF_nonneg hF0 _ t)]
      exact pow_le_pow_left₀ (W58A.RF_nonneg hF0 _ t) (hRFM t) q)
  -- the moment inequality for the translated pairs
  set S := bohrSet N Ω ωS with hSdef
  set S' := bohrSet N Ω ωS' with hS'def
  set L := bohrSet N Ω ω with hLdef
  have hSc : 0 < (S.card : ℝ) := BohrRegular.cardR_pos Ω hωS0.le
  have hS'c : 0 < (S'.card : ℝ) := BohrRegular.cardR_pos Ω hωS'0.le
  have hneg : ∀ s ∈ S, ∑ s' ∈ S, |RF L F (s + s')| ^ q = ∑ s' ∈ S, |RF L F (s - s')| ^ q := by
    intro s _
    refine Finset.sum_equiv (Equiv.neg (ZMod N)) (fun i => ?_) (fun i _ => ?_)
    · exact ⟨fun h => BohrRegular.neg_mem_bohrSet Ω h, fun h => by
        simpa using BohrRegular.neg_mem_bohrSet Ω h⟩
    · simp [sub_eq_add_neg]
  have hmom' : (1 + 2 * par.c₂) ^ q ≤ (S.card : ℝ)⁻¹ ^ 2 *
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, (fun t => |RF L F t| ^ q) (a₁ - a₂) := by
    refine hmom.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl hneg
  have hgap := W58A.pow_gap hc₂0.le hq1'
  have hnum : 4 * par.M ^ q * (par.ζ / 500) ≤ par.c₂ := by
    have h1 : par.M ^ q ≤ par.M ^ (2 * (2 * par.R₀ * par.j)) :=
      pow_le_pow_right₀ hM1 (by omega)
    have h2 := par.hζc
    have h3 : par.M ^ q * par.ζ ≤ c3 * par.c₂ :=
      (mul_le_mul_of_nonneg_right h1 hζ0.le).trans h2
    have : c3 = 1 / 10000 := rfl
    rw [this] at h3
    nlinarith
  have hE : (1 + par.c₂) ^ q ≤ ((S.card : ℝ) * S'.card)⁻¹ *
      ∑ a₁ ∈ S, ∑ s' ∈ S', |RF L F (a₁ - (s₀ + s'))| ^ q := by
    linarith
  -- the pair space
  set T := S'.image (s₀ + ·) with hTdef
  have hinj : Function.Injective (s₀ + · : ZMod N → ZMod N) := fun a b h => add_left_cancel h
  have hTc : T.card = S'.card := Finset.card_image_of_injective _ hinj
  have hTne : T.Nonempty := hS'ne.image _
  have hmomP : (1 + par.c₂) ^ q ≤ (((S ×ˢ T).card : ℝ))⁻¹ *
      ∑ x ∈ S ×ˢ T, (RF L F (x.1 - x.2)) ^ q := by
    rw [Finset.card_product, hTc, Finset.sum_product]
    have : ∀ a₁ ∈ S, ∑ t ∈ T, (RF L F (a₁ - t)) ^ q =
        ∑ s' ∈ S', |RF L F (a₁ - (s₀ + s'))| ^ q := by
      intro a₁ _
      rw [hTdef, Finset.sum_image (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [abs_of_nonneg (W58A.RF_nonneg hF0 _ _)]
    simp_rw [Finset.sum_congr rfl this]
    push_cast
    exact hE
  have hK : ∀ x ∈ S ×ˢ T, x.1 - x.2 ∉ Kset par L S S' F s₀ →
      RF L F (x.1 - x.2) < 1 + par.c₂ / 2 := by
    intro x hx hxK
    by_contra hlt
    push Not at hlt
    apply hxK
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    obtain ⟨s', hs', hs'e⟩ := Finset.mem_image.1 h2
    unfold Kset
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨x.1, h1, s', hs', by rw [hs'e]⟩, hlt⟩
  have hjc : ((1 + par.c₂ / 2) / (1 + par.c₂)) ^ q ≤ par.c₂ / 1000 := by
    refine le_trans (pow_le_pow_of_le_one (by positivity) ?_ hq1) par.hjc
    rw [div_le_one (by linarith)]; linarith
  have hcont : ∀ a ∈ T, ∀ x ∈ L, x - a ∈ bohrSet N Ω ((1 + τ) * ω) := by
    intro a ha x hx
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ha
    have h1 := bohrSet_add_subset N Ω s₀ hs₀ s' hs'
    have h2 := BohrRegular.neg_mem_bohrSet Ω h1
    have h3 := bohrSet_add_subset N Ω x hx _ h2
    rw [← sub_eq_add_neg] at h3
    refine BohrRegular.bohrSet_mono Ω ?_ h3
    linarith [hsumω, show (1 + τ) * ω = ω + τ * ω by ring]
  have hLp := (regular_translation_bound Creg (by rw [hCreg]; norm_num) N Ω hΩ ω hω0 hω1 hreg).1
  obtain ⟨A₁, A₂, hA₁, hA₂, hd₁, hd₂, hfrac⟩ := W58A.core S T L (bohrSet N Ω ((1 + τ) * ω))
    (Kset par L S S' F s₀) F hM0 hc₂0 hF0 hFM hFsupp hLpos hLp hcont hSne hTne hmomP hK hjc
  refine ⟨s₀, hs₀, A₁, A₂, hA₁, hA₂, hd₁, ?_, hfrac⟩
  rw [← hTc]; exact hd₂

end BasecaseSetup
end MultilinearJumps

end
