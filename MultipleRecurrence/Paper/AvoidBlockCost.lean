module

public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidSlotMain
public import MultipleRecurrence.Paper.AvoidLossSetup
public import MultipleRecurrence.Paper.AvoidLossTuple
public import MultipleRecurrence.Paper.PathBound

/-! # Lemma `avoid`: the cost of different blocks (A8c)

Records whose mark and `k_a` lie in different blocks: the height bound `A₀` turns the label sum
into `A₀^{|V|}`, a union bound runs over the block boundaries, and the path estimate
`path_bound`, integrated over the block `B`, bounds the weight of the eligible entries. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidBlock

theorem alg2 (A B c S : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    (A / B) * (S / A * c) = c * B⁻¹ * S := by
  field_simp

theorem alg_L (w A L : ℝ) (hA : A ≠ 0) (hL : L ≠ 0) : L * (w / (A * L)) = w / A := by
  field_simp

theorem alg3 (c n d e B : ℝ) (hB : B ≠ 0) :
    c * B⁻¹ * (n * (d * e * B)) = c * n * d * e := by
  field_simp

/-- the weight of the entries of the block `B` eligible for `l` at the subdivision `M₁`, by the
path estimate integrated over `B`. -/
theorem block_path_bound (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hC₀ : 1 ≤ C₀) (B : Finset ℤ)
    (M₀ M₁ : ℕ) (hM₁ : 1 ≤ M₁) (h : ℝ) (hh0 : 0 ≤ h)
    (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ h) (l : ℕ) :
    ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (Nat.log 2 X.L[a].len ≤ l ∧ l ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card)
      then X.L[a].weight else 0) ≤
      (2 + Real.logb 2 C₀) * ((M₁ : ℝ)⁻¹ + h) * B.card := by
  classical
  have hw : ∀ a ∈ X.L, 0 < a.weight := fun a ha => (X.hL a ha).2.2.2
  set E := (dyadicGrid X.A).filter (fun I => I ⊆ B ∧ ∃ a ∈ X.L, a.host = I ∧
    Nat.log 2 a.len ≤ l ∧ l ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ a).card) with hE
  have h1 : ∑ a : Fin X.L.length, (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (Nat.log 2 X.L[a].len ≤ l ∧ l ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card)
      then X.L[a].weight * 1 else 0) ≤
      ∑ I ∈ E, (∑ a : Fin X.L.length, (if X.L[a].host = I then X.L[a].weight else 0)) * 1 := by
    refine AvoidSlot.fiber_bound E _ (fun a : Fin X.L.length => X.L[a].host)
      (fun a => X.L[a].weight) (fun _ => 1) (fun a => (AvoidLoss.weight_pos X a).le)
      (fun _ => zero_le_one) ?_
    intro a ha
    simp only [hE, Finset.mem_filter]
    refine ⟨Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn (X.hL _ (X.mem_L a)).2.1,
      (X.hL _ (X.mem_L a)).2.1⟩, ?_, X.L[a], X.mem_L a, rfl, ha.2⟩
    rw [← ha.1]
    exact (subdivisionHost_spec b C₀ X.A X.isDyadicRoot X.L X.hL M₀ _ (X.mem_L a)).2.1
  have h2 : ∀ I ∈ E, (∑ a : Fin X.L.length, (if X.L[a].host = I then X.L[a].weight else 0)) * 1 =
      density X.L I * ∑ y ∈ B, (if y ∈ I then (1 : ℝ) else 0) := by
    intro I hI
    have hI' := Finset.mem_filter.1 hI
    have hIg := hI'.1
    have hIB := hI'.2.1
    rw [mul_one, AvoidSlot.sum_fin_host, ← Subdivision.density_mul_card hIg X.L]
    congr 1
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hIB]
  have h3 : ∑ I ∈ E, density X.L I * ∑ y ∈ B, (if y ∈ I then (1 : ℝ) else 0) =
      ∑ y ∈ B, ∑ I ∈ E.filter (fun I => y ∈ I), density X.L I := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter (s := E)]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> simp
  have h4 : ∀ y ∈ B, ∑ I ∈ E.filter (fun I => y ∈ I), density X.L I ≤
      (2 + Real.logb 2 C₀) * ((M₁ : ℝ)⁻¹ + h) := by
    intro y _
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun I _ _ => Subdivision.density_nonneg X.L hw))
      (path_bound b C₀ hC₀ X.A X.isDyadicRoot X.L X.hL
        X.hsite M₁ hM₁ l h hh0 hh y)
    intro I hI
    obtain ⟨hI1, hy⟩ := Finset.mem_filter.1 hI
    have hIg := (Finset.mem_filter.1 hI1).1
    obtain ⟨-, a, ha, hah, hk⟩ := (Finset.mem_filter.1 hI1).2
    exact Finset.mem_filter.2 ⟨hIg, hy, a, ha, hah, hk⟩
  calc _ ≤ _ := by simpa only [mul_one] using h1
    _ = ∑ I ∈ E, density X.L I * ∑ y ∈ B, (if y ∈ I then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl h2
    _ = _ := h3
    _ ≤ ∑ y ∈ B, (2 + Real.logb 2 C₀) * ((M₁ : ℝ)⁻¹ + h) := Finset.sum_le_sum h4
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring


open Classical in
/-- the weight of the entry `a` if its block is `B` and some mark of `𝔟` is eligible. -/
noncomputable def costY (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ M₁ : ℕ) (B : Finset ℤ)
    (𝔟 : Finset ℕ) (a : Fin X.L.length) : ℝ :=
  if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
    ∃ l₀ ∈ 𝔟, Nat.log 2 X.L[a].len < l₀ ∧
      l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card then X.L[a].weight else 0

theorem costY_nonneg (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ M₁ : ℕ) (B : Finset ℤ)
    (𝔟 : Finset ℕ) (a : Fin X.L.length) : 0 ≤ costY X M₀ M₁ B 𝔟 a := by
  unfold costY
  split_ifs
  · exact (AvoidLoss.weight_pos X a).le
  · exact le_rfl

open Classical in
theorem cost_entry (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m)) (M₀ M₁ : ℕ)
    (Lsel : Fin X.L.length → ℕ) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) (B : Finset ℤ) (𝔟 : Finset ℕ)
    (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (hP : ∀ a n τ, P a n τ → subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) ∧
        ∃ l₀ ∈ 𝔟, Nat.log 2 X.L[a].len < l₀ ∧
          l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card)
    (a : Fin X.L.length) :
    ∑ n ∈ Finset.Icc 1 (Lsel a), (X.L[a].weight / (X.A.card * Lsel a)) *
        ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
          (if P a n τ then ∏ i, (τ i).elim 1
            (fun v => X.S.h i v (X.L[a].center + b i * n)) else 0) ≤
      (costY X M₀ M₁ B 𝔟 a / X.A.card) * A₀ ^ V.card := by
  have hApos : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hw := (AvoidLoss.weight_pos X a).le
  by_cases hQ : subdivisionHost X.A X.L M₀ X.L[a] = B ∧
      ∃ l₀ ∈ 𝔟, Nat.log 2 X.L[a].len < l₀ ∧
        l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card
  · have hYa : costY X M₀ M₁ B 𝔟 a = X.L[a].weight := by
      simp only [costY, hQ, and_self, ↓reduceIte]
    have hn : ∀ n ∈ Finset.Icc 1 (Lsel a),
        (X.L[a].weight / (X.A.card * Lsel a)) *
          ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
            (if P a n τ then ∏ i, (τ i).elim 1
              (fun v => X.S.h i v (X.L[a].center + b i * n)) else 0) ≤
        (X.L[a].weight / (X.A.card * Lsel a)) * A₀ ^ V.card := by
      intro n _
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg hw (mul_nonneg hApos.le (Nat.cast_nonneg _)))
      by_cases hb : ∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀
      · calc _ ≤ ∑ τ ∈ Finset.univ.filter
              (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V),
              ∏ i, (τ i).elim 1 (fun v => X.S.h i v (X.L[a].center + b i * n)) := by
              refine Finset.sum_le_sum fun τ _ => ?_
              split_ifs
              · exact le_rfl
              · exact AvoidGlue.prod_nonneg' X.S τ _
          _ = ∏ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) :=
              AvoidLoss.tuple_sum_prod (fun i v => X.S.h i v (X.L[a].center + b i * n)) V
          _ ≤ ∏ i ∈ V, A₀ := Finset.prod_le_prod₀
              (fun i _ => Finset.sum_nonneg fun v _ => AvoidGlue.h_nonneg X.S i v _) hb
          _ = A₀ ^ V.card := Finset.prod_const _
      · have : ∀ τ : LabelTuple X.S.Ω, ¬ P a n τ := fun τ hPτ => hb (hP a n τ hPτ).2.1
        simp only [this, ↓reduceIte, Finset.sum_const_zero]
        exact pow_nonneg (by linarith) _
    refine (Finset.sum_le_sum hn).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hYa]
    have hL : (Lsel a : ℝ) * (X.L[a].weight / (X.A.card * Lsel a)) ≤ X.L[a].weight / X.A.card := by
      rcases Nat.eq_zero_or_pos (Lsel a) with h0 | h0
      · rw [h0, Nat.cast_zero, zero_mul]; exact div_nonneg hw hApos.le
      · exact le_of_eq (alg_L _ _ _ hApos.ne' (by exact_mod_cast h0.ne'))
    calc (Lsel a : ℝ) * (X.L[a].weight / (X.A.card * Lsel a) * A₀ ^ V.card)
        = (Lsel a : ℝ) * (X.L[a].weight / (X.A.card * Lsel a)) * A₀ ^ V.card :=
          (mul_assoc _ _ _).symm
      _ ≤ X.L[a].weight / X.A.card * A₀ ^ V.card :=
          mul_le_mul_of_nonneg_right hL (pow_nonneg (by linarith) _)
      _ = _ := rfl
  · have hno : ∀ n (τ : LabelTuple X.S.Ω), ¬ P a n τ := fun n τ hPτ =>
      hQ ⟨(hP a n τ hPτ).1, (hP a n τ hPτ).2.2⟩
    simp only [hno, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (div_nonneg (costY_nonneg X M₀ M₁ B 𝔟 a) hApos.le)
      (pow_nonneg (by linarith) _)

theorem cost_union (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hC₀ : 1 ≤ C₀) (M₀ M₁ : ℕ)
    (hM₁ : 1 ≤ M₁) (h : ℝ) (hh0 : 0 ≤ h)
    (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ h) (B : Finset ℤ) (𝔟 : Finset ℕ) :
    ∑ a : Fin X.L.length, costY X M₀ M₁ B 𝔟 a ≤
      𝔟.card * ((2 + Real.logb 2 C₀) * ((M₁ : ℝ)⁻¹ + h) * B.card) := by
  classical
  have hunion : ∑ a : Fin X.L.length, costY X M₀ M₁ B 𝔟 a ≤ ∑ l₀ ∈ 𝔟, ∑ a : Fin X.L.length,
      (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (Nat.log 2 X.L[a].len ≤ l₀ ∧ l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card)
      then X.L[a].weight else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    have hnn : ∀ l₀ ∈ 𝔟, 0 ≤ (if subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (Nat.log 2 X.L[a].len ≤ l₀ ∧ l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card)
        then X.L[a].weight else 0) := fun l _ => by
      split_ifs
      · exact (AvoidLoss.weight_pos X a).le
      · exact le_rfl
    by_cases hQ : subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        ∃ l₀ ∈ 𝔟, Nat.log 2 X.L[a].len < l₀ ∧
          l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card
    · obtain ⟨hB', l₀, hl₀, hl1, hl2⟩ := hQ
      have hE : ∃ l₀ ∈ 𝔟, Nat.log 2 X.L[a].len < l₀ ∧
          l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card := ⟨l₀, hl₀, hl1, hl2⟩
      have hYa : costY X M₀ M₁ B 𝔟 a = X.L[a].weight := by
        simp only [costY, hB', hE, and_self, ↓reduceIte]
      have hsingle := Finset.single_le_sum (f := fun l₀ => if
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧
          (Nat.log 2 X.L[a].len ≤ l₀ ∧ l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card)
        then X.L[a].weight else 0) hnn hl₀
      rw [hYa]
      refine le_trans ?_ hsingle
      split_ifs with hc
      · exact le_rfl
      · exact absurd ⟨hB', hl1.le, hl2⟩ hc
    · have : costY X M₀ M₁ B 𝔟 a = 0 := by simp only [costY, hQ, ↓reduceIte]
      rw [this]
      exact Finset.sum_nonneg hnn
  refine hunion.trans ?_
  calc _ ≤ ∑ l₀ ∈ 𝔟, (2 + Real.logb 2 C₀) * ((M₁ : ℝ)⁻¹ + h) * B.card :=
        Finset.sum_le_sum fun l₀ _ => block_path_bound X hC₀ B M₀ M₁ hM₁ h hh0 hh l₀
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
theorem different_block_aux (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hC₀ : 1 ≤ C₀)
    (V : Finset (Fin m)) (M₀ M₁ : ℕ) (hM₁ : 0 < M₁)
    (Lsel : Fin X.L.length → ℕ) (h : ℝ) (hh0 : 0 ≤ h)
    (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ h) (A₀ : ℝ) (hA₀ : 1 ≤ A₀)
    (B : Finset ℤ) (𝔟 : Finset ℕ) (P : Fin X.L.length → ℕ → LabelTuple X.S.Ω → Prop)
    (hP : ∀ a n τ, P a n τ → subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) ∧
        ∃ l₀ ∈ 𝔟, Nat.log 2 X.L[a].len < l₀ ∧
          l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card) :
    (X.A.card / B.card : ℝ) * X.recMass V Lsel P ≤
      A₀ ^ V.card * 𝔟.card * (2 + Real.logb 2 C₀) * ((M₁ : ℝ)⁻¹ + h) := by
  have hc0 : 0 ≤ Real.logb 2 C₀ := Real.logb_nonneg (by norm_num) hC₀
  have hApos : (0 : ℝ) < X.A.card := by exact_mod_cast X.card_pos
  have hA0 : 0 ≤ A₀ := by linarith
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hMh : 0 ≤ (M₁ : ℝ)⁻¹ + h := add_nonneg (inv_nonneg.2 hM₁'.le) hh0
  have hrhs : 0 ≤ A₀ ^ V.card * 𝔟.card * (2 + Real.logb 2 C₀) * ((M₁ : ℝ)⁻¹ + h) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hA0 _) (Nat.cast_nonneg _)) (by linarith)) hMh
  rcases Nat.eq_zero_or_pos B.card with hB0 | hBpos'
  · rw [hB0, Nat.cast_zero, div_zero, zero_mul]
    exact hrhs
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hBpos'
  have hrec : X.recMass V Lsel P ≤ ∑ a : Fin X.L.length,
      (costY X M₀ M₁ B 𝔟 a / X.A.card) * A₀ ^ V.card := by
    unfold AvoidCtx.recMass
    exact Finset.sum_le_sum fun a _ =>
      cost_entry X V M₀ M₁ Lsel A₀ hA₀ B 𝔟 P hP a
  have hfin := mul_le_mul_of_nonneg_left hrec (div_nonneg hApos.le hBpos.le)
  refine hfin.trans ?_
  have e1 : (X.A.card / B.card : ℝ) * ∑ a : Fin X.L.length,
      (costY X M₀ M₁ B 𝔟 a / X.A.card) * A₀ ^ V.card =
      A₀ ^ V.card * (B.card : ℝ)⁻¹ * ∑ a, costY X M₀ M₁ B 𝔟 a := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
    exact alg2 _ _ _ _ hApos.ne' hBpos.ne'
  rw [e1]
  have h2 := cost_union X hC₀ M₀ M₁ hM₁ h hh0 hh B 𝔟
  calc A₀ ^ V.card * (B.card : ℝ)⁻¹ * ∑ a, costY X M₀ M₁ B 𝔟 a
      ≤ A₀ ^ V.card * (B.card : ℝ)⁻¹ *
        (𝔟.card * ((2 + Real.logb 2 C₀) * ((M₁ : ℝ)⁻¹ + h) * B.card)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hA0 _) (inv_nonneg.2 hBpos.le))
    _ = _ := alg3 _ _ _ _ _ hBpos.ne'

end AvoidBlock

set_option linter.unusedVariables false in
/-- (A8c) records whose mark and `k_a` lie in different blocks: cost by `path_bound`. -/
theorem different_block_cost (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (hC₀ : 1 ≤ C₀)
    (V : Finset (Fin m)) (M₀ M₁ : ℕ) (hdvd : M₀ ∣ M₁) (hM₁ : 0 < M₁)
    (Lsel : Fin X.L.length → ℕ) (h : ℝ) (hh0 : 0 ≤ h)
    (hh : ∀ I ∈ Paper.occupiedHosts X.L, density X.L I ≤ h) (A₀ : ℝ) (hA₀ : 1 ≤ A₀)
    (B : Finset ℤ) (𝔟 : Finset ℕ) :
    (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a n τ =>
        subdivisionHost X.A X.L M₀ X.L[a] = B ∧
        (∀ i ∈ V, ∑ v, X.S.h i v (X.L[a].center + b i * n) ≤ A₀) ∧
        ∃ l₀ ∈ 𝔟, Nat.log 2 X.L[a].len < l₀ ∧
          l₀ ≤ Nat.log 2 (subdivisionHost X.A X.L M₁ X.L[a]).card) ≤
      A₀ ^ V.card * 𝔟.card * (2 + Real.logb 2 C₀) * ((M₁ : ℝ)⁻¹ + h) := by
  have _ := hdvd
  exact AvoidBlock.different_block_aux X hC₀ V M₀ M₁ hM₁ Lsel h hh0 hh A₀ hA₀ B 𝔟 _
    (fun _ _ _ h => h)

end MultilinearJumps

end
