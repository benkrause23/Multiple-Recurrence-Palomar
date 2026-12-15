module

public import MultipleRecurrence.Paper.AvoidTupleLeaf
public import MultipleRecurrence.Paper.AvoidLossSetup
public import MultipleRecurrence.Paper.AvoidSlotSum

/-! # Lemma `avoid`: the tuple bound, bookkeeping

Intervals and their enlargements, the record mass of a single tuple as an entry sum, and the
reduction of the entry sum to point sums over at most `2|J_τ|+1` representative lengths. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}
variable {b : Fin m → ℤ} {C₀ : ℝ} {κ C : ℕ} {C₁ Cstar q K ξ : ℝ}

namespace AvoidTuple

theorem subset_enlarge (B : Finset ℤ) (c : ℕ) : B ⊆ enlarge B c := by
  intro y hy
  exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩

theorem enlarge_mono (B : Finset ℤ) {c c' : ℕ} (h : c ≤ c') : enlarge B c ⊆ enlarge B c' := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.1 hy
  rw [Finset.mem_Icc] at hxy
  exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩

theorem enlarge_Icc (lo hi : ℤ) (c : ℕ) (h : lo ≤ hi) :
    enlarge (Finset.Icc lo hi) c = Finset.Icc (lo - c) (hi + c) := by
  ext z
  simp only [enlarge, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, h3, h4⟩
    omega
  · rintro ⟨h1, h2⟩
    by_cases hz1 : z < lo
    · exact ⟨lo, ⟨le_rfl, h⟩, by omega, by omega⟩
    · by_cases hz2 : hi < z
      · exact ⟨hi, ⟨h, le_rfl⟩, by omega, by omega⟩
      · exact ⟨z, ⟨by omega, by omega⟩, by omega, by omega⟩

theorem injOn_zmod (lo hi : ℤ) (n₀ : ℕ) (h : (Finset.Icc lo hi).card ≤ n₀) :
    Set.InjOn (fun z : ℤ => (z : ZMod n₀)) (Finset.Icc lo hi) := by
  intro z hz z' hz' hzz
  simp only [Finset.coe_Icc, Set.mem_Icc] at hz hz'
  have hc : (Finset.Icc lo hi).card = (hi + 1 - lo).toNat := Int.card_Icc lo hi
  have h1 : hi + 1 - lo ≤ n₀ := by
    have := Int.self_le_toNat (hi + 1 - lo)
    rw [hc] at h
    omega
  have hd : (n₀ : ℤ) ∣ z' - z := (ZMod.intCast_eq_intCast_iff_dvd_sub z z' n₀).1 hzz
  have : z' - z = 0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

theorem host_interval (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L) : ∃ lo hi : ℤ, lo ≤ hi ∧ B = Finset.Icc lo hi := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hB)
  obtain ⟨s, K', k, j, -, hk, hj, hI⟩ := (X.hL a ha).2.1
  refine ⟨s + j * 2 ^ k, s + (j + 1) * 2 ^ k - 1, ?_, hI⟩
  have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith

theorem card_Icc_nat (lo hi : ℤ) (h : lo ≤ hi) :
    ((Finset.Icc lo hi).card : ℤ) = hi + 1 - lo := by
  rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]

end AvoidTuple

open Classical in
/-- the record mass of a single tuple is an entry sum. -/
theorem AvoidTuple.recMass_single (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (Lsel : Fin X.L.length → ℕ) (τ : LabelTuple X.S.Ω) (hτ : ∀ j, (τ j).isSome ↔ j ∈ V)
    (Q1 Q2 : Fin X.L.length → Prop) (B : Finset ℤ) (hB : 0 < B.card) :
    (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a _ τ' => Q1 a ∧ τ' = τ ∧ Q2 a) =
      (B.card : ℝ)⁻¹ * ∑ a : Fin X.L.length,
        if Q1 a ∧ Q2 a then X.L[a].weight * labelProduct X.S.h b τ (Lsel a) X.L[a].center
        else 0 := by
  have hA : (X.A.card : ℝ) ≠ 0 := by exact_mod_cast X.card_pos.ne'
  have hB' : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold AvoidCtx.recMass
  rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hτF : τ ∈ Finset.univ.filter (fun τ : LabelTuple X.S.Ω => ∀ i, (τ i).isSome ↔ i ∈ V) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩
  by_cases h : Q1 a ∧ Q2 a
  · simp only [h.1, h.2, true_and, and_true, Finset.sum_ite_eq', hτF, ite_true]
    unfold labelProduct
    have hc : ∀ n : ℕ, X.L[a].weight / ((X.A.card : ℝ) * (Lsel a : ℝ)) *
        ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[a].center + b i * n)) =
        X.L[a].weight / (X.A.card : ℝ) * ((Lsel a : ℝ)⁻¹ *
          ∏ i, (τ i).elim 1 (fun u => X.S.h i u (X.L[a].center + b i * n))) := by
      intro n; ring
    rw [Finset.sum_congr rfl (fun n _ => hc n), ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
  · have hf : ∀ τ'' : LabelTuple X.S.Ω, ¬ (Q1 a ∧ τ'' = τ ∧ Q2 a) :=
      fun τ'' h' => h ⟨h'.1, h'.2.2⟩
    simp [hf, h]

/-- the record mass of a single tuple as a sum over a filtered set of entries. -/
theorem AvoidTuple.recMass_filter (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (V : Finset (Fin m))
    (Lsel : Fin X.L.length → ℕ) (τ : LabelTuple X.S.Ω) (hτ : ∀ j, (τ j).isSome ↔ j ∈ V)
    (Q1 Q2 : Fin X.L.length → Prop) [DecidablePred Q1] [DecidablePred Q2] (B : Finset ℤ)
    (hB : 0 < B.card) :
    (X.A.card / B.card : ℝ) * X.recMass V Lsel (fun a _ τ' => Q1 a ∧ τ' = τ ∧ Q2 a) =
      (B.card : ℝ)⁻¹ * ∑ a ∈ Finset.univ.filter (fun a => Q1 a ∧ Q2 a),
        X.L[a].weight * labelProduct X.S.h b τ (Lsel a) X.L[a].center := by
  rw [AvoidTuple.recMass_single X V Lsel τ hτ Q1 Q2 B hB, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by by_cases h : Q1 a ∧ Q2 a <;> simp [h]


namespace AvoidTuple

theorem host_subset_A (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L) : B ⊆ X.A := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hB)
  exact Subdivision.subset_of_isDyadicIn (X.hL a ha).2.1

theorem card_host_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L) : B.card ≤ 2 ^ X.e := by
  have h1 : B.card ≤ X.A.card := Finset.card_le_card (host_subset_A X B hB)
  have h2 : (X.A.card : ℤ) = 2 ^ X.e := AvoidSlot.card_A X
  have h3 : X.A.card = 2 ^ X.e := by exact_mod_cast h2
  omega

theorem site_finset_le (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (E : Finset (Fin X.L.length))
    (B : Finset ℤ) (hB : B ⊆ X.A) (hx : ∀ a ∈ E, X.L[a].center ∈ B) (f : ℤ → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ a ∈ E, X.L[a].weight * f X.L[a].center ≤ ∑ y ∈ B, f y := by
  calc ∑ a ∈ E, X.L[a].weight * f X.L[a].center
      = ∑ y ∈ B, ∑ a ∈ E.filter (fun a => X.L[a].center = y),
          X.L[a].weight * f X.L[a].center :=
        by
        symm
        exact Finset.sum_fiberwise_of_maps_to (g := fun a : Fin X.L.length => X.L[a].center) hx
          (fun a => X.L[a].weight * f X.L[a].center)
    _ = ∑ y ∈ B, (∑ a ∈ E.filter (fun a => X.L[a].center = y), X.L[a].weight) * f y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
    _ ≤ ∑ y ∈ B, 1 * f y := by
        refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (hf y)
        calc ∑ a ∈ E.filter (fun a => X.L[a].center = y), X.L[a].weight
            ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin X.L.length => X.L[a].center = y),
                X.L[a].weight :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset_filter _ (Finset.subset_univ _))
                (fun a _ _ => (AvoidLoss.weight_pos X a).le)
          _ ≤ 1 := AvoidLoss.site_fin X y (hB hy)
    _ = ∑ y ∈ B, f y := by simp

set_option linter.unusedFintypeInType false in
/-- the entry sum is bounded by the point sums at at most `2|J_τ|+1` representative lengths. -/
theorem entries_to_points (X : AvoidCtx b C₀ κ C C₁ Cstar q K ξ) (M₀ : ℕ) (B : Finset ℤ)
    (hB : B ∈ Paper.occupiedHosts X.L) (Lsel : Fin X.L.length → ℕ)
    (hLsel : ∀ a : Fin X.L.length, 1 ≤ X.L[a].len ∧ X.L[a].len ≤ Lsel a ∧
      Lsel a ≤ (subdivisionHost X.A X.L M₀ X.L[a]).card)
    (τ : LabelTuple X.S.Ω) (E : Finset (Fin X.L.length))
    (hE : ∀ a ∈ E, subdivisionHost X.A X.L M₀ X.L[a] = B) :
    ∃ reps : Finset ℕ, reps.card ≤ 2 * (X.J τ).card + 1 ∧
      (∀ U ∈ reps, 1 ≤ U ∧ U ≤ B.card ∧ ∃ a ∈ E, Lsel a ≤ U) ∧
      ∑ a ∈ E, X.L[a].weight * labelProduct X.S.h b τ (Lsel a) X.L[a].center ≤
        2 * ∑ U ∈ reps, ∑ y ∈ B, labelProduct X.S.h b τ U y + ∑ y ∈ B, X.errTuple τ y := by
  classical
  have hBA := host_subset_A X B hB
  have hh : ∀ i u y, 0 ≤ X.S.h i u y := fun i u y => X.h_nonneg i u y
  have hbS : b ∈ slopeLists b := Finset.mem_insert_self _ _
  obtain ⟨reps, hcard, hwit, hrep⟩ := scale_reps X.S.h hh (slopeLists b) b hbS τ X.e (X.J τ)
    (ι := {a // a ∈ E}) (fun a => Lsel a.1) B.card
    (fun a => ⟨(hLsel a.1).1.trans (hLsel a.1).2.1, by
      have := (hLsel a.1).2.2
      rwa [hE a.1 a.2] at this⟩) (card_host_le X B hB)
  refine ⟨reps, hcard, ?_, ?_⟩
  · intro U hU
    obtain ⟨h1, h2, ⟨a, ha⟩⟩ := hwit U hU
    exact ⟨h1, h2, a.1, a.2, ha⟩
  · have hpt : ∀ a ∈ E, X.L[a].weight * labelProduct X.S.h b τ (Lsel a) X.L[a].center ≤
        X.L[a].weight * (2 * ∑ U ∈ reps, labelProduct X.S.h b τ U X.L[a].center +
          X.errTuple τ X.L[a].center) := by
      intro a ha
      obtain ⟨U, hU, hbd⟩ := hrep ⟨a, ha⟩
      refine mul_le_mul_of_nonneg_left ?_ (AvoidLoss.weight_pos X a).le
      calc _ ≤ 2 * labelProduct X.S.h b τ U X.L[a].center + X.errTuple τ X.L[a].center :=
            hbd _
        _ ≤ _ := by
          have := Finset.single_le_sum (f := fun U => labelProduct X.S.h b τ U X.L[a].center)
            (fun U _ => labelProduct_nonneg' X.S.h hh b τ U _) hU
          linarith
    have hnn : ∀ U, ∀ y, 0 ≤ labelProduct X.S.h b τ U y := fun U y =>
      labelProduct_nonneg' X.S.h hh b τ U y
    have herr : ∀ y, 0 ≤ X.errTuple τ y := fun y =>
      Finset.sum_nonneg fun k _ => AvoidLoss.scaleOsc_nonneg X.S.h _ _ τ k y
    calc _ ≤ ∑ a ∈ E, X.L[a].weight * (2 * ∑ U ∈ reps, labelProduct X.S.h b τ U X.L[a].center +
          X.errTuple τ X.L[a].center) := Finset.sum_le_sum hpt
      _ = 2 * ∑ U ∈ reps, ∑ a ∈ E, X.L[a].weight * labelProduct X.S.h b τ U X.L[a].center +
          ∑ a ∈ E, X.L[a].weight * X.errTuple τ X.L[a].center := by
        have hsw : ∀ g : ℕ → Fin X.L.length → ℝ, ∑ a ∈ E, X.L[a].weight * (2 * ∑ U ∈ reps, g U a) =
            2 * ∑ U ∈ reps, ∑ a ∈ E, X.L[a].weight * g U a := by
          intro g
          simp only [Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun a _ => by ring
        simp only [mul_add, Finset.sum_add_distrib]
        rw [hsw (fun U a => labelProduct X.S.h b τ U X.L[a].center)]
      _ ≤ _ := by
        refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ => ?_)
          (by norm_num)) ?_
        · exact site_finset_le X E B hBA (fun a ha => by
            rw [← hE a ha]
            exact (X.hL _ (X.mem_L a)).2.2.1.2.1 |> fun h => (by
              have := (subdivisionHost_spec b C₀ X.A X.isDyadicRoot X.L X.hL M₀ _ (X.mem_L a)).2.1
              exact this (X.center_mem_host a))) _ (hnn U)
        · exact site_finset_le X E B hBA (fun a ha => by
            rw [← hE a ha]
            have := (subdivisionHost_spec b C₀ X.A X.isDyadicRoot X.L X.hL M₀ _ (X.mem_L a)).2.1
            exact this (X.center_mem_host a)) _ herr

end AvoidTuple

end MultilinearJumps

end
