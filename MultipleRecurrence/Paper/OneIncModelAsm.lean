module

public import MultipleRecurrence.Paper.OneIncModelField
public import MultipleRecurrence.Paper.OneIncModelBad
public import MultipleRecurrence.Paper.OneIncNumMajorant

/-! # Lemma 4.1, Step 3: assembly of the `ModelOutcome`
Given display (nu) and the choice of the `ρ_i`, define the kept groups (those with small majorants)
and the `ModelOutcome`: the discarded groups are small by `large_majorant_size`, and display
(model) is `model_field_list`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

lemma bad_weight_le {b : Fin m → ℤ} {C₀ a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs) (L : List Paper.Entry)
    (hsite : Paper.SiteCondition P L) (hvalid : ∀ a ∈ L, a.IsValid b C₀ P)
    (good : Finset (Finset ℤ)) :
    ((L.filter fun a => decide (a.host ∈ Hs ∧ a.host ∉ co.stopped ∧ co.grp a.host ∉ good)).map
      Paper.Entry.weight).sum ≤ ∑ A ∈ co.groups \ good, (A.card : ℝ) := by
  classical
  have h1 := weight_le_card (P := P) L hsite (fun a ha => (entry_valid_parts (hvalid a ha)).1)
    (fun a ha => (entry_valid_parts (hvalid a ha)).2.2.2.le)
    (fun a => a.host ∈ Hs ∧ a.host ∉ co.stopped ∧ co.grp a.host ∉ good)
    ((co.groups \ good).biUnion id) (fun a ha hq => by
      obtain ⟨hH, hst, hnot⟩ := hq
      obtain ⟨hg, hsub⟩ := co.grp_mem a.host hH hst
      refine Finset.mem_biUnion.2 ⟨co.grp a.host, Finset.mem_sdiff.2 ⟨hg, hnot⟩, ?_⟩
      exact hsub (entry_valid_parts (hvalid a ha)).2.2.1.2.1)
  refine h1.trans ?_
  exact_mod_cast Finset.card_biUnion_le

/-- Assembly of the `ModelOutcome` from display (nu) and the choice of the `ρ_i`. -/
theorem assemble {b : Fin m → ℤ} {C₀ a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs)
    (hP : Paper.IsDyadicRoot P) (L : List Paper.Entry) (hsite : Paper.SiteCondition P L)
    (hvalid : ∀ a ∈ L, a.IsValid b C₀ P) (hm1 : 1 ≤ m) (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1)
    {w u r t M' cE cH : ℝ} (hu : 1 ≤ u) (huw : u < w) (hr100 : 100 * (m : ℝ) ≤ r)
    (hhol : u⁻¹ + (m : ℝ) * (r / 2)⁻¹ ≤ 1) (ht : 1 ≤ t)
    (ρ X Bd : Fin m → ℝ) (hρ0 : ∀ i, 0 < ρ i) (hX : ∀ i, 0 < X i) (hBd : ∀ j, 0 ≤ Bd j)
    (hBd' : ∀ A ∈ co.groups, ∀ j, ∀ y ∈ A, |co.g A j y| ≤ Bd j)
    {qq0 : ℝ} (W0 : Finset ℤ → TestSums m qq0)
    (hν1 : ∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |(W0 A).W i y - co.g A i y| ^ w ≤
      (t ^ 4 * ρ i) ^ w * P.card)
    (hν2 : ∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |(W0 A).H i y| ^ r ≤ (t ^ 2 * X i) ^ r * P.card)
    (hM' : 1 ≤ M') (hMc : cH * t ^ 2 ≤ M') (hcE : 0 ≤ cE) (hcH : 0 ≤ cH)
    (hcE_def : cE = readsConst (Paper.bStar b) w u)
    (hcH_def : cH = readsConst (Paper.bStar b) r (r / 2))
    (hρ2 : ∀ i, (1 + cE * t ^ 4 * M' ^ m) * ρ i * (∏ j ∈ Finset.univ.filter (· < i), X j) *
      ∏ j ∈ Finset.univ.filter (i < ·), Bd j ≤ a₀ / m) :
    ∃ qq K : ℝ, qq ≤ max qq0 2 ∧ K ≤ 1 + (∑ i, t ^ 2 * X i) * (m / a₀) ∧ 2 ≤ qq ∧ 1 ≤ K ∧
      Nonempty (ModelOutcome b C₀ a₀ pstar P v Hs co qq K L) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hr0 : 1 ≤ r := by linarith
  have hPpos : (0 : ℝ) < P.card := by
    obtain ⟨s0, K, hPe⟩ := hP
    have h1 : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    rw [hPe]
    exact_mod_cast Finset.card_pos.2 ⟨s0, Finset.mem_Icc.2 ⟨le_rfl, by push_cast; linarith⟩⟩
  set qq : ℝ := max qq0 2 with hqq
  have hq0 : qq0 ≤ qq := le_max_left _ _
  set W : Finset ℤ → TestSums m qq := fun A => tsMono (W0 A) hq0 with hW
  set K : ℝ := 1 + (∑ i, t ^ 2 * X i) * (m / a₀) with hK
  have hS0 : 0 ≤ ∑ i, t ^ 2 * X i := Finset.sum_nonneg fun i _ => by
    have := hX i; positivity
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (∑ i, t ^ 2 * X i) * (m / a₀) := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  refine ⟨qq, K, le_rfl, le_rfl, le_max_right _ _, hK1, ?_⟩
  -- the kept groups
  set good : Finset (Finset ℤ) := co.groups.filter
    (fun A => ∀ i, avgNorm A (100 * (m : ℝ)) ((W A).H i) ≤ K) with hgood
  have hgs : good ⊆ co.groups := Finset.filter_subset _ _
  have hν2' : ∀ i, ∑ A ∈ co.groups, ∑ y ∈ A, |(W A).H i y| ^ r ≤ (t ^ 2 * X i) ^ r * P.card :=
    hν2
  have hbad : ∑ A ∈ co.groups \ good, (A.card : ℝ) ≤ a₀ * P.card := by
    have h1 := large_majorant_size (m := m) co.groups (fun A => (W A).H) K r hr100
      hK0 (fun i => t ^ 2 * X i) (P.card : ℝ) hν2'
    have h2 : co.groups \ good =
        co.groups.filter (fun A => ∃ i, K < avgNorm A (100 * (m : ℝ)) ((W A).H i)) := by
      ext A
      simp only [Finset.mem_sdiff, Finset.mem_filter, hgood, not_and, not_forall, not_le]
      tauto
    rw [h2]
    refine h1.trans ?_
    have h3 : ∀ i, (t ^ 2 * X i / K) ^ r ≤ a₀ / m := by
      intro i
      have hXi := hX i
      have hb0 : 0 < t ^ 2 * X i / K := by positivity
      have hle : t ^ 2 * X i ≤ K * (a₀ / m) := by
        have hsi : t ^ 2 * X i ≤ ∑ j, t ^ 2 * X j :=
          Finset.single_le_sum (f := fun j => t ^ 2 * X j) (fun j _ => by
            have := hX j; positivity) (Finset.mem_univ i)
        have : (∑ j, t ^ 2 * X j) * (m / a₀) * (a₀ / m) = ∑ j, t ^ 2 * X j := by
          field_simp
        calc t ^ 2 * X i ≤ ∑ j, t ^ 2 * X j := hsi
          _ = (∑ j, t ^ 2 * X j) * (m / a₀) * (a₀ / m) := this.symm
          _ ≤ K * (a₀ / m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hK]; linarith
      have hq1 : t ^ 2 * X i / K ≤ a₀ / m := by
        rw [div_le_iff₀ hK0]; linarith
      have ha1 : a₀ / m ≤ 1 := by
        rw [div_le_one hm0]; linarith
      calc (t ^ 2 * X i / K) ^ r ≤ (t ^ 2 * X i / K) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hb0 (hq1.trans ha1) hr0
        _ ≤ a₀ / m := by rw [Real.rpow_one]; exact hq1
    calc ∑ i, (t ^ 2 * X i / K) ^ r * (P.card : ℝ) ≤ ∑ _i : Fin m, a₀ / m * P.card :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h3 i) hPpos.le
      _ = a₀ * P.card := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  refine ⟨⟨good, W, hgs, fun A hA i => (Finset.mem_filter.1 hA).2 i, ?_, ?_⟩⟩
  · exact (bad_weight_le co L hsite hvalid good).trans hbad
  · exact model_field_list co hP L hsite hvalid good hgs (fun A => (W A).W) (fun A => (W A).H)
      (fun B j y => abs_W_le_H (W B) j y) hu huw (by linarith) hhol ρ X Bd hρ0
      (fun i => (hX i).le) hBd hBd' hν1 hν2 hM' hMc hcE hcH hcE_def hcH_def hρ2 hm1

end OneIncModel

end MultilinearJumps

end
