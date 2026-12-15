module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.OneIncreaseDefs
public import MultipleRecurrence.Paper.OneIncDyadic
public import MultipleRecurrence.Paper.OneIncNumGap
public import MultipleRecurrence.Paper.OneIncChainOutcome
public import MultipleRecurrence.Paper.OneIncModelNum
public import MultipleRecurrence.Paper.OneIncModelMain
public import MultipleRecurrence.Paper.OneIncPlanTransfer
public import MultipleRecurrence.Paper.OneIncPlanBuild
public import MultipleRecurrence.Paper.OneIncCostMove
public import MultipleRecurrence.Paper.OneIncCostTotal

/-! # Lemma 4.1: final assembly (C16)

`oneIncrease_of_adj_transfer`: Lemma 4.1 from `adj` and Proposition `transfer`. Choose the `adj`
exponent, the polynomial exponents of Step 3 and of `transfer`, and the single exponent `C₁` of
`gap_consequences`; then run Steps 2-5 and read off the conclusion. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncAssembly

/-- The density of a sublist of nonnegatively weighted entries is at most the density. -/
theorem density_groupEntries_le {L : List Paper.Entry} (hw : ∀ a ∈ L, 0 ≤ a.weight)
    (Hs stopped : Finset (Finset ℤ)) (grp : Finset ℤ → Finset ℤ) (A I : Finset ℤ) :
    density (groupEntries Hs stopped grp L A) I ≤ density L I := by
  classical
  unfold density
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  have e : (groupEntries Hs stopped grp L A).filter (fun a => decide (a.host = I)) =
      L.filter fun a => decide (a.host = I) &&
        decide (a.host ∈ Hs ∧ a.host ∉ stopped ∧ grp a.host = A) := by
    unfold groupEntries; rw [List.filter_filter]
  rw [e, SparseDiscard.filter_sum_eq, SparseDiscard.filter_sum_eq]
  refine Subdivision.list_sum_le _ _ _ fun a ha => ?_
  have h0 := hw a ha
  by_cases h1 : a.host ∈ Hs ∧ a.host ∉ stopped ∧ grp a.host = A <;>
    by_cases h2 : a.host = I
  · subst h2; simp [h1]
  · simp [h2]
  · subst h2; simp [h1, h0]
  · simp [h2]

/-- Sum of bounded terms is bounded by a single power. -/
theorem sum_le_pow {X qq K s : ℝ} {a b c : ℕ} (hX : 6 ≤ X) (hq : qq ≤ X ^ a) (hK : K ≤ X ^ b)
    (hs : s ≤ X ^ c) : 2 + qq + K + s ≤ X ^ (a + b + c + 2) := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ a ≤ X ^ (a + b + c + 1) := pow_le_pow_right₀ hX1 (by omega)
  have h2 : X ^ b ≤ X ^ (a + b + c + 1) := pow_le_pow_right₀ hX1 (by omega)
  have h3 : X ^ c ≤ X ^ (a + b + c + 1) := pow_le_pow_right₀ hX1 (by omega)
  have h4 : X ≤ X ^ (a + b + c + 1) := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ _ := pow_le_pow_right₀ hX1 (by omega)
  have h5 : 0 ≤ X ^ (a + b + c + 1) := by positivity
  calc 2 + qq + K + s ≤ 4 * X ^ (a + b + c + 1) := by linarith
    _ ≤ X * X ^ (a + b + c + 1) := by nlinarith
    _ = X ^ (a + b + c + 2) := by ring

end OneIncAssembly

open OneIncAssembly in
/-- (C16) Lemma 4.1 from `adj` and `transfer`. -/
theorem oneIncrease_of_adj_transfer (b : Fin m → ℤ) (hadj : ∀ C₀ w : ℝ, AdjStatement b C₀ w)
    (htr : ∀ C₀ : ℝ, TransferStatement b C₀) : OneIncreaseStatement b := by
  classical
  intro hm hinj hb0 C₀ h8
  have hm1 : 1 ≤ m := by omega
  have hC₀ : 1 ≤ C₀ := OneIncPlanBuild.one_le_of_bStar hm1 hb0 h8
  obtain ⟨w, hw1, hw2, hwc⟩ := exists_adj_exponent m
  obtain ⟨D₁, hD₁⟩ := modelOutcome_exists b C₀ w (hadj C₀ w) hm hinj hb0 h8 hC₀ hw1 hw2 hwc
  obtain ⟨Ct, hCt⟩ := apply_transfer b C₀ (htr C₀) hm hinj hb0 h8
  obtain ⟨N, hN⟩ := OneIncModel.num_base hm1 hC₀
  obtain ⟨C₁, hgap⟩ := gap_consequences ((D₁ + D₁ + (N + 7) + 2) * Ct + N + D₁)
    ((D₁ + D₁ + (N + 7) + 2) * Ct + N + D₁ + 1)
  refine ⟨C₁, fun P hP v hv L hL hsite hord p p' ε hdens hε hε2 hpp' h4 hH => ?_⟩
  set D : ℕ := (D₁ + D₁ + (N + 7) + 2) * Ct + N + D₁ with hDdef
  have hp'2 : 2 ≤ p' := by linarith
  have hp2 : 2 ≤ p := by linarith
  have hp'p : p' ≤ p := by linarith
  obtain ⟨hX6, -, -, ha0, ha1, hainv⟩ := OneIncModel.X_facts hp2 hε hε2
  set X : ℝ := 2 + p + ε⁻¹ with hXdef
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨hT, -, -, -⟩ := hN p ε hp2 hε hε2
  set Tp1 : ℝ := (oiTstar m C₀ (ε / 100) : ℝ) + 1 with hTp1
  have hTp1_1 : 1 ≤ Tp1 := by
    have : (0 : ℝ) ≤ oiTstar m C₀ (ε / 100) := Nat.cast_nonneg _
    rw [hTp1]; linarith
  have hTpos : 0 < Tp1 := by linarith
  set Q₀ : ℝ := X ^ (D + 1) with hQ₀
  -- sparse hosts
  set Hs : Finset (Finset ℤ) := (Paper.occupiedHosts L).filter
    (fun I => density L I < Real.exp (-p') ∧ Real.exp Q₀ ≤ I.card) with hHsdef
  have hHsgrid : Hs ⊆ dyadicGrid P := by
    intro I hI
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_filter.1 hI).1)
    exact Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn (hL e he).2.1,
      (hL e he).2.1⟩
  obtain ⟨co⟩ := chain_exists hm1 b hb0 hC₀ ha0 ha1 (oiPstar m C₀ (ε / 100) p) P hP v hv Hs hHsgrid
  have hHscard : ∀ I ∈ Hs, Real.exp Q₀ ≤ I.card := fun I hI => (Finset.mem_filter.1 hI).2.2
  have hQD : X ^ D₁ ≤ Q₀ := pow_le_pow_right₀ hX1 (by omega)
  obtain ⟨qq, K, hqq, hK, hqq2, hK1, ⟨mo⟩⟩ :=
    hD₁ p ε hp2 hε hε2 Q₀ hQD co hHscard L hP hsite hL
  -- transfer
  set ξ : ℝ := (ε / 100) / Tp1 with hξdef
  have hξ0 : 0 < ξ := by positivity
  have hξ1 : ξ < 1 := by
    rw [hξdef, div_lt_one hTpos]; linarith
  obtain ⟨R, hR1, hRle, hR⟩ := hCt qq K ξ hqq2 hK1 hξ0 hξ1
  have hξinv : ξ⁻¹ ≤ X ^ (N + 7) := by
    rw [hξdef, inv_div, pow_add]
    exact mul_le_mul hT hainv (by positivity) (by positivity)
  have hsum := sum_le_pow hX6 hqq hK hξinv
  have hsum0 : 0 ≤ 2 + qq + K + ξ⁻¹ := by
    have : 0 ≤ ξ⁻¹ := by positivity
    linarith
  have hRD : R ≤ X ^ D := by
    refine hRle.trans ?_
    calc (2 + qq + K + ξ⁻¹) ^ Ct ≤ (X ^ (D₁ + D₁ + (N + 7) + 2)) ^ Ct :=
          pow_le_pow_left₀ hsum0 hsum Ct
      _ = X ^ ((D₁ + D₁ + (N + 7) + 2) * Ct) := (pow_mul _ _ _).symm
      _ ≤ X ^ D := pow_le_pow_right₀ hX1 (by omega)
  have hTD : Tp1 ≤ X ^ D := hT.trans (pow_le_pow_right₀ hX1 (by omega))
  obtain ⟨g1, g2, g3, g4, g5⟩ := hgap p p' ε Q₀ R Tp1 hε hε2 h4 hpp' hH le_rfl
    (pow_le_pow_right₀ hX1 (by omega)) hR1 hRD hTp1_1 hTD
  have hRpos : 0 < R := by linarith
  have hw : ∀ a ∈ L, 0 ≤ a.weight := fun a ha => (hL a ha).2.2.2.le
  have hdensG : ∀ A ∈ mo.good, ∀ I ∈ Paper.occupiedHosts (groupEntries Hs co.stopped co.grp L A),
      max (density (groupEntries Hs co.stopped co.grp L A) I) ((I.card : ℝ)⁻¹) ≤ 1 / R := by
    intro A _ I hI
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hI)
    obtain ⟨heL, heHs, -, -⟩ := OneIncCost.mem_groupEntries.1 he
    obtain ⟨hlt, hcard⟩ := (Finset.mem_filter.1 heHs).2
    refine max_le ?_ ?_
    · exact ((density_groupEntries_le hw _ _ _ _ _).trans hlt.le).trans g4
    · have hc : (0 : ℝ) < Real.exp Q₀ := Real.exp_pos _
      calc ((e.host.card : ℝ))⁻¹ ≤ (Real.exp Q₀)⁻¹ := inv_anti₀ hc hcard
        _ ≤ 1 / R := by
          rw [one_div]
          exact inv_anti₀ hRpos g5
  obtain ⟨Mf, hMf, htrans⟩ := hR co (by rw [hξdef, div_mul_cancel₀ _ hTpos.ne']) L hL hsite mo
    hdensG
  let S3 : Stage3 b C₀ (ε / 100) (oiPstar m C₀ (ε / 100) p) qq K R P v L :=
    ⟨Hs, co, mo, Mf, hMf, htrans⟩
  have hR₀ : Tp1 / ⌈Tp1 / (ε / 100)⌉₊ ≤ ε / 100 := by
    have h1 : Tp1 / (ε / 100) ≤ ⌈Tp1 / (ε / 100)⌉₊ := Nat.le_ceil _
    have h2 : 0 < Tp1 / (ε / 100) := by positivity
    rw [div_le_iff₀ (lt_of_lt_of_le h2 h1)]
    rw [div_le_iff₀ ha0] at h1
    linarith
  obtain ⟨pl⟩ := plan_exists S3 hP hm1 hb0 h8 hL hsite hord p p' Q₀ hp'p ha0 hdens
    (fun I => Finset.mem_filter.trans Iff.rfl) g1 g2 g3 hR₀
  have hmove := movement_cost S3 hP hm1 hC₀ ha0 ha1 hv hL hsite p p' hp'p rfl hdens pl
  have htot := total_cost_le S3 p p' pl hmove
  refine ⟨List.ofFn pl.fate, by simp, ?_, ?_, pl.ordered, pl.dense⟩
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hk' : k < L.length := by simpa using hk
    simpa [List.getElem_zip] using pl.allowed ⟨k, hk'⟩
  · have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    calc _ ≤ 13 * (ε / 100) * P.card := htot
      _ ≤ ε * P.card := by nlinarith

end MultilinearJumps

end
