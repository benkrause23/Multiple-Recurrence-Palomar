module

public import MultipleRecurrence.Paper.TransferCostHit
public import MultipleRecurrence.Paper.TransferCostBasic

/-! # Proposition `transfer`: the cost of the cutoff

(T2) The difference of the averages of `W` and of `W · cut` is bounded by the hit mass of the
exceptional set, which is controlled by Cauchy-Schwarz from `first_factor` and `second_factor`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCost

theorem hit_bound {q : ℝ} (b : Fin m → ℤ) (hm : 1 ≤ m) (T : TestSums m q) {P : Finset ℤ}
    (hP : Paper.IsDyadicRoot P) {ι : Type} [Fintype ι] (x : ι → ℤ) (hx : ∀ a, x a ∈ P)
    (w : ι → ℝ) (hw : ∀ a, 0 < w a)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a => x a = y), w a ≤ 1)
    (N : ι → ℕ) (hN : ∀ a, 0 < N a)
    (hs : ∀ (a : ι) (n : ℕ), 1 ≤ n → n ≤ N a → ∀ i, x a + b i * n ∈ P)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i, avgNorm P (100 * (m : ℝ)) (T.H i) ≤ K)
    (E : Finset ℤ) (hE : E ⊆ P) (j : Fin m) :
    ∑ a, ∑ n ∈ Finset.Icc 1 (N a), w a / (P.card * N a) *
        ((∏ i, T.H i (x a + b i * n)) * (if x a + b j * n ∈ E then (1 : ℝ) else 0)) ≤
      Real.sqrt (readsConst (Paper.bStar b) (50 * m) m ^ m) * K ^ m *
        (Real.sqrt (readsConst (Paper.bStar b) 2 1) * ((E.card : ℝ) / P.card) ^ ((1 : ℝ) / 4)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hPc := RecordMass.card_pos' hP
  have hc1 : 0 ≤ readsConst (Paper.bStar b) (50 * m) m :=
    readsConst_nonneg _ hm0 (by linarith)
  have hc2 : 0 ≤ readsConst (Paper.bStar b) 2 1 := readsConst_nonneg _ one_pos (by norm_num)
  have hr : 0 ≤ (E.card : ℝ) / P.card := by positivity
  have hF := first_factor b hm T hP x hx w hw hsite N hN hs hK
  have hS := second_factor b hP x hx w hw hsite N hN hs E hE j
  set T' := Finset.univ.sigma (fun a : ι => Finset.Icc 1 (N a)) with hT'
  set σ : (Σ _ : ι, ℕ) → ℝ := fun p => w p.1 / (P.card * N p.1) with hσ
  have hσ0 : ∀ p, 0 ≤ σ p := fun p => by
    have := hw p.1
    positivity
  set f : (Σ _ : ι, ℕ) → ℝ := fun p => ∏ i, T.H i (x p.1 + b i * p.2) with hf
  set g : (Σ _ : ι, ℕ) → ℝ := fun p => if x p.1 + b j * p.2 ∈ E then (1 : ℝ) else 0 with hg
  have hcs := RecordMass.cs T' σ hσ0 f g
  rw [Finset.sum_sigma'] at hF hS ⊢
  have hSA : ∑ p ∈ T', σ p * f p ^ 2 ≤
      (readsConst (Paper.bStar b) (50 * m) m * K ^ 2) ^ m := by
    refine le_trans (le_of_eq ?_) hF
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hσ, hf, Finset.prod_pow]
  have hSB : ∑ p ∈ T', σ p * g p ^ 2 ≤
      readsConst (Paper.bStar b) 2 1 * ((E.card : ℝ) / P.card) ^ (1 / (2 : ℝ)) := by
    refine le_trans (le_of_eq ?_) hS
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hσ, hg]
    split_ifs <;> norm_num
  refine hcs.trans ?_
  have h1 : Real.sqrt (∑ p ∈ T', σ p * f p ^ 2) ≤
      Real.sqrt (readsConst (Paper.bStar b) (50 * m) m ^ m) * K ^ m := by
    refine (Real.sqrt_le_sqrt hSA).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul, mul_comm 2 m, pow_mul, Real.sqrt_mul (pow_nonneg hc1 _),
      Real.sqrt_sq (pow_nonneg hK0 _)]
  have h2 : Real.sqrt (∑ p ∈ T', σ p * g p ^ 2) ≤
      Real.sqrt (readsConst (Paper.bStar b) 2 1) * ((E.card : ℝ) / P.card) ^ ((1 : ℝ) / 4) := by
    refine (Real.sqrt_le_sqrt hSB).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hc2, Real.sqrt_eq_rpow (((E.card : ℝ) / P.card) ^ (1 / (2 : ℝ))),
      ← Real.rpow_mul hr]
    norm_num
  exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)

/-- The averages of `W` and of `W · cut` differ by at most the average of the hit indicators. -/
theorem avg_diff_le {q : ℝ} (b : Fin m → ℤ) (T : TestSums m q) (cut : ℤ → ℝ)
    (hcut : ∀ y, 0 ≤ cut y ∧ cut y ≤ 1) (P E : Finset ℤ)
    (hE : ∀ y ∈ P, y ∈ E ↔ cut y ≠ 1) (x : ℤ) (N : ℕ)
    (hs : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ i, x + b i * n ∈ P) :
    |Paper.intAverage b T.W N x - Paper.intAverage b (fun i y => T.W i y * cut y) N x| ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ j,
        ((∏ i, T.H i (x + b i * n)) * (if x + b j * n ∈ E then (1 : ℝ) else 0)) := by
  unfold Paper.intAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n hn => ?_)) (inv_nonneg.2 (Nat.cast_nonneg N))
  rw [Finset.mem_Icc] at hn
  refine (prod_diff_le (fun i => T.W i (x + b i * n)) (fun i => T.H i (x + b i * n))
    (fun i => cut (x + b i * n)) (fun i => abs_W_le T i _) (fun i => hcut _)).trans
    (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [mul_comm]
  congr 1
  have := hE _ (hs n hn.1 hn.2 j)
  by_cases h : cut (x + b j * n) = 1
  · have h' : x + b j * n ∉ E := fun hh => (this.1 hh) h
    simp [h, h']
  · have h' : x + b j * n ∈ E := this.2 h
    simp [h, h']

end TransferCost

set_option linter.unusedVariables false in
/-- (T2) the cost of inserting the cutoff, by `reads_estimate` (the group is the root itself). -/
theorem cutoff_cost (b : Fin m → ℤ) (hm : 1 ≤ m) :
    ∃ Ccut : ℝ, 0 < Ccut ∧ ∀ {q : ℝ} (T : TestSums m q) (s : ℤ) (e : ℕ) (K : ℝ)
      (hK : ∀ i, avgNorm (Finset.Icc s (s + 2 ^ e - 1)) (100 * (m : ℝ)) (T.H i) ≤ K)
      (cut : ℤ → ℝ) (hcut : ∀ y, 0 ≤ cut y ∧ cut y ≤ 1) (C₀ : ℝ)
      (L : List Paper.Entry) (hL : ∀ a ∈ L, a.IsValid b C₀ (Finset.Icc s (s + 2 ^ e - 1)))
      (hsite : Paper.SiteCondition (Finset.Icc s (s + 2 ^ e - 1)) L)
      (N : Fin L.length → ℕ) (hN : ∀ a, 1 ≤ N a)
      (hpts : ∀ a i, L[a].center + b i * N a ∈ Finset.Icc s (s + 2 ^ e - 1)),
      ∑ a : Fin L.length, L[a].weight *
          |Paper.intAverage b T.W (N a) L[a].center -
            Paper.intAverage b (fun i y => T.W i y * cut y) (N a) L[a].center| ≤
        Ccut * (1 + K) ^ m *
          (((Finset.Icc s (s + 2 ^ e - 1)).filter fun y => cut y ≠ 1).card /
            (Finset.Icc s (s + 2 ^ e - 1)).card : ℝ) ^ ((1 : ℝ) / 4) *
          (Finset.Icc s (s + 2 ^ e - 1)).card := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set c1 := readsConst (Paper.bStar b) (50 * m) m with hc1def
  set c2 := readsConst (Paper.bStar b) 2 1 with hc2def
  have hc1 : 0 ≤ c1 := TransferCost.readsConst_nonneg _ hm0 (by linarith)
  have hc2 : 0 ≤ c2 := TransferCost.readsConst_nonneg _ one_pos (by norm_num)
  set α : ℝ := Real.sqrt (c1 ^ m) * Real.sqrt c2 with hα
  have hα0 : 0 ≤ α := by positivity
  refine ⟨m * α + 1, by positivity, ?_⟩
  intro q T s e K hK cut hcut C₀ L hL hsite N hN hpts
  set P := Finset.Icc s (s + 2 ^ e - 1) with hPdef
  have hP : Paper.IsDyadicRoot P := ⟨s, e, rfl⟩
  have hPc : (0 : ℝ) < P.card := RecordMass.card_pos' hP
  have hK0 : 0 ≤ K := by
    refine le_trans ?_ (hK ⟨0, hm⟩)
    unfold avgNorm
    positivity
  have hwpos : ∀ a : Fin L.length, 0 < L[a].weight := fun a =>
    (hL _ (List.getElem_mem _)).2.2.2
  have hx : ∀ a : Fin L.length, L[a].center ∈ P := fun a => (hL _ (List.getElem_mem _)).1
  have hNpos : ∀ a, 0 < N a := fun a => hN a
  have hs : ∀ (a : Fin L.length) (n : ℕ), 1 ≤ n → n ≤ N a → ∀ i, L[a].center + b i * n ∈ P :=
    fun a n _ hn i => TransferCost.sample_mem_Icc (hx a) (hpts a i) hn
  have hsite' := TransferCost.site_fin hsite
  set E := P.filter (fun y => cut y ≠ 1) with hEdef
  have hE : E ⊆ P := Finset.filter_subset _ _
  have hEmem : ∀ y ∈ P, y ∈ E ↔ cut y ≠ 1 := fun y hy => by
    rw [hEdef, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  set r : ℝ := (E.card : ℝ) / P.card with hr
  have hr0 : 0 ≤ r := by positivity
  have hρ0 : 0 ≤ r ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hr0 _
  -- the per-entry estimate
  have hentry : ∀ a : Fin L.length, L[a].weight *
      |Paper.intAverage b T.W (N a) L[a].center -
        Paper.intAverage b (fun i y => T.W i y * cut y) (N a) L[a].center| ≤
      (P.card : ℝ) * ∑ j, ∑ n ∈ Finset.Icc 1 (N a), L[a].weight / (P.card * N a) *
        ((∏ i, T.H i (L[a].center + b i * n)) *
          (if L[a].center + b j * n ∈ E then (1 : ℝ) else 0)) := by
    intro a
    have h1 := TransferCost.avg_diff_le b T cut hcut P E hEmem L[a].center (N a) (hs a)
    have hNa : (N a : ℝ) ≠ 0 := by exact_mod_cast (hNpos a).ne'
    have hPa : (P.card : ℝ) ≠ 0 := hPc.ne'
    refine (mul_le_mul_of_nonneg_left h1 (hwpos a).le).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    field_simp
  have hhit : ∀ j : Fin m, ∑ a : Fin L.length, ∑ n ∈ Finset.Icc 1 (N a),
      L[a].weight / (P.card * N a) *
        ((∏ i, T.H i (L[a].center + b i * n)) *
          (if L[a].center + b j * n ∈ E then (1 : ℝ) else 0)) ≤
      Real.sqrt (c1 ^ m) * K ^ m * (Real.sqrt c2 * r ^ ((1 : ℝ) / 4)) := fun j =>
    TransferCost.hit_bound b hm T hP (fun a : Fin L.length => L[a].center) hx
      (fun a : Fin L.length => L[a].weight) hwpos hsite' N hNpos hs hK0 hK E hE j
  calc ∑ a : Fin L.length, L[a].weight *
        |Paper.intAverage b T.W (N a) L[a].center -
          Paper.intAverage b (fun i y => T.W i y * cut y) (N a) L[a].center|
      ≤ ∑ a : Fin L.length, (P.card : ℝ) * ∑ j, ∑ n ∈ Finset.Icc 1 (N a),
          L[a].weight / (P.card * N a) * ((∏ i, T.H i (L[a].center + b i * n)) *
            (if L[a].center + b j * n ∈ E then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun a _ => hentry a
    _ = (P.card : ℝ) * ∑ j, ∑ a : Fin L.length, ∑ n ∈ Finset.Icc 1 (N a),
          L[a].weight / (P.card * N a) * ((∏ i, T.H i (L[a].center + b i * n)) *
            (if L[a].center + b j * n ∈ E then (1 : ℝ) else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (P.card : ℝ) * ∑ _j : Fin m,
          Real.sqrt (c1 ^ m) * K ^ m * (Real.sqrt c2 * r ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hhit j) hPc.le
    _ = (P.card : ℝ) * (m * (Real.sqrt (c1 ^ m) * K ^ m * (Real.sqrt c2 * r ^ ((1 : ℝ) / 4)))) := by
        simp
    _ = (P.card : ℝ) * r ^ ((1 : ℝ) / 4) * (m * α) * K ^ m := by rw [hα]; ring
    _ ≤ (P.card : ℝ) * r ^ ((1 : ℝ) / 4) * (m * α) * (1 + K) ^ m := by
        have hκ : K ^ m ≤ (1 + K) ^ m := pow_le_pow_left₀ hK0 (by linarith) m
        have : 0 ≤ (P.card : ℝ) * r ^ ((1 : ℝ) / 4) * (m * α) := by positivity
        exact mul_le_mul_of_nonneg_left hκ this
    _ ≤ (P.card : ℝ) * r ^ ((1 : ℝ) / 4) * (m * α + 1) * (1 + K) ^ m := by
        have : 0 ≤ (P.card : ℝ) * r ^ ((1 : ℝ) / 4) := by positivity
        have h2 : (P.card : ℝ) * r ^ ((1 : ℝ) / 4) * (m * α) ≤
            (P.card : ℝ) * r ^ ((1 : ℝ) / 4) * (m * α + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) this
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

end MultilinearJumps

end
