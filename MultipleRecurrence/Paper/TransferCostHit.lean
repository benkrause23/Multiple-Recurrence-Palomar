module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.TransferDefs
public import MultipleRecurrence.Paper.TransferCostAlg
public import MultipleRecurrence.Paper.RecordMass

/-! # Proposition `transfer`: the hit mass of the cutoff

The weighted mass of sampled points hitting the exceptional set `E`, by `reads_estimate` with
`t = 1`, `s = 2` (`second_factor`); the `L^2` norm of the product `∏ H_i`, by Hölder and
`reads_estimate` with `t = m`, `s = 50 m` (`first_factor`); and Cauchy-Schwarz (`hit_bound`). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCost

theorem readsConst_nonneg (bs : ℕ) {s t : ℝ} (ht : 0 < t) (hts : t < s) :
    0 ≤ readsConst bs s t := by
  unfold readsConst maximalConst
  have h1 : 0 ≤ s / t - 1 := by
    rw [sub_nonneg, le_div_iff₀ ht]; linarith
  have h2 : 0 ≤ s / t := div_nonneg (by linarith) ht.le
  positivity

theorem isDyadicIn_self {P : Finset ℤ} (hP : Paper.IsDyadicRoot P) : Paper.IsDyadicIn P P :=
  (Subdivision.mem_dyadicGrid.1 (Subdivision.root_mem_dyadicGrid hP)).2

theorem rpow_sq_aux (Z K : ℝ) (hZ : 0 ≤ Z) (hm : 1 ≤ m)
    (h : Z ^ (1 / (100 * (m : ℝ))) ≤ K) : Z ^ (1 / (50 * (m : ℝ))) ≤ K ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : Z ^ (1 / (50 * (m : ℝ))) = (Z ^ (1 / (100 * (m : ℝ)))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ]
    congr 1
    push_cast
    field_simp
    norm_num
  rw [e]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hZ _) h 2

theorem abs_sq_rpow (h : ℝ) (m : ℕ) : |h ^ 2| ^ (50 * (m : ℝ)) = |h| ^ (100 * (m : ℝ)) := by
  rw [abs_pow, ← Real.rpow_natCast |h| 2, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  push_cast
  ring

open Classical in
theorem first_factor {q : ℝ} (b : Fin m → ℤ) (hm : 1 ≤ m) (T : TestSums m q) {P : Finset ℤ}
    (hP : Paper.IsDyadicRoot P) {ι : Type} [Fintype ι] (x : ι → ℤ) (hx : ∀ a, x a ∈ P)
    (w : ι → ℝ) (hw : ∀ a, 0 < w a)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a => x a = y), w a ≤ 1)
    (N : ι → ℕ) (hN : ∀ a, 0 < N a)
    (hs : ∀ (a : ι) (n : ℕ), 1 ≤ n → n ≤ N a → ∀ i, x a + b i * n ∈ P)
    {K : ℝ} (hK : ∀ i, avgNorm P (100 * (m : ℝ)) (T.H i) ≤ K) :
    ∑ a, ∑ n ∈ Finset.Icc 1 (N a), w a / (P.card * N a) * ∏ i, (T.H i (x a + b i * n)) ^ 2 ≤
      (readsConst (Paper.bStar b) (50 * m) m * K ^ 2) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hPc := RecordMass.card_pos' hP
  have key := record_mass_le b (Finset.univ : Finset (Fin m)) (ι := ι) P hP x hx w hw hsite
    (fun _ => P) (fun a => ⟨isDyadicIn_self hP, hx a⟩)
    (fun i _ y => (T.H i y) ^ 2) (fun i _ y => sq_nonneg _) N hN
    (s := 50 * (m : ℝ)) (t := (m : ℝ)) (by exact_mod_cast hm)
    (by simp) (by linarith) (K := K ^ 2) ?_
    (fun i a n => if x a + b i * n ∈ P then (T.H i (x a + b i * n)) ^ 2 else 0)
    (fun i a n => rfl)
  · simp only [Finset.card_univ, Fintype.card_fin] at key
    refine le_trans (le_of_eq ?_) key
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hs a n hn.1 hn.2 i, ↓reduceIte]
  · intro i _
    have hsub : Finset.univ.image (fun _ : ι => P) ⊆ {P} := by
      intro B hB
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hB
      simp
    have h1 : ∑ B ∈ Finset.univ.image (fun _ : ι => P), ∑ y ∈ B,
        (P.card : ℝ)⁻¹ * |T.H i y ^ 2| ^ (50 * (m : ℝ)) ≤
        (P.card : ℝ)⁻¹ * ∑ y ∈ P, |T.H i y| ^ (100 * (m : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ =>
        Finset.sum_nonneg fun y _ => by positivity)).trans ?_
      rw [Finset.sum_singleton, Finset.mul_sum]
      exact le_of_eq (Finset.sum_congr rfl fun y _ => by rw [abs_sq_rpow])
    have h2 : avgNorm P (100 * (m : ℝ)) (T.H i) =
        ((P.card : ℝ)⁻¹ * ∑ y ∈ P, |T.H i y| ^ (100 * (m : ℝ))) ^ (1 / (100 * (m : ℝ))) := rfl
    have hZ : 0 ≤ (P.card : ℝ)⁻¹ * ∑ y ∈ P, |T.H i y| ^ (100 * (m : ℝ)) := by positivity
    have := rpow_sq_aux _ K hZ hm (h2 ▸ hK i)
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun y _ => by
      positivity) h1 (by positivity)).trans this

open Classical in
theorem second_factor (b : Fin m → ℤ) {P : Finset ℤ}
    (hP : Paper.IsDyadicRoot P) {ι : Type} [Fintype ι] (x : ι → ℤ) (hx : ∀ a, x a ∈ P)
    (w : ι → ℝ) (hw : ∀ a, 0 < w a)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a => x a = y), w a ≤ 1)
    (N : ι → ℕ) (hN : ∀ a, 0 < N a)
    (hs : ∀ (a : ι) (n : ℕ), 1 ≤ n → n ≤ N a → ∀ i, x a + b i * n ∈ P)
    (E : Finset ℤ) (hE : E ⊆ P) (j : Fin m) :
    ∑ a, ∑ n ∈ Finset.Icc 1 (N a), w a / (P.card * N a) *
        (if x a + b j * n ∈ E then (1 : ℝ) else 0) ≤
      readsConst (Paper.bStar b) 2 1 * ((E.card : ℝ) / P.card) ^ (1 / (2 : ℝ)) := by
  have hPc := RecordMass.card_pos' hP
  have key := record_mass_le b ({j} : Finset (Fin m)) (ι := ι) P hP x hx w hw hsite
    (fun _ => P) (fun a => ⟨isDyadicIn_self hP, hx a⟩)
    (fun i _ y => if y ∈ E then (1 : ℝ) else 0) (fun i _ y => by split_ifs <;> norm_num) N hN
    (s := 2) (t := 1) le_rfl (by simp) (by norm_num)
    (K := ((E.card : ℝ) / P.card) ^ (1 / (2 : ℝ))) ?_
    (fun i a n => if x a + b i * n ∈ P then (if x a + b i * n ∈ E then (1 : ℝ) else 0) else 0)
    (fun i a n => rfl)
  · simp only [Finset.card_singleton, pow_one, Finset.prod_singleton] at key
    refine le_trans (le_of_eq ?_) key
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    simp only [hs a n hn.1 hn.2 j, ↓reduceIte]
  · intro i _
    have hsub : Finset.univ.image (fun _ : ι => P) ⊆ {P} := by
      intro B hB
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hB
      simp
    have h1 : ∑ B ∈ Finset.univ.image (fun _ : ι => P), ∑ y ∈ B,
        (P.card : ℝ)⁻¹ * |(if y ∈ E then (1 : ℝ) else 0)| ^ (2 : ℝ) ≤
        (E.card : ℝ) / P.card := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ =>
        Finset.sum_nonneg fun y _ => by positivity)).trans ?_
      rw [Finset.sum_singleton]
      have : ∀ y, (P.card : ℝ)⁻¹ * |(if y ∈ E then (1 : ℝ) else 0)| ^ (2 : ℝ) =
          (P.card : ℝ)⁻¹ * (if y ∈ E then (1 : ℝ) else 0) := fun y => by
        split_ifs <;> simp
      simp only [this]
      rw [← Finset.mul_sum, Finset.sum_boole]
      have hf : P.filter (· ∈ E) = E :=
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 hE)
      rw [hf, div_eq_inv_mul]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun y _ => by
      positivity) h1 (by norm_num)

end TransferCost

end MultilinearJumps

end
