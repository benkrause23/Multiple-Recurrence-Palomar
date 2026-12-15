module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1: `(twoends)` on a window
The display `(twoends)` for a family of entries admissible in an interval `J` (a collection with
total weight `≥ e^{-p}|J|` and the site condition), with the model `G` passing the test on `J`.
The functions are only controlled on `J`, so they are cut off outside `J`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncCost

theorem tolB_prod_filter (C₀ a₀ : ℝ) (i : Fin m) :
    ∏ j ∈ Finset.univ.filter (· < i), tolB m C₀ a₀ ((j : ℕ) + 1) = tolPB m C₀ a₀ i := by
  have h1 : ∀ k : ℕ, ∏ j ∈ Finset.range k, tolB m C₀ a₀ (j + 1) = tolPB m C₀ a₀ k := by
    intro k
    induction k with
    | zero => simp [tolPB]
    | succ k ih => rw [Finset.prod_range_succ, ih, tolPB_succ]
  rw [← h1]
  refine Finset.prod_bij (fun (j : Fin m) _ => (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro j _ j' _ h
    exact Fin.ext h
  · intro k hk
    have hk' := Finset.mem_range.1 hk
    exact ⟨⟨k, lt_trans hk' i.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  · intro j _
    rfl

theorem tolA_sum (hm : 1 ≤ m) {C₀ a₀ : ℝ} (hC₀ : 1 ≤ C₀) (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) :
    ∑ i : Fin m, tolA m C₀ a₀ ((i : ℕ) + 1) *
      ∏ j ∈ Finset.univ.filter (· < i), tolB m C₀ a₀ ((j : ℕ) + 1) = a₀ := by
  obtain ⟨-, -, -, -, h⟩ := tolerances_spec hm hC₀ ha₀ ha₀1
  simp only [tolB_prod_filter]
  rw [Fin.sum_univ_eq_sum_range (fun k => tolA m C₀ a₀ (k + 1) * tolPB m C₀ a₀ k) m]
  refine Eq.trans ?_ h
  refine Finset.sum_nbij' (fun k => k + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
    omega
  · intro k _
    simp
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro k _
    simp

theorem mem_of_admissible {b : Fin m → ℤ} {C₀ : ℝ} {J : Finset ℤ}
    (hJ : ∃ l h : ℤ, J = Finset.Icc l h) {x : ℤ} {N : ℕ} (hadm : Paper.Admissible b C₀ J x N)
    (i : Fin m) {n : ℕ} (hn : n ≤ N) : x + b i * n ∈ J := by
  obtain ⟨l, h, rfl⟩ := hJ
  obtain ⟨-, hx, hxi, -⟩ := hadm
  have h2 := hxi i
  simp only [Finset.mem_Icc] at hx h2 ⊢
  have hn' : (n : ℤ) ≤ N := by exact_mod_cast hn
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  rcases le_total 0 (b i) with hb | hb
  · have h3 := mul_le_mul_of_nonneg_left hn' hb
    have h4 := mul_nonneg hb hn0
    constructor <;> linarith
  · have h3 := mul_le_mul_of_nonpos_left hn' hb
    have h4 := mul_nonpos_of_nonpos_of_nonneg hb hn0
    constructor <;> linarith

theorem admissible_le_card {b : Fin m → ℤ} {C₀ : ℝ} {J : Finset ℤ}
    (hJ : ∃ l h : ℤ, J = Finset.Icc l h) {x : ℤ} {N : ℕ} (hadm : Paper.Admissible b C₀ J x N)
    (i : Fin m) (hi : b i ≠ 0) : N ≤ J.card := by
  obtain ⟨l, h, rfl⟩ := hJ
  obtain ⟨-, hx, hxi, -⟩ := hadm
  have h2 := hxi i
  simp only [Finset.mem_Icc] at hx h2
  have hb1 : (1 : ℤ) ≤ |b i| := Int.one_le_abs hi
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  have h3 : |b i * N| ≤ h - l := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : (N : ℤ) ≤ |b i * N| := by
    rw [abs_mul, abs_of_nonneg hN0]
    nlinarith
  rw [Int.card_Icc]
  omega

open Classical in
/-- `(twoends)` on a window `J`. -/
theorem twoends_window (hm : 1 ≤ m) {C₀ a₀ : ℝ} (hC₀ : 1 ≤ C₀) (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1)
    (b : Fin m → ℤ) {pstar p : ℝ} (hpstar : pstar = oiPstar m C₀ a₀ p)
    (v G : Fin m → ℤ → ℝ) (J : Finset ℤ) (hJ : ∃ l h : ℤ, J = Finset.Icc l h)
    (hv : ∀ i, ∀ y ∈ J, |v i y| ≤ 1)
    (hG : ∀ i, ∀ y ∈ J, |G i y| ≤ tolB m C₀ a₀ ((i : ℕ) + 1))
    (htest : TestHolds b C₀ pstar (fun i => tolA m C₀ a₀ ((i : ℕ) + 1)) v G J)
    {ι : Type} [Fintype ι] (x : ι → ℤ) (w : ι → ℝ) (N : ι → ℕ)
    (hw : ∀ c, 0 ≤ w c) (hadm : ∀ c, Paper.Admissible b C₀ J (x c) (N c))
    (hsite : ∀ y ∈ J, ∑ c ∈ Finset.univ.filter (fun c => x c = y), w c ≤ 1)
    (hW : Real.exp (-p) * J.card ≤ ∑ c, w c) :
    ∑ c, w c * |Paper.intAverage b v (N c) (x c) - Paper.intAverage b G (N c) (x c)| ≤
      2 * a₀ * ∑ c, w c := by
  obtain ⟨-, hspec, -, -, -⟩ := tolerances_spec hm hC₀ ha₀ ha₀1
  set B : Fin m → ℝ := fun i => tolB m C₀ a₀ ((i : ℕ) + 1) with hBdef
  set α : Fin m → ℝ := fun i => tolA m C₀ a₀ ((i : ℕ) + 1) with hαdef
  have hB : ∀ i, 1 ≤ B i := fun i => (hspec ((i : ℕ) + 1) (by omega)).2.2
  have hα0 : ∀ i, 0 ≤ α i := fun i => (hspec ((i : ℕ) + 1) (by omega)).1.le
  set v' : Fin m → ℤ → ℝ := fun i y => if y ∈ J then v i y else 0 with hv'
  set G' : Fin m → ℤ → ℝ := fun i y => if y ∈ J then G i y else 0 with hG'
  have hv1 : ∀ i y, |v' i y| ≤ 1 := by
    intro i y
    by_cases h : y ∈ J
    · simpa [hv', h] using hv i y h
    · simp [hv', h]
  have hG1 : ∀ i y, |G' i y| ≤ B i := by
    intro i y
    by_cases h : y ∈ J
    · simpa [hG', h] using hG i y h
    · simp only [hG', h, ite_false, abs_zero]
      linarith [hB i]
  have hpt : ∀ c n, n ≤ N c → ∀ i, x c + b i * n ∈ J := fun c n hn i =>
    mem_of_admissible hJ (hadm c) i hn
  have havv : ∀ c, Paper.intAverage b v' (N c) (x c) = Paper.intAverage b v (N c) (x c) := by
    intro c
    unfold Paper.intAverage
    congr 1
    refine Finset.sum_congr rfl fun n hn => Finset.prod_congr rfl fun i _ => ?_
    simp [hv', hpt c n (Finset.mem_Icc.1 hn).2 i]
  have havG : ∀ c, Paper.intAverage b G' (N c) (x c) = Paper.intAverage b G (N c) (x c) := by
    intro c
    unfold Paper.intAverage
    congr 1
    refine Finset.sum_congr rfl fun n hn => Finset.prod_congr rfl fun i _ => ?_
    simp [hG', hpt c n (Finset.mem_Icc.1 hn).2 i]
  have hprod : ∏ i, B i = ∏ i ∈ Finset.range m, tolB m C₀ a₀ (i + 1) :=
    Fin.prod_univ_eq_prod_range (fun i => tolB m C₀ a₀ (i + 1)) m
  have hpstar' : pstar = p + Real.log ((1 + ∏ i, B i) / a₀) := by
    rw [hpstar, oiPstar, hprod]
  have hα : ∑ i, α i * ∏ j ∈ Finset.univ.filter (· < i), B j ≤ a₀ :=
    (tolA_sum hm hC₀ ha₀ ha₀1).le
  have htest' : ∀ F : Finset ι, (∀ c ∈ F, ∀ c' ∈ F, x c = x c' → c = c') →
      Real.exp (-(p + Real.log ((1 + ∏ i, B i) / a₀))) * J.card ≤ F.card →
      ∀ (i : Fin m) (u : Fin m → ℤ → ℝ), (∀ j y, |u j y| ≤ 1) →
        (F.card : ℝ)⁻¹ * ∑ c ∈ F, |(N c : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N c),
          (v' i (x c + b i * n) - G' i (x c + b i * n)) *
            ∏ j ∈ Finset.univ.erase i, u j (x c + b j * n)| ≤ α i := by
    intro F hF hcard i u hu
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simpa using hα0 i
    have hFc : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
    let N' : ℤ → ℕ := fun y => if h : ∃ c ∈ F, x c = y then N h.choose else 0
    have hN' : ∀ c ∈ F, N' (x c) = N c := by
      intro c hc
      have h : ∃ c' ∈ F, x c' = x c := ⟨c, hc, rfl⟩
      simp only [N', h, dite_true]
      have := hF _ h.choose_spec.1 c hc h.choose_spec.2
      rw [this]
    have hinj : Set.InjOn x F := fun c hc c' hc' h => hF c hc c' hc' h
    have h1 := htest i (F.image x) N' u (by
        intro y hy
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
        exact (hadm c).2.1)
      (by rw [Finset.card_image_of_injOn hinj, hpstar']; exact hcard)
      (by
        intro y hy
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
        rw [hN' c hc]
        exact hadm c) hu
    rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hsum : ∑ n ∈ Finset.Icc 1 (N c), (v' i (x c + b i * n) - G' i (x c + b i * n)) *
        ∏ j ∈ Finset.univ.erase i, u j (x c + b j * n) =
        ∑ n ∈ Finset.Icc 1 (N c), (v i (x c + b i * n) - G i (x c + b i * n)) *
        ∏ j ∈ Finset.univ.erase i, u j (x c + b j * n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have := hpt c n (Finset.mem_Icc.1 hn).2 i
      simp [hv', hG', this]
    rw [hN' c hc, hsum]
  have key := twoends_bound b J x (fun c => (hadm c).2.1) w hw hsite N v' G' B α hB hv1 hG1 ha₀
    hα hW htest'
  refine le_trans (le_of_eq ?_) (key.1.trans key.2)
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [havv c, havG c]

end OneIncCost

end MultilinearJumps

end
