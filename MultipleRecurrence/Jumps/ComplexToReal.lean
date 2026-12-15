module

public import MultipleRecurrence.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # From real inputs to complex inputs

A complex-valued multilinear average is a combination, with coefficients of norm at most `1`,
of `2 ^ m` averages of real-valued functions. A pigeonhole argument on jump pairs and a union
bound transfer the real-input jump bound to complex inputs, at the cost of the constant
`8 ^ m`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u v

namespace ComplexToReal

/-- Admissibility of `k` jump pairs. -/
private def Adm (lam : ℝ) (z : ℕ → ℂ) (k : ℕ) : Prop :=
  ∃ u v : ℕ → ℕ,
      (∀ j < k, 0 < u j ∧ u j < v j ∧ lam < ‖z (v j) - z (u j)‖) ∧
      ∀ j, j + 1 < k → v j ≤ u (j + 1)

private lemma adm_mono {lam : ℝ} {z : ℕ → ℂ} {k k' : ℕ} (h : Adm lam z k') (hkk : k ≤ k') :
    Adm lam z k := by
  obtain ⟨u, v, h1, h2⟩ := h
  exact ⟨u, v, fun j hj => h1 j (lt_of_lt_of_le hj hkk), fun j hj => h2 j (by omega)⟩

private lemma le_jumpCount_of_adm {lam : ℝ} {z : ℕ → ℂ} {k : ℕ} (h : Adm lam z k) :
    (k : ℕ∞) ≤ jumpCount lam z := by
  unfold jumpCount
  exact le_iSup₂ (f := fun (k : ℕ) (_ : ∃ u v : ℕ → ℕ,
      (∀ j < k, 0 < u j ∧ u j < v j ∧ lam < ‖z (v j) - z (u j)‖) ∧
      ∀ j, j + 1 < k → v j ≤ u (j + 1)) => (k : ℕ∞)) k h

private lemma adm_of_le_jumpCount {lam : ℝ} {z : ℕ → ℂ} {k : ℕ}
    (h : (k : ℕ∞) ≤ jumpCount lam z) : Adm lam z k := by
  by_contra hn
  have hk : k ≠ 0 := by
    rintro rfl
    exact hn ⟨fun _ => 1, fun _ => 2, by simp, by simp⟩
  have : jumpCount lam z ≤ ((k - 1 : ℕ) : ℕ∞) := by
    unfold jumpCount
    refine iSup₂_le fun k' hk' => ?_
    have : k' < k := by
      by_contra hlt
      exact hn (adm_mono hk' (not_lt.mp hlt))
    exact_mod_cast (by omega : k' ≤ k - 1)
  have := h.trans this
  have : k ≤ k - 1 := by exact_mod_cast this
  omega

private lemma chain_le {u v : ℕ → ℕ} {k : ℕ} (hu : ∀ j < k, u j < v j)
    (hv : ∀ j, j + 1 < k → v j ≤ u (j + 1)) :
    ∀ j j', j < j' → j' < k → v j ≤ u j' := by
  intro j j' hjj
  induction j', hjj using Nat.le_induction with
  | base => intro h; exact hv j h
  | succ j' hj ih =>
    intro h
    exact (ih (by omega)).trans ((hu j' (by omega)).le.trans (hv j' h))

end ComplexToReal

section Pigeonhole

open ComplexToReal

/-- Pigeonhole step. -/
theorem exists_le_jumpCount_of_eq_sum {S : Type v} [Fintype S] [Nonempty S] {z : ℕ → ℂ}
    {w : S → ℕ → ℂ} {ε : S → ℂ} (hε : ∀ s, ‖ε s‖ ≤ 1) (hz : ∀ N, z N = ∑ s, ε s * w s N)
    {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} (hk : (k : ℕ∞) ≤ jumpCount lam z) :
    ∃ s, (((k + Fintype.card S - 1) / Fintype.card S : ℕ) : ℕ∞) ≤
      jumpCount (lam / Fintype.card S) (w s) := by
  classical
  have _ := hlam
  obtain ⟨u, v, h1, h2⟩ := adm_of_le_jumpCount hk
  set n := Fintype.card S with hn
  have hnpos : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have key : ∀ j, ∃ s, j < k → lam / n < ‖w s (v j) - w s (u j)‖ := by
    intro j
    by_cases hj : j < k
    · by_contra hcon
      push Not at hcon
      have hle : ∀ s, ‖w s (v j) - w s (u j)‖ ≤ lam / n := fun s => by
        obtain ⟨_, h⟩ := hcon s
        exact h
      have h3 := (h1 j hj).2.2
      rw [hz, hz, ← Finset.sum_sub_distrib] at h3
      have h4 : ‖∑ s, (ε s * w s (v j) - ε s * w s (u j))‖ ≤ lam := by
        calc ‖∑ s, (ε s * w s (v j) - ε s * w s (u j))‖
            ≤ ∑ s, ‖ε s * w s (v j) - ε s * w s (u j)‖ := norm_sum_le _ _
          _ ≤ ∑ _s : S, lam / n := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [← mul_sub, norm_mul]
            calc ‖ε s‖ * ‖w s (v j) - w s (u j)‖ ≤ 1 * (lam / n) :=
                  mul_le_mul (hε s) (hle s) (norm_nonneg _) zero_le_one
              _ = lam / n := one_mul _
          _ = lam := by simp [← hn]; field_simp
      linarith
    · exact ⟨Classical.arbitrary S, fun h => absurd h hj⟩
  choose σ hσ using key
  have hpig : ∃ s, (k + n - 1) / n ≤ ((Finset.range k).filter (fun j => σ j = s)).card := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ s, ((Finset.range k).filter (fun j => σ j = s)).card = k := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := σ) (t := Finset.univ) (by simp)]
      simp
    have : ∑ s : S, (((Finset.range k).filter (fun j => σ j = s)).card + 1) ≤
        ∑ _s : S, (k + n - 1) / n :=
      Finset.sum_le_sum fun s _ => hcon s
    rw [Finset.sum_add_distrib, hsum] at this
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hn] at this
    have h5 : n * ((k + n - 1) / n) ≤ k + n - 1 := Nat.mul_div_le _ _
    omega
  obtain ⟨s, hs⟩ := hpig
  refine ⟨s, ?_⟩
  set A := (Finset.range k).filter (fun j => σ j = s) with hA
  let e := A.orderEmbOfFin rfl
  have hmem : ∀ i, e i ∈ A := fun i => Finset.orderEmbOfFin_mem A rfl i
  have hAk : ∀ i, e i < k := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hmem i)).1
  have hAs : ∀ i, σ (e i) = s := fun i => (Finset.mem_filter.mp (hmem i)).2
  let u' : ℕ → ℕ := fun j => if h : j < A.card then u (e ⟨j, h⟩) else 0
  let v' : ℕ → ℕ := fun j => if h : j < A.card then v (e ⟨j, h⟩) else 0
  have hadm : Adm (lam / n) (w s) A.card := by
    refine ⟨u', v', ?_, ?_⟩
    · intro j hj
      simp only [u', v', hj, ↓reduceDIte]
      have := hσ (e ⟨j, hj⟩) (hAk _)
      rw [hAs] at this
      exact ⟨(h1 _ (hAk _)).1, (h1 _ (hAk _)).2.1, this⟩
    · intro j hj
      have hj0 : j < A.card := by omega
      simp only [u', v', hj, ↓reduceDIte, hj0, ↓reduceDIte]
      refine chain_le (fun j hj => (h1 j hj).2.1) h2 _ _ ?_ (hAk _)
      exact e.strictMono (by simp)
  exact_mod_cast (Nat.cast_le.mpr hs : (((k + n - 1) / n : ℕ) : ℕ∞) ≤ A.card).trans
    (le_jumpCount_of_adm hadm)


end Pigeonhole

namespace ComplexToReal

section Expansion

variable {X : Type u} {m : ℕ}

/-- The real part or imaginary part of each factor, according to `s`. -/
private noncomputable def realPart (s : Fin m → Bool) (f : Fin m → X → ℂ) : Fin m → X → ℂ :=
  fun i y => if s i then (((f i y).im : ℝ) : ℂ) else (((f i y).re : ℝ) : ℂ)

/-- The unit coefficient attached to `s`. -/
private noncomputable def coef (s : Fin m → Bool) : ℂ := ∏ i, if s i then Complex.I else 1

private lemma norm_coef (s : Fin m → Bool) : ‖coef s‖ ≤ 1 := by
  unfold coef
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  split_ifs <;> simp

private lemma prod_expand (f : Fin m → X → ℂ) (x : Fin m → X) :
    ∏ i, f i (x i) = ∑ s : Fin m → Bool, coef s * ∏ i, realPart s f i (x i) := by
  have h : ∀ i, f i (x i) = ∑ b : Bool,
      (if b then Complex.I else 1) *
        (if b then (((f i (x i)).im : ℝ) : ℂ) else (((f i (x i)).re : ℝ) : ℂ)) := by
    intro i
    simp only [Fintype.sum_bool, ite_true]
    apply Complex.ext <;> simp
  calc ∏ i, f i (x i)
      = ∏ i, ∑ b : Bool, (if b then Complex.I else 1) *
        (if b then (((f i (x i)).im : ℝ) : ℂ) else (((f i (x i)).re : ℝ) : ℂ)) :=
        Finset.prod_congr rfl fun i _ => h i
    _ = ∑ s : Fin m → Bool, ∏ i, ((if s i then Complex.I else 1) *
        (if s i then (((f i (x i)).im : ℝ) : ℂ) else (((f i (x i)).re : ℝ) : ℂ))) :=
        Finset.prod_univ_sum _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.prod_mul_distrib]
        rfl

private lemma realPart_measurable {f : Fin m → X → ℂ} [MeasurableSpace X]
    (hf : ∀ i, Measurable (f i)) (s : Fin m → Bool) (i : Fin m) :
    Measurable (realPart s f i) := by
  unfold realPart
  by_cases h : s i
  · simp only [h, ↓reduceIte]
    exact Complex.measurable_ofReal.comp (Complex.measurable_im.comp (hf i))
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact Complex.measurable_ofReal.comp (Complex.measurable_re.comp (hf i))

private lemma realPart_norm {f : Fin m → X → ℂ} (hf1 : ∀ i y, ‖f i y‖ ≤ 1)
    (s : Fin m → Bool) (i : Fin m) (y : X) : ‖realPart s f i y‖ ≤ 1 := by
  unfold realPart
  by_cases h : s i
  · simp only [h, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hf1 i y)
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hf1 i y)

private lemma realPart_im (f : Fin m → X → ℂ) (s : Fin m → Bool) (i : Fin m) (y : X) :
    (realPart s f i y).im = 0 := by
  unfold realPart
  split_ifs <;> simp


/-- Abstract form of the reduction. -/
private theorem core {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (A : (Fin m → X → ℂ) → ℕ → X → ℂ)
    (hA : ∀ f N y, A f N y = ∑ s : Fin m → Bool, coef s * A (realPart s f) N y)
    {C c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hreal : ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
      (∀ i y, (f i y).im = 0) →
      ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
        μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ A f N y)} ≤
          ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c)))
    (f : Fin m → X → ℂ) (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i y, ‖f i y‖ ≤ 1)
    (lam : ℝ) (k : ℕ) (hlam : 0 < lam) (hlam2 : lam ≤ 2) (hk : 1 ≤ k) :
    μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ A f N y)} ≤
      ENNReal.ofReal (8 ^ m * C * lam⁻¹ * (k : ℝ) ^ (-c)) := by
  classical
  set n := Fintype.card (Fin m → Bool) with hn
  have hn' : n = 2 ^ m := by simp [hn]
  have hnpos : 0 < n := Fintype.card_pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  set k' := (k + n - 1) / n with hk'
  have hk'1 : 1 ≤ k' := by
    rw [hk']
    exact (Nat.one_le_div_iff hnpos).mpr (by omega)
  have hkk' : k ≤ k' * n := by
    have h1 := Nat.div_add_mod (k + n - 1) n
    have h2 := Nat.mod_lt (k + n - 1) hnpos
    rw [hk', Nat.mul_comm]
    generalize n * ((k + n - 1) / n) = t at h1
    omega
  have hsub : {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ A f N y)} ⊆
      ⋃ s : Fin m → Bool, {y | (k' : ℕ∞) ≤
        jumpCount (lam / n) (fun N ↦ A (realPart s f) N y)} := by
    intro y hy
    obtain ⟨s, hs⟩ := exists_le_jumpCount_of_eq_sum (S := Fin m → Bool)
      (z := fun N => A f N y) (w := fun s N => A (realPart s f) N y) (ε := coef)
      norm_coef (fun N => hA f N y) hlam.le hy
    exact Set.mem_iUnion.mpr ⟨s, hs⟩
  have hlam' : 0 < lam / n := div_pos hlam (by linarith)
  have hlam'2 : lam / n ≤ 2 := (div_le_self hlam.le hnR).trans hlam2
  have hbound : ∀ s : Fin m → Bool, μ {y | (k' : ℕ∞) ≤
        jumpCount (lam / n) (fun N ↦ A (realPart s f) N y)} ≤
      ENNReal.ofReal (C * (lam / n)⁻¹ * (k' : ℝ) ^ (-c)) := fun s =>
    hreal (realPart s f) (realPart_measurable hf s) (realPart_norm hf1 s)
      (realPart_im f s) (lam / n) k' hlam' hlam'2 hk'1
  calc μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ A f N y)}
      ≤ μ (⋃ s : Fin m → Bool, {y | (k' : ℕ∞) ≤
        jumpCount (lam / n) (fun N ↦ A (realPart s f) N y)}) := measure_mono hsub
    _ ≤ ∑ s : Fin m → Bool, μ {y | (k' : ℕ∞) ≤
        jumpCount (lam / n) (fun N ↦ A (realPart s f) N y)} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _s : Fin m → Bool, ENNReal.ofReal (C * (lam / n)⁻¹ * (k' : ℝ) ^ (-c)) :=
        Finset.sum_le_sum fun s _ => hbound s
    _ = n * ENNReal.ofReal (C * (lam / n)⁻¹ * (k' : ℝ) ^ (-c)) := by
        simp [← hn]
    _ ≤ ENNReal.ofReal (8 ^ m * C * lam⁻¹ * (k : ℝ) ^ (-c)) := by
        by_cases hC : C < 0
        · have : C * (lam / n)⁻¹ * (k' : ℝ) ^ (-c) ≤ 0 := by
            have : 0 ≤ (lam / n)⁻¹ * (k' : ℝ) ^ (-c) :=
              mul_nonneg (inv_nonneg.mpr hlam'.le) (Real.rpow_nonneg (by positivity) _)
            nlinarith
          rw [ENNReal.ofReal_of_nonpos this]
          simp
        · push Not at hC
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hkR : (0 : ℝ) < k := by exact_mod_cast hk
          have hk'R : (k : ℝ) / n ≤ k' := by
            rw [div_le_iff₀ (by linarith)]
            exact_mod_cast hkk'
          have h1 : (k' : ℝ) ^ (-c) ≤ ((k : ℝ) / n) ^ (-c) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hk'R (by linarith)
          have h2 : ((k : ℝ) / n) ^ (-c) = (k : ℝ) ^ (-c) * (n : ℝ) ^ c := by
            rw [Real.div_rpow hkR.le (by linarith), Real.rpow_neg hkR.le,
              Real.rpow_neg (by linarith : (0 : ℝ) ≤ n)]
            field_simp
          have h3 : (n : ℝ) ^ c ≤ n := by
            calc (n : ℝ) ^ c ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR hc1
              _ = n := Real.rpow_one _
          have h4 : (k' : ℝ) ^ (-c) ≤ (k : ℝ) ^ (-c) * n := by
            calc (k' : ℝ) ^ (-c) ≤ (k : ℝ) ^ (-c) * (n : ℝ) ^ c := h2 ▸ h1
              _ ≤ (k : ℝ) ^ (-c) * n :=
                mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hkR.le _)
          have h5 : (8 : ℝ) ^ m = (n : ℝ) ^ 3 := by
            rw [hn']; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hnn : (0 : ℝ) < n := by linarith
          have h6 : (n : ℝ) * (C * (lam / n)⁻¹ * (k' : ℝ) ^ (-c)) =
              n * C * (n / lam) * (k' : ℝ) ^ (-c) := by
            rw [inv_div]; ring
          rw [h6, h5]
          have h7 : (0 : ℝ) ≤ n * C * (n / lam) := by positivity
          calc (n : ℝ) * C * (n / lam) * (k' : ℝ) ^ (-c)
              ≤ n * C * (n / lam) * ((k : ℝ) ^ (-c) * n) :=
                mul_le_mul_of_nonneg_left h4 h7
            _ = (n : ℝ) ^ 3 * C * lam⁻¹ * (k : ℝ) ^ (-c) := by
                field_simp

end Expansion

end ComplexToReal

section Targets

open ComplexToReal

variable {m : ℕ}

private lemma sum_expand_avg {X : Type u} (f : Fin m → X → ℂ) (N : ℕ) (P : ℕ → Fin m → X) :
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i, f i (P n i) =
      ∑ s : Fin m → Bool, coef s *
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i, realPart s f i (P n i)) := by
  rw [Finset.sum_congr rfl (fun n _ => prod_expand f (P n)), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  ring

/-- Graph node `main#complex-to-real`, invertible case. -/
theorem jump_bound_of_real {X : Type u} [MeasurableSpace X] (μ : Measure X) (T : X ≃ᵐ X)
    (b : Fin m → ℤ) {C c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hreal : ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
      (∀ i y, (f i y).im = 0) →
      ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
        μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverage T b f N y)} ≤
          ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c)))
    (f : Fin m → X → ℂ) (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i y, ‖f i y‖ ≤ 1)
    (lam : ℝ) (k : ℕ) (hlam : 0 < lam) (hlam2 : lam ≤ 2) (hk : 1 ≤ k) :
    μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverage T b f N y)} ≤
      ENNReal.ofReal (8 ^ m * C * lam⁻¹ * (k : ℝ) ^ (-c)) :=
  core μ (fun f N y => multilinearAverage T b f N y)
    (fun f N y => sum_expand_avg f N (fun n i => (T.toEquiv ^ (b i * n)) y))
    hc hc1 hreal f hf hf1 lam k hlam hlam2 hk

/-- Graph node `main#complex-to-real`, non-invertible (iterate) case. -/
theorem jump_bound_of_real_iter {X : Type u} [MeasurableSpace X] (μ : Measure X) (T : X → X)
    (b : Fin m → ℤ) {C c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hreal : ∀ f : Fin m → X → ℂ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
      (∀ i y, (f i y).im = 0) →
      ∀ (lam : ℝ) (k : ℕ), 0 < lam → lam ≤ 2 → 1 ≤ k →
        μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverageIter T b f N y)} ≤
          ENNReal.ofReal (C * lam⁻¹ * (k : ℝ) ^ (-c)))
    (f : Fin m → X → ℂ) (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i y, ‖f i y‖ ≤ 1)
    (lam : ℝ) (k : ℕ) (hlam : 0 < lam) (hlam2 : lam ≤ 2) (hk : 1 ≤ k) :
    μ {y | (k : ℕ∞) ≤ jumpCount lam (fun N ↦ multilinearAverageIter T b f N y)} ≤
      ENNReal.ofReal (8 ^ m * C * lam⁻¹ * (k : ℝ) ^ (-c)) :=
  core μ (fun f N y => multilinearAverageIter T b f N y)
    (fun f N y => sum_expand_avg f N (fun n i => T^[(b i * n).toNat] y))
    hc hc1 hreal f hf hf1 lam k hlam hlam2 hk

end Targets

end MultilinearJumps

end
