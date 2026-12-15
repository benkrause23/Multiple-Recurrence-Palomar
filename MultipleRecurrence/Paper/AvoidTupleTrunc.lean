module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.ZMod.Basic
public import MultipleRecurrence.Paper.AvoidDefs
public import MultipleRecurrence.Paper.AvoidLossTuple
public import MultipleRecurrence.Paper.RecordMass

/-! # Lemma `avoid`: truncating the labels on the cycle

(A7e): on the cycle `ZMod n₀`, truncating the label heights at `A₂` costs at most
`|V| (1+A₁)^{m+1}/A₂` summed over the tuples on `V`, from the `4m`-th moment bound and the
arithmetic-geometric mean inequality. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace AvoidTuple

/-- averaging `f(x + b n)` over `(x, n)` is averaging `f`. -/
theorem avg_shift (n₀ : ℕ) [NeZero n₀] (f : ZMod n₀ → ℝ) (c : ZMod n₀) :
    (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, f (x + c * n) =
      (n₀ : ℝ)⁻¹ * ∑ z : ZMod n₀, f z := by
  have hn₀ : (n₀ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n₀
  have h1 : ∀ n : ZMod n₀, ∑ x : ZMod n₀, f (x + c * n) = ∑ z : ZMod n₀, f z := fun n =>
    Fintype.sum_equiv (Equiv.addRight (c * n)) _ _ fun x => rfl
  rw [Finset.sum_comm]
  simp only [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

/-- power-mean: a `4m`-th moment bound gives all lower moment bounds. -/
theorem moment_le (n₀ : ℕ) [NeZero n₀] (H : ZMod n₀ → ℝ) (hH : ∀ z, 0 ≤ H z) (A₁ : ℝ)
    (hA₁ : 0 ≤ A₁) (p d : ℕ) (hd : 1 ≤ d) (hdp : d ≤ p)
    (hmom : (n₀ : ℝ)⁻¹ * ∑ z : ZMod n₀, H z ^ p ≤ A₁ ^ p) :
    (n₀ : ℝ)⁻¹ * ∑ z : ZMod n₀, H z ^ d ≤ A₁ ^ d := by
  have hn₀ : (0 : ℝ) < n₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n₀)
  have hσ : ∀ _ : ZMod n₀, 0 ≤ (n₀ : ℝ)⁻¹ := fun _ => by positivity
  have hmass : ∑ _z : ZMod n₀, (n₀ : ℝ)⁻¹ ≤ 1 := by
    simp [ZMod.card]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdpR : (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdp
  have hpR : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hdR hdpR
  have h := RecordMass.lp_mono (Finset.univ : Finset (ZMod n₀)) (fun _ => (n₀ : ℝ)⁻¹) hσ hmass
    H hH hdR hdpR
  simp only [Real.rpow_natCast] at h
  have h0 : 0 ≤ ∑ z : ZMod n₀, (n₀ : ℝ)⁻¹ * H z ^ d :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hσ z) (pow_nonneg (hH z) _)
  have hmom' : ∑ z : ZMod n₀, (n₀ : ℝ)⁻¹ * H z ^ p ≤ A₁ ^ p := by
    rw [← Finset.mul_sum]; exact hmom
  have h2 : (∑ z : ZMod n₀, (n₀ : ℝ)⁻¹ * H z ^ p) ^ (1 / (p : ℝ)) ≤ A₁ := by
    calc _ ≤ (A₁ ^ p) ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => mul_nonneg (hσ z)
            (pow_nonneg (hH z) _)) hmom' (by positivity)
      _ = A₁ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA₁]
          rw [mul_one_div_cancel hpR.ne', Real.rpow_one]
  have h3 := h.trans h2
  have hE : ∑ z : ZMod n₀, (n₀ : ℝ)⁻¹ * H z ^ d = (n₀ : ℝ)⁻¹ * ∑ z : ZMod n₀, H z ^ d := by
    rw [Finset.mul_sum]
  rw [hE] at h0 h3
  calc (n₀ : ℝ)⁻¹ * ∑ z : ZMod n₀, H z ^ d
      = (((n₀ : ℝ)⁻¹ * ∑ z : ZMod n₀, H z ^ d) ^ (1 / (d : ℝ))) ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
        rw [one_div_mul_cancel hdR.ne', Real.rpow_one]
    _ ≤ A₁ ^ d := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h3 d

theorem w_sum (V : Finset (Fin m)) (j : Fin m) (hj : j ∈ V) :
    ∑ k ∈ V, (1 + if k = j then (1 : ℝ) else 0) / ((V.card : ℝ) + 1) = 1 := by
  have hd : (0 : ℝ) < (V.card : ℝ) + 1 := by positivity
  have h1 : ∑ k ∈ V, (1 + if k = j then (1 : ℝ) else 0) = (V.card : ℝ) + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' V j]
    simp [hj]
  rw [← Finset.sum_div, h1]
  exact div_self hd.ne'

/-- the arithmetic-geometric mean step: `H_j ∏_V H_k ≤ ∑_V w_k H_k^d`. -/
theorem amgm_step (V : Finset (Fin m)) (j : Fin m) (hj : j ∈ V) (H : Fin m → ℝ)
    (hH : ∀ k, 0 ≤ H k) :
    (∏ k ∈ V, H k) * H j ≤
      ∑ k ∈ V, ((1 + if k = j then 1 else 0) / ((V.card : ℝ) + 1)) * H k ^ (V.card + 1) := by
  have hd : (0 : ℝ) < (V.card : ℝ) + 1 := by positivity
  have hw : ∀ k ∈ V, 0 ≤ (1 + if k = j then (1 : ℝ) else 0) / ((V.card : ℝ) + 1) := by
    intro k _; split_ifs <;> positivity
  have hsum := w_sum V j hj
  have hz : ∀ k ∈ V, 0 ≤ H k ^ (V.card + 1) := fun k _ => pow_nonneg (hH k) _
  have h := Real.geom_mean_le_arith_mean_weighted V
    (fun k => (1 + if k = j then (1 : ℝ) else 0) / ((V.card : ℝ) + 1))
    (fun k => H k ^ (V.card + 1)) hw hsum hz
  refine le_trans (le_of_eq ?_) h
  have hfac : ∀ k ∈ V, (H k ^ (V.card + 1)) ^ ((1 + if k = j then (1 : ℝ) else 0) /
      ((V.card : ℝ) + 1)) = H k * (if k = j then H k else 1) := by
    intro k _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hH k)]
    push_cast
    split_ifs with hkj
    · rw [show ((V.card : ℝ) + 1) * ((1 + 1) / ((V.card : ℝ) + 1)) = 2 by
        field_simp; norm_num]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    · rw [show ((V.card : ℝ) + 1) * ((1 + 0) / ((V.card : ℝ) + 1)) = 1 by
        field_simp; norm_num]
      simp
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq' V j]
  simp only [hj, ite_true]

end AvoidTuple

set_option linter.unusedFintypeInType false in
/-- (A7e) truncating the labels at height `A₂` on the cycle. `F j u` are the cycle copies. -/
theorem label_truncation {Ω : Fin m → Type} [∀ i, Fintype (Ω i)] (n₀ : ℕ) [NeZero n₀]
    (hn₀ : n₀.Prime) (b : Fin m → ℤ) (hb : ∀ j, ((b j : ℤ) : ZMod n₀) ≠ 0)
    (V : Finset (Fin m)) (F : (i : Fin m) → Ω i → ZMod n₀ → ℝ) (hF : ∀ i u y, 0 ≤ F i u y)
    (A₁ A₂ : ℝ) (hA₁ : 1 ≤ A₁) (hA₂ : 0 < A₂)
    (hmom : ∀ j, (n₀ : ℝ)⁻¹ * ∑ y : ZMod n₀, (∑ u, F j u y) ^ (4 * m) ≤ A₁ ^ (4 * m)) :
    ∑ τ ∈ Finset.univ.filter (fun τ : LabelTuple Ω => ∀ j, (τ j).isSome ↔ j ∈ V),
      ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
          ∏ j, (τ j).elim 1 (fun u => F j u (x + (b j : ZMod n₀) * n)) -
        A₂ ^ V.card * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
          ∏ j, (τ j).elim 1 (fun u =>
            F j u (x + (b j : ZMod n₀) * n) *
              (if ∑ v, F j v (x + (b j : ZMod n₀) * n) ≤ A₂ then 1 else 0) / A₂))) ≤
      V.card * (1 + A₁) ^ (m + 1) / A₂ := by
  have _ := hn₀
  have _ := hb
  set T := Finset.univ.filter (fun τ : LabelTuple Ω => ∀ j, (τ j).isSome ↔ j ∈ V) with hT
  -- notation for the points
  let Hs : Fin m → ZMod n₀ → ℝ := fun j z => ∑ u, F j u z
  have hHs : ∀ j z, 0 ≤ Hs j z := fun j z => Finset.sum_nonneg fun u _ => hF j u z
  let P1 : LabelTuple Ω → ZMod n₀ → ZMod n₀ → ℝ := fun τ x n =>
    ∏ j, (τ j).elim 1 (fun u => F j u (x + (b j : ZMod n₀) * n))
  let P2 : LabelTuple Ω → ZMod n₀ → ZMod n₀ → ℝ := fun τ x n =>
    ∏ j, (τ j).elim 1 (fun u => F j u (x + (b j : ZMod n₀) * n) *
      (if ∑ v, F j v (x + (b j : ZMod n₀) * n) ≤ A₂ then 1 else 0) / A₂)
  -- linearity
  have hlin : ∀ τ : LabelTuple Ω, ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, P1 τ x n -
        A₂ ^ V.card * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, P2 τ x n)) =
      (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, (P1 τ x n - A₂ ^ V.card * P2 τ x n) := by
    intro τ
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  -- the pointwise bound
  have hpt : ∀ x n : ZMod n₀, ∑ τ ∈ T, (P1 τ x n - A₂ ^ V.card * P2 τ x n) ≤
      A₂⁻¹ * ∑ j ∈ V, (∏ k ∈ V, Hs k (x + (b k : ZMod n₀) * n)) *
        Hs j (x + (b j : ZMod n₀) * n) := by
    intro x n
    set z : Fin m → ZMod n₀ := fun j => x + (b j : ZMod n₀) * n with hz
    set ι : Fin m → ℝ := fun j => if ∑ v, F j v (z j) ≤ A₂ then 1 else 0 with hι
    have e1 : ∑ τ ∈ T, P1 τ x n = ∏ k ∈ V, Hs k (z k) :=
      AvoidLoss.tuple_sum_prod (fun j u => F j u (z j)) V
    have e2 : ∑ τ ∈ T, P2 τ x n = ∏ k ∈ V, (Hs k (z k) * ι k / A₂) := by
      have := AvoidLoss.tuple_sum_prod (fun j u => F j u (z j) * ι j / A₂) V
      refine this.trans (Finset.prod_congr rfl fun k _ => ?_)
      simp only [Hs]
      rw [Finset.sum_mul, Finset.sum_div]
    have e3 : A₂ ^ V.card * ∏ k ∈ V, (Hs k (z k) * ι k / A₂) = ∏ k ∈ V, (Hs k (z k) * ι k) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      field_simp
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2, e3]
    have hnn : 0 ≤ ∏ k ∈ V, (Hs k (z k) * ι k) :=
      Finset.prod_nonneg fun k _ => mul_nonneg (hHs k _) (by simp only [hι]; split_ifs <;> norm_num)
    have hP : 0 ≤ ∏ k ∈ V, Hs k (z k) := Finset.prod_nonneg fun k _ => hHs k _
    by_cases hall : ∀ j ∈ V, Hs j (z j) ≤ A₂
    · have : ∏ k ∈ V, (Hs k (z k) * ι k) = ∏ k ∈ V, Hs k (z k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have : ι k = 1 := by simp only [hι]; exact ite_eq_left_iff.2 fun h => absurd (hall k hk) h
        rw [this, mul_one]
      rw [this, sub_self]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
      exact mul_nonneg hP (hHs j _)
    · push Not at hall
      obtain ⟨j₀, hj₀, hgt⟩ := hall
      have h1 : ∏ k ∈ V, Hs k (z k) - ∏ k ∈ V, (Hs k (z k) * ι k) ≤ ∏ k ∈ V, Hs k (z k) := by
        linarith
      refine h1.trans ?_
      have h2 : ∏ k ∈ V, Hs k (z k) ≤ A₂⁻¹ * ((∏ k ∈ V, Hs k (z k)) * Hs j₀ (z j₀)) := by
        have : A₂ ≤ Hs j₀ (z j₀) := hgt.le
        rw [← mul_assoc, mul_comm A₂⁻¹, mul_assoc]
        calc ∏ k ∈ V, Hs k (z k) = (∏ k ∈ V, Hs k (z k)) * (A₂⁻¹ * A₂) := by
              rw [inv_mul_cancel₀ hA₂.ne', mul_one]
          _ ≤ (∏ k ∈ V, Hs k (z k)) * (A₂⁻¹ * Hs j₀ (z j₀)) := by
              gcongr
          _ = _ := by ring
      refine h2.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.single_le_sum (f := fun j => (∏ k ∈ V, Hs k (z k)) * Hs j (z j))
        (fun j _ => mul_nonneg hP (hHs j _)) hj₀
  -- the average bound
  have havg : ∀ j ∈ V, (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
      (∏ k ∈ V, Hs k (x + (b k : ZMod n₀) * n)) * Hs j (x + (b j : ZMod n₀) * n) ≤
        A₁ ^ (V.card + 1) := by
    intro j hj
    have hdle : V.card + 1 ≤ 4 * m := by
      have : V.card ≤ m := by simpa using Finset.card_le_univ V
      have hm1 : 1 ≤ m := lt_of_le_of_lt (Nat.zero_le _) j.pos
      omega
    have hstep : ∀ x n : ZMod n₀,
        (∏ k ∈ V, Hs k (x + (b k : ZMod n₀) * n)) * Hs j (x + (b j : ZMod n₀) * n) ≤
          ∑ k ∈ V, ((1 + if k = j then 1 else 0) / ((V.card : ℝ) + 1)) *
            Hs k (x + (b k : ZMod n₀) * n) ^ (V.card + 1) := fun x n =>
      AvoidTuple.amgm_step V j hj (fun k => Hs k (x + (b k : ZMod n₀) * n))
        (fun k => hHs k _)
    calc _ ≤ (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
          ∑ k ∈ V, ((1 + if k = j then 1 else 0) / ((V.card : ℝ) + 1)) *
            Hs k (x + (b k : ZMod n₀) * n) ^ (V.card + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun n _ => hstep x n
      _ = ∑ k ∈ V, ((1 + if k = j then 1 else 0) / ((V.card : ℝ) + 1)) *
            ((n₀ : ℝ)⁻¹ * ∑ z : ZMod n₀, Hs k z ^ (V.card + 1)) := by
          have hswap : ∀ g : Fin m → ZMod n₀ → ZMod n₀ → ℝ, ∑ x : ZMod n₀, ∑ n : ZMod n₀,
              ∑ k ∈ V, g k x n = ∑ k ∈ V, ∑ x : ZMod n₀, ∑ n : ZMod n₀, g k x n := by
            intro g
            calc _ = ∑ x : ZMod n₀, ∑ k ∈ V, ∑ n : ZMod n₀, g k x n :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← AvoidTuple.avg_shift n₀ (fun z => Hs k z ^ (V.card + 1)) (b k)]
          simp only [← Finset.mul_sum]
          ring
      _ ≤ ∑ k ∈ V, ((1 + if k = j then 1 else 0) / ((V.card : ℝ) + 1)) *
            A₁ ^ (V.card + 1) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact AvoidTuple.moment_le n₀ (Hs k) (hHs k) A₁ (by linarith) (4 * m) _ (by omega)
            hdle (hmom k)
      _ = A₁ ^ (V.card + 1) := by
          rw [← Finset.sum_mul]
          rw [AvoidTuple.w_sum V j hj, one_mul]
  have hn2 : (0 : ℝ) ≤ (n₀ : ℝ)⁻¹ ^ 2 := by positivity
  change ∑ τ ∈ T, ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, P1 τ x n -
      A₂ ^ V.card * ((n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, P2 τ x n)) ≤ _
  rw [Finset.sum_congr rfl (fun τ _ => hlin τ), ← Finset.mul_sum]
  have hcomm : ∑ τ ∈ T, ∑ x : ZMod n₀, ∑ n : ZMod n₀, (P1 τ x n - A₂ ^ V.card * P2 τ x n) =
      ∑ x : ZMod n₀, ∑ n : ZMod n₀, ∑ τ ∈ T, (P1 τ x n - A₂ ^ V.card * P2 τ x n) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [hcomm]
  calc (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, ∑ τ ∈ T, (P1 τ x n - A₂ ^ V.card * P2 τ x n)
      ≤ (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, A₂⁻¹ * ∑ j ∈ V,
          (∏ k ∈ V, Hs k (x + (b k : ZMod n₀) * n)) * Hs j (x + (b j : ZMod n₀) * n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun n _ =>
          hpt x n) hn2
    _ = A₂⁻¹ * ∑ j ∈ V, (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀,
          (∏ k ∈ V, Hs k (x + (b k : ZMod n₀) * n)) * Hs j (x + (b j : ZMod n₀) * n) := by
        have hswap : ∀ g : Fin m → ZMod n₀ → ZMod n₀ → ℝ, ∑ x : ZMod n₀, ∑ n : ZMod n₀,
            ∑ k ∈ V, g k x n = ∑ k ∈ V, ∑ x : ZMod n₀, ∑ n : ZMod n₀, g k x n := by
          intro g
          calc _ = ∑ x : ZMod n₀, ∑ k ∈ V, ∑ n : ZMod n₀, g k x n :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        have hgen : ∀ f : Fin m → ZMod n₀ → ZMod n₀ → ℝ,
            (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, A₂⁻¹ * ∑ j ∈ V, f j x n =
              A₂⁻¹ * ∑ j ∈ V, (n₀ : ℝ)⁻¹ ^ 2 * ∑ x : ZMod n₀, ∑ n : ZMod n₀, f j x n := by
          intro f
          simp only [← Finset.mul_sum]
          rw [hswap f]
          ring
        exact hgen (fun j x n => (∏ k ∈ V, Hs k (x + (b k : ZMod n₀) * n)) *
          Hs j (x + (b j : ZMod n₀) * n))
    _ ≤ A₂⁻¹ * ∑ _j ∈ V, A₁ ^ (V.card + 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum havg) (by positivity)
    _ ≤ V.card * (1 + A₁) ^ (m + 1) / A₂ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : V.card ≤ m := by simpa using Finset.card_le_univ V
        have h1 : A₁ ^ (V.card + 1) ≤ (1 + A₁) ^ (m + 1) :=
          (pow_le_pow_right₀ hA₁ (by omega)).trans
            (pow_le_pow_left₀ (by linarith) (by linarith) _)
        calc A₂⁻¹ * ((V.card : ℝ) * A₁ ^ (V.card + 1))
            ≤ A₂⁻¹ * ((V.card : ℝ) * (1 + A₁) ^ (m + 1)) := by gcongr
          _ = _ := by ring

end MultilinearJumps

end
