module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.MarksStatements
public import MultipleRecurrence.Analysis.PropagationTheorem

/-! # Lemma `twomarks`: the mesh reduction

Paper `sources/Multilinear_Jumps_Standalone.tex`, proof of Lemma `twomarks` (lines 877-902):
rounding
the lengths of a mean of a one-bounded sequence onto a mesh costs little, and a large mean of the
oscillation over `A⁺` yields a fixed triple `(c, U, W)` with a large mean square (a record of
Property N4). -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace TwoMarksProof


theorem avg_diff_le (G : ℕ → ℝ) (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) {N N' : ℕ}
    (hN : 1 ≤ N) (hNN : N ≤ N') :
    |(N' : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N', G n - (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, G n| ≤
      2 * ((N' : ℝ) - N) / N := by
  have hU : Finset.Icc 1 N' = Finset.Icc 1 N ∪ Finset.Ioc N N' :=
    by ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hD : Disjoint (Finset.Icc 1 N) (Finset.Ioc N N') := by
    rw [Finset.disjoint_left]; intro x hx hy; simp at hx hy; omega
  have hA : ∑ n ∈ Finset.Icc 1 N', G n =
      ∑ n ∈ Finset.Icc 1 N, G n + ∑ n ∈ Finset.Ioc N N', G n := by
    rw [hU, Finset.sum_union hD]
  set A := ∑ n ∈ Finset.Icc 1 N, G n with hAdef
  set B := ∑ n ∈ Finset.Ioc N N', G n with hBdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun n _ => h0 n
  have hA1 : A ≤ N := by
    calc A ≤ ∑ n ∈ Finset.Icc 1 N, (1:ℝ) := Finset.sum_le_sum fun n _ => h1 n
      _ = N := by simp
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun n _ => h0 n
  have hB1 : B ≤ (N' : ℝ) - N := by
    calc B ≤ ∑ n ∈ Finset.Ioc N N', (1:ℝ) := Finset.sum_le_sum fun n _ => h1 n
      _ = (N' : ℝ) - N := by simp [Nat.cast_sub hNN]
  rw [hA]
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNN' : (N : ℝ) ≤ N' := by exact_mod_cast hNN
  have hN0 : (0:ℝ) < N := by linarith
  have hN'0 : (0:ℝ) < N' := by linarith
  have key : (N' : ℝ)⁻¹ * (A + B) - (N : ℝ)⁻¹ * A =
      (N' : ℝ)⁻¹ * B - A * ((N' - N) / (N * N')) := by
    field_simp
    ring
  rw [key, abs_le]
  have e1 : (N' : ℝ)⁻¹ * B ≤ ((N' : ℝ) - N) / N := by
    rw [inv_mul_eq_div, div_le_div_iff₀ hN'0 hN0]
    nlinarith
  have e2 : A * (((N' : ℝ) - N) / (N * N')) ≤ ((N' : ℝ) - N) / N := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hN0]
    have : 0 ≤ (N' : ℝ) - N := by linarith
    nlinarith [mul_nonneg this hN0.le, mul_nonneg this hN'0.le]
  have e3 : 0 ≤ (N' : ℝ)⁻¹ * B := by positivity
  have e4 : 0 ≤ A * (((N' : ℝ) - N) / (N * N')) := by
    have : 0 ≤ (N' : ℝ) - N := by linarith
    positivity
  constructor <;> nlinarith [e1, e2, e3, e4,
    show 2 * ((N' : ℝ) - N) / N = ((N' : ℝ) - N) / N + ((N' : ℝ) - N) / N by ring]



theorem exists_mesh (H k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : Finset ℕ, T ⊆ scaleSet H k ∧ (T.card : ℝ) ≤ 41 / ε ∧
      ∀ U ∈ scaleSet H k, ∃ U' ∈ T, U' ≤ U ∧ 2 * ((U : ℝ) - U') / (2 ^ k : ℝ) ≤ ε / 10 := by
  set x : ℝ := ε * 2 ^ k / 20 with hx
  set st : ℕ := max 1 ⌊x⌋₊ with hst
  have hst1 : 1 ≤ st := le_max_left _ _
  have hstpos : 0 < st := hst1
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hx0 : 0 ≤ x := by positivity
  -- the dichotomy
  have hcase : ((st : ℝ) ≤ x ∧ x / 2 ≤ st) ∨ (st = 1 ∧ x < 1) := by
    by_cases h : 1 ≤ ⌊x⌋₊
    · left
      have hs : st = ⌊x⌋₊ := max_eq_right h
      rw [hs]
      refine ⟨Nat.floor_le hx0, ?_⟩
      have h1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
      linarith
    · right
      have h0 : ⌊x⌋₊ = 0 := by omega
      refine ⟨by rw [hst, h0]; rfl, ?_⟩
      exact (Nat.floor_eq_zero).1 h0
  refine ⟨(scaleSet H k).filter (fun U => st ∣ U - 2 ^ k), Finset.filter_subset _ _, ?_, ?_⟩
  · have hsub : (scaleSet H k).filter (fun U => st ∣ U - 2 ^ k) ⊆
        (Finset.range (2 ^ k / st + 1)).image (fun j => 2 ^ k + st * j) := by
      intro U hU
      simp only [Finset.mem_filter, scaleSet, Finset.mem_Icc] at hU
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, j, hj⟩ := hU
      simp only [Finset.mem_image, Finset.mem_range]
      have h22 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      refine ⟨j, ?_, by omega⟩
      have : st * j ≤ 2 ^ k := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hstpos).2 (by linarith [mul_comm st j]))
    have hc : ((scaleSet H k).filter (fun U => st ∣ U - 2 ^ k)).card ≤ 2 ^ k / st + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hcR : (((scaleSet H k).filter (fun U => st ∣ U - 2 ^ k)).card : ℝ) ≤
        ((2 ^ k / st : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    have hdiv : ((2 ^ k / st : ℕ) : ℝ) ≤ 40 / ε := by
      have hd : ((2 ^ k / st : ℕ) : ℝ) ≤ (2 ^ k : ℝ) / st := by
        have := Nat.cast_div_le (α := ℝ) (m := 2 ^ k) (n := st)
        simpa using this
      refine hd.trans ?_
      rcases hcase with ⟨_, h2⟩ | ⟨h1, h2⟩
      · have hxpos : 0 < x := by positivity
        rw [div_le_div_iff₀ (by linarith) hε]
        have : (2 : ℝ) ^ k * ε = 20 * x := by rw [hx]; ring
        nlinarith
      · rw [h1]
        have : ε * 2 ^ k < 20 := by rw [hx] at h2; linarith
        rw [Nat.cast_one, div_one, le_div_iff₀ hε]
        nlinarith
    have : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    calc _ ≤ ((2 ^ k / st : ℕ) : ℝ) + 1 := hcR
      _ ≤ 40 / ε + 1 / ε := by linarith
      _ = 41 / ε := by ring
  · intro U hU
    have hU' := hU
    simp only [scaleSet, Finset.mem_filter, Finset.mem_Icc] at hU'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hU'
    refine ⟨2 ^ k + st * ((U - 2 ^ k) / st), ?_, ?_, ?_⟩
    · simp only [scaleSet, Finset.mem_filter, Finset.mem_Icc]
      have : st * ((U - 2 ^ k) / st) ≤ U - 2 ^ k := Nat.mul_div_le _ _
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
      exact ⟨(U - 2 ^ k) / st, by omega⟩
    · have : st * ((U - 2 ^ k) / st) ≤ U - 2 ^ k := Nat.mul_div_le _ _
      omega
    · have hmod : U - (2 ^ k + st * ((U - 2 ^ k) / st)) = (U - 2 ^ k) % st := by
        have := Nat.div_add_mod (U - 2 ^ k) st
        omega
      have hle : 2 ^ k + st * ((U - 2 ^ k) / st) ≤ U := by
        have : st * ((U - 2 ^ k) / st) ≤ U - 2 ^ k := Nat.mul_div_le _ _
        omega
      have hcast : (U : ℝ) - ((2 ^ k + st * ((U - 2 ^ k) / st) : ℕ) : ℝ) =
          (((U - 2 ^ k) % st : ℕ) : ℝ) := by
        rw [← hmod, Nat.cast_sub hle]
      rw [hcast]
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt : (((U - 2 ^ k) % st : ℕ) : ℝ) ≤ st := by
          exact_mod_cast (Nat.mod_lt _ hstpos).le
        rw [div_le_iff₀ hk0]
        have : (2 : ℝ) * st ≤ 2 * x := by linarith
        have hxe : 2 * x = ε / 10 * 2 ^ k := by rw [hx]; ring
        nlinarith
      · rw [h1]
        simp only [Nat.mod_one, Nat.cast_zero, mul_zero, zero_div]
        positivity

variable {m : ℕ} {Ω : Fin m → Type}

theorem labelProduct_round (ψ : (i : Fin m) → Ω i → ℤ → ℝ) (h0 : ∀ i u y, 0 ≤ ψ i u y)
    (h1 : ∀ i u y, ψ i u y ≤ 1) (c : Fin m → ℤ) (τ : LabelTuple Ω) {N N' : ℕ} (hN : 1 ≤ N)
    (hNN : N ≤ N') (y : ℤ) :
    |labelProduct ψ c τ N' y - labelProduct ψ c τ N y| ≤ 2 * ((N' : ℝ) - N) / N := by
  unfold labelProduct
  refine avg_diff_le (fun n => ∏ i, (τ i).elim 1 (fun u => ψ i u (y + c i * (n : ℤ)))) ?_ ?_ hN hNN
  · intro n
    refine Finset.prod_nonneg fun i _ => ?_
    cases τ i with
    | none => simp
    | some u => simpa using h0 i u _
  · intro n
    refine Finset.prod_le_one₀ (fun i _ => ?_) fun i _ => ?_
    · cases τ i with
      | none => simp
      | some u => simpa using h0 i u _
    · cases τ i with
      | none => simp
      | some u => simpa using h1 i u _

theorem scaleOsc_le_mesh (S : Finset (Fin m → ℤ)) (ψ : (i : Fin m) → Ω i → ℤ → ℝ)
    (h0 : ∀ i u y, 0 ≤ ψ i u y) (h1 : ∀ i u y, ψ i u y ≤ 1) (H k : ℕ) (T : Finset ℕ)
    (hT : T ⊆ scaleSet H k) {ε : ℝ} (hε : 0 ≤ ε)
    (hmesh : ∀ U ∈ scaleSet H k, ∃ U' ∈ T, U' ≤ U ∧ 2 * ((U : ℝ) - U') / (2 ^ k : ℝ) ≤ ε / 10)
    (τ : LabelTuple Ω) (y : ℤ) :
    scaleOsc S ψ H τ k y ≤
      Real.sqrt (∑ t ∈ S ×ˢ (T ×ˢ T),
        (labelProduct ψ t.1 τ t.2.1 y - labelProduct ψ t.1 τ t.2.2 y) ^ 2) + ε / 5 := by
  set B := Real.sqrt (∑ t ∈ S ×ˢ (T ×ˢ T),
        (labelProduct ψ t.1 τ t.2.1 y - labelProduct ψ t.1 τ t.2.2 y) ^ 2) + ε / 5 with hB
  have hB0 : 0 ≤ B := by positivity
  unfold scaleOsc
  rw [← Real.coe_toNNReal B hB0]
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun x hx => ?_)
  simp only [Finset.mem_product] at hx
  obtain ⟨hc, hU, hW⟩ := hx
  refine Real.toNNReal_le_toNNReal ?_
  have hround : ∀ U ∈ scaleSet H k, ∃ U' ∈ T, |labelProduct ψ x.1 τ U y -
      labelProduct ψ x.1 τ U' y| ≤ ε / 10 := by
    intro U hU
    obtain ⟨U', hU'T, hle, herr⟩ := hmesh U hU
    refine ⟨U', hU'T, ?_⟩
    have hU'm := hT hU'T
    simp only [scaleSet, Finset.mem_filter, Finset.mem_Icc] at hU'm
    have h2k : 1 ≤ U' := le_trans Nat.one_le_two_pow hU'm.1.1
    refine (labelProduct_round ψ h0 h1 x.1 τ h2k hle y).trans ?_
    refine le_trans ?_ herr
    have hk : (2 : ℝ) ^ k ≤ U' := by exact_mod_cast hU'm.1.1
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    have hd : 0 ≤ (U : ℝ) - U' := by
      have : (U' : ℝ) ≤ U := by exact_mod_cast hle
      linarith
    rw [div_le_div_iff₀ (by linarith) hk0]
    nlinarith [mul_nonneg hd (sub_nonneg.2 hk)]
  obtain ⟨U', hU'T, hU'e⟩ := hround _ hU
  obtain ⟨W', hW'T, hW'e⟩ := hround _ hW
  have hmem : (x.1, (U', W')) ∈ S ×ˢ (T ×ˢ T) := by
    simp only [Finset.mem_product]
    exact ⟨hc, hU'T, hW'T⟩
  have hsq : |labelProduct ψ x.1 τ U' y - labelProduct ψ x.1 τ W' y| ≤
      Real.sqrt (∑ t ∈ S ×ˢ (T ×ˢ T),
        (labelProduct ψ t.1 τ t.2.1 y - labelProduct ψ t.1 τ t.2.2 y) ^ 2) := by
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun t : (Fin m → ℤ) × ℕ × ℕ =>
      (labelProduct ψ t.1 τ t.2.1 y - labelProduct ψ t.1 τ t.2.2 y) ^ 2)
      (fun _ _ => sq_nonneg _) hmem
  have htri : |labelProduct ψ x.1 τ x.2.1 y - labelProduct ψ x.1 τ x.2.2 y| ≤
      |labelProduct ψ x.1 τ U' y - labelProduct ψ x.1 τ W' y| + ε / 10 + ε / 10 := by
    have := abs_sub_abs_le_abs_sub (labelProduct ψ x.1 τ x.2.1 y - labelProduct ψ x.1 τ x.2.2 y)
      (labelProduct ψ x.1 τ U' y - labelProduct ψ x.1 τ W' y)
    have h3 : |(labelProduct ψ x.1 τ x.2.1 y - labelProduct ψ x.1 τ x.2.2 y) -
        (labelProduct ψ x.1 τ U' y - labelProduct ψ x.1 τ W' y)| ≤ ε / 10 + ε / 10 := by
      have : (labelProduct ψ x.1 τ x.2.1 y - labelProduct ψ x.1 τ x.2.2 y) -
        (labelProduct ψ x.1 τ U' y - labelProduct ψ x.1 τ W' y) =
        (labelProduct ψ x.1 τ x.2.1 y - labelProduct ψ x.1 τ U' y) -
        (labelProduct ψ x.1 τ x.2.2 y - labelProduct ψ x.1 τ W' y) := by ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add hU'e hW'e)
    linarith
  linarith


theorem exists_record_of_mean (S : Finset (Fin m → ℤ)) (ψ : (i : Fin m) → Ω i → ℤ → ℝ)
    (h0 : ∀ i u y, 0 ≤ ψ i u y) (h1 : ∀ i u y, ψ i u y ≤ 1) (H k : ℕ) (τ : LabelTuple Ω)
    (a : ℤ) (N : ℕ) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hmean : ε ≤ (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico a (a + N), scaleOsc S ψ H τ k y) :
    ∃ c ∈ S, ∃ U ∈ scaleSet H k, ∃ W ∈ scaleSet H k,
      (16 / (25 * 1681)) * ε ^ 4 / S.card ≤ (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico a (a + N),
        (labelProduct ψ c τ U y - labelProduct ψ c τ W y) ^ 2 := by
  obtain ⟨T, hT, hTc, hmesh⟩ := exists_mesh H k hε hε1
  set P : Finset ((Fin m → ℤ) × ℕ × ℕ) := S ×ˢ (T ×ˢ T) with hP
  set F : ℤ → ℝ := fun y => ∑ t ∈ P,
    (labelProduct ψ t.1 τ t.2.1 y - labelProduct ψ t.1 τ t.2.2 y) ^ 2 with hF
  have hF0 : ∀ y, 0 ≤ F y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hosc : ∀ y, scaleOsc S ψ H τ k y ≤ Real.sqrt (F y) + ε / 5 :=
    fun y => scaleOsc_le_mesh S ψ h0 h1 H k T hT hε.le hmesh τ y
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : (Finset.Ico a (a + N)).card = N := by simp
  have hsum1 : (N : ℝ) * ε ≤ ∑ y ∈ Finset.Ico a (a + N), scaleOsc S ψ H τ k y := by
    have := mul_le_mul_of_nonneg_left hmean hNR.le
    rwa [← mul_assoc, mul_inv_cancel₀ hNR.ne', one_mul] at this
  have hsum2 : (N : ℝ) * (4 * ε / 5) ≤ ∑ y ∈ Finset.Ico a (a + N), Real.sqrt (F y) := by
    have : ∑ y ∈ Finset.Ico a (a + N), scaleOsc S ψ H τ k y ≤
        ∑ y ∈ Finset.Ico a (a + N), (Real.sqrt (F y) + ε / 5) :=
      Finset.sum_le_sum fun y _ => hosc y
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard] at this
    simp only [nsmul_eq_mul] at this
    linarith
  have hsum3 : (N : ℝ) * (16 * ε ^ 2 / 25) ≤ ∑ y ∈ Finset.Ico a (a + N), F y := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico a (a + N))
      (f := fun y => Real.sqrt (F y))
    rw [hcard] at hcs
    have hsq : ∑ y ∈ Finset.Ico a (a + N), Real.sqrt (F y) ^ 2 =
        ∑ y ∈ Finset.Ico a (a + N), F y :=
      Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hF0 y)
    rw [hsq] at hcs
    have h4 : ((N : ℝ) * (4 * ε / 5)) ^ 2 ≤ (∑ y ∈ Finset.Ico a (a + N), Real.sqrt (F y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum2 2
    have h5 : (N : ℝ) * ((N : ℝ) * (16 * ε ^ 2 / 25)) ≤
        (N : ℝ) * ∑ y ∈ Finset.Ico a (a + N), F y := by
      nlinarith
    exact le_of_mul_le_mul_left h5 hNR
  have hswap : ∑ y ∈ Finset.Ico a (a + N), F y = ∑ t ∈ P, ∑ y ∈ Finset.Ico a (a + N),
      (labelProduct ψ t.1 τ t.2.1 y - labelProduct ψ t.1 τ t.2.2 y) ^ 2 := by
    rw [hF]; exact Finset.sum_comm
  have hPne : P.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hswap, hne, Finset.sum_empty] at hsum3
    have : 0 < (N : ℝ) * (16 * ε ^ 2 / 25) := by positivity
    linarith
  set θ : ℝ := (N : ℝ) * (16 * ε ^ 2 / 25) / P.card with hθ
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.2 hPne
  have hle : ∑ t ∈ P, θ ≤ ∑ t ∈ P, ∑ y ∈ Finset.Ico a (a + N),
      (labelProduct ψ t.1 τ t.2.1 y - labelProduct ψ t.1 τ t.2.2 y) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hθ, mul_div_cancel₀ _ hPc.ne', ← hswap]
    exact hsum3
  obtain ⟨t, htP, hteq⟩ := Finset.exists_le_of_sum_le hPne hle
  have htP' := htP
  simp only [hP, Finset.mem_product] at htP'
  refine ⟨t.1, htP'.1, t.2.1, hT htP'.2.1, t.2.2, hT htP'.2.2, ?_⟩
  -- compare constants
  have hPcard : (P.card : ℝ) ≤ S.card * (41 / ε) ^ 2 := by
    rw [hP, Finset.card_product, Finset.card_product]
    push_cast
    have : (T.card : ℝ) * T.card ≤ (41 / ε) * (41 / ε) :=
      mul_le_mul hTc hTc (by positivity) (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hScard : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.2 ⟨t.1, htP'.1⟩
  have hθN : θ / N = (16 * ε ^ 2 / 25) / P.card := by
    rw [hθ]; field_simp
  have h1 : (16 / (25 * 1681)) * ε ^ 4 / S.card = (16 * ε ^ 2 / 25) / (S.card * (41 / ε) ^ 2) := by
    field_simp
    norm_num
  calc (16 / (25 * 1681)) * ε ^ 4 / S.card = (16 * ε ^ 2 / 25) / (S.card * (41 / ε) ^ 2) := h1
    _ ≤ (16 * ε ^ 2 / 25) / P.card :=
        div_le_div_of_nonneg_left (by positivity) hPc hPcard
    _ = θ / N := hθN.symm
    _ ≤ (∑ y ∈ Finset.Ico a (a + N),
        (labelProduct ψ t.1 τ t.2.1 y - labelProduct ψ t.1 τ t.2.2 y) ^ 2) / N :=
        div_le_div_of_nonneg_right hteq hNR.le
    _ = _ := by rw [div_eq_inv_mul]


end TwoMarksProof

end MultilinearJumps

end
