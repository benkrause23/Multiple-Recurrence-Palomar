module

public import MultipleRecurrence.Paper.OneIncModelHolder
public import MultipleRecurrence.Paper.Reads
public import MultipleRecurrence.Paper.Basic

/-! # Lemma 4.1, Step 3: the model estimate
Display (model) of the source: telescope the product from the model `g^A` to the approximating
sums `W^A` in order, apply Hölder with the exponents `1/u + 2m/r ≤ 1` and the lemma `reads` to each
factor. This gives the weighted sum of the errors in terms of the `ν`-norms of `W - g` and of the
majorants `H`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

theorem telescope_pt (G W H Bd : Fin m → ℝ) (hG : ∀ j, |G j| ≤ Bd j) (hW : ∀ j, |W j| ≤ H j) :
    |∏ j, G j - ∏ j, W j| ≤ ∑ i, (∏ j ∈ Finset.univ.filter (· < i), H j) * |W i - G i| *
      ∏ j ∈ Finset.univ.filter (i < ·), Bd j := by
  have h := Finset.prod_add_ordered (Finset.univ : Finset (Fin m)) G (fun i => W i - G i)
  simp only [add_sub_cancel] at h
  rw [abs_sub_comm, h, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul]
  have hH0 : ∀ j, 0 ≤ H j := fun j => (abs_nonneg _).trans (hW j)
  have hB0 : ∀ j, 0 ≤ Bd j := fun j => (abs_nonneg _).trans (hG j)
  have h1 : |∏ j ∈ Finset.univ.filter (· < i), W j| ≤ ∏ j ∈ Finset.univ.filter (· < i), H j := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hW j
  have h2 : |∏ j ∈ Finset.univ.filter (i < ·), G j| ≤ ∏ j ∈ Finset.univ.filter (i < ·), Bd j := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hG j
  calc |W i - G i| * |∏ j ∈ Finset.univ.filter (· < i), W j| *
        |∏ j ∈ Finset.univ.filter (i < ·), G j|
      ≤ |W i - G i| * (∏ j ∈ Finset.univ.filter (· < i), H j) *
        ∏ j ∈ Finset.univ.filter (i < ·), Bd j := by
        have hp1 : 0 ≤ ∏ j ∈ Finset.univ.filter (· < i), H j :=
          Finset.prod_nonneg fun j _ => hH0 j
        have hp2 : 0 ≤ ∏ j ∈ Finset.univ.filter (i < ·), Bd j :=
          Finset.prod_nonneg fun j _ => hB0 j
        have := mul_le_mul h1 h2 (abs_nonneg _) hp1
        calc _ = |W i - G i| * (|∏ j ∈ Finset.univ.filter (· < i), W j| *
              |∏ j ∈ Finset.univ.filter (i < ·), G j|) := by ring
          _ ≤ |W i - G i| * ((∏ j ∈ Finset.univ.filter (· < i), H j) *
              ∏ j ∈ Finset.univ.filter (i < ·), Bd j) := by gcongr
          _ = _ := by ring
    _ = _ := by ring

open Classical in
/-- The model estimate, in terms of the `ν`-norms of the error and of the majorants. -/
theorem model_core (b : Fin m → ℤ) {P : Finset ℤ} (hP : Paper.IsDyadicRoot P)
    {ι : Type} [Fintype ι] (x : ι → ℤ) (hx : ∀ a, x a ∈ P) (wt : ι → ℝ) (hwt : ∀ a, 0 < wt a)
    (hsite : ∀ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a => x a = y), wt a ≤ 1)
    (A : ι → Finset ℤ) (hA : ∀ a, Paper.IsDyadicIn P (A a) ∧ x a ∈ A a)
    (L : ι → ℕ) (hL : ∀ a, 0 < L a)
    (hpts : ∀ a, ∀ n ∈ Finset.Icc 1 (L a), ∀ j, x a + b j * n ∈ A a)
    (G Wf Hf : Finset ℤ → Fin m → ℤ → ℝ) (Bd : Fin m → ℝ)
    (hG : ∀ a j, ∀ y ∈ A a, |G (A a) j y| ≤ Bd j) (hBd : ∀ j, 0 ≤ Bd j)
    (hWH : ∀ B j y, |Wf B j y| ≤ Hf B j y)
    {w u r : ℝ} (hu : 1 ≤ u) (huw : u < w) (hr : 2 ≤ r)
    (hhol : u⁻¹ + (m : ℝ) * (r / 2)⁻¹ ≤ 1) :
    ∑ a, wt a * |Paper.intAverage b (G (A a)) (L a) (x a) -
        Paper.intAverage b (Wf (A a)) (L a) (x a)| ≤
      P.card * ∑ i : Fin m, ((∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
        (readsConst (Paper.bStar b) w u *
          (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Wf B i y - G B i y| ^ w) ^
            (1 / w)) *
        ∏ j ∈ Finset.univ.filter (· < i), (readsConst (Paper.bStar b) r (r / 2) *
          (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Hf B j y| ^ r) ^ (1 / r))) := by
  have hPpos : (0 : ℝ) < P.card := by
    obtain ⟨s0, K, hPe⟩ := hP
    have h1 : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    rw [hPe]
    exact_mod_cast Finset.card_pos.2 ⟨s0, Finset.mem_Icc.2 ⟨le_rfl, by push_cast; linarith⟩⟩
  have hH0 : ∀ B j y, 0 ≤ Hf B j y := fun B j y => (abs_nonneg _).trans (hWH B j y)
  have hr0 : 0 < r := by linarith
  have hq1 : 1 ≤ r / 2 := by linarith
  have hqr : r / 2 < r := by linarith
  -- the weights
  set μ : (Σ _ : ι, ℕ) → ℝ := fun k => wt k.1 / (P.card * L k.1) with hμ
  set T : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma (fun a => Finset.Icc 1 (L a)) with hT
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => div_nonneg (hwt k.1).le (by positivity)
  have hμ1 : ∑ k ∈ T, μ k ≤ 1 := by
    rw [hT, Finset.sum_sigma]
    have h1 : ∀ a : ι, ∑ n ∈ Finset.Icc 1 (L a), μ ⟨a, n⟩ = wt a / P.card := by
      intro a
      simp only [hμ, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      have : (0 : ℝ) < L a := by exact_mod_cast hL a
      field_simp
    simp only [h1]
    rw [← Finset.sum_div, div_le_one hPpos]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := P) (g := x)
      (fun a _ => hx a)]
    calc ∑ y ∈ P, ∑ a ∈ Finset.univ.filter (fun a => x a = y), wt a ≤ ∑ y ∈ P, 1 :=
          Finset.sum_le_sum fun y hy => hsite y hy
      _ = P.card := by simp
  -- pointwise
  have hpt : ∀ a : ι, ∀ n ∈ Finset.Icc 1 (L a),
      |∏ j, G (A a) j (x a + b j * n) - ∏ j, Wf (A a) j (x a + b j * n)| ≤
        ∑ i, (∏ j ∈ Finset.univ.filter (· < i), Hf (A a) j (x a + b j * n)) *
          |Wf (A a) i (x a + b i * n) - G (A a) i (x a + b i * n)| *
          ∏ j ∈ Finset.univ.filter (i < ·), Bd j := fun a n hn =>
    telescope_pt (fun j => G (A a) j (x a + b j * n)) (fun j => Wf (A a) j (x a + b j * n))
      (fun j => Hf (A a) j (x a + b j * n)) Bd (fun j => hG a j _ (hpts a n hn j))
      (fun j => hWH _ _ _)
  -- sum over entries
  have hstep1 : ∀ a : ι, wt a * |Paper.intAverage b (G (A a)) (L a) (x a) -
        Paper.intAverage b (Wf (A a)) (L a) (x a)| ≤
      ∑ i, ∑ n ∈ Finset.Icc 1 (L a), P.card * μ ⟨a, n⟩ *
        ((∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
          (|Wf (A a) i (x a + b i * n) - G (A a) i (x a + b i * n)| *
            ∏ j ∈ Finset.univ.filter (· < i), Hf (A a) j (x a + b j * n))) := by
    intro a
    have hLa : (0 : ℝ) < L a := by exact_mod_cast hL a
    have h1 : |Paper.intAverage b (G (A a)) (L a) (x a) -
        Paper.intAverage b (Wf (A a)) (L a) (x a)| ≤
        (L a : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (L a), ∑ i,
          (∏ j ∈ Finset.univ.filter (· < i), Hf (A a) j (x a + b j * n)) *
          |Wf (A a) i (x a + b i * n) - G (A a) i (x a + b i * n)| *
          ∏ j ∈ Finset.univ.filter (i < ·), Bd j := by
      unfold Paper.intAverage
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hLa.le), ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun n hn => hpt a n hn)) (inv_nonneg.2 hLa.le)
    calc wt a * |Paper.intAverage b (G (A a)) (L a) (x a) -
          Paper.intAverage b (Wf (A a)) (L a) (x a)|
        ≤ wt a * ((L a : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (L a), ∑ i,
          (∏ j ∈ Finset.univ.filter (· < i), Hf (A a) j (x a + b j * n)) *
          |Wf (A a) i (x a + b i * n) - G (A a) i (x a + b i * n)| *
          ∏ j ∈ Finset.univ.filter (i < ·), Bd j) :=
          mul_le_mul_of_nonneg_left h1 (hwt a).le
      _ = ∑ i, ∑ n ∈ Finset.Icc 1 (L a), P.card * μ ⟨a, n⟩ *
        ((∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
          (|Wf (A a) i (x a + b i * n) - G (A a) i (x a + b i * n)| *
            ∏ j ∈ Finset.univ.filter (· < i), Hf (A a) j (x a + b j * n))) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm (s := Finset.Icc 1 (L a))]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
          simp only [hμ]
          field_simp
  -- the sums over the index set `T`
  set E : Fin m → (Σ _ : ι, ℕ) → ℝ := fun i k =>
    |Wf (A k.1) i (x k.1 + b i * k.2) - G (A k.1) i (x k.1 + b i * k.2)| with hE
  set Hk : Fin m → (Σ _ : ι, ℕ) → ℝ := fun j k => Hf (A k.1) j (x k.1 + b j * k.2) with hHk
  have hE0 : ∀ i k, 0 ≤ E i k := fun i k => abs_nonneg _
  have hHk0 : ∀ j k, 0 ≤ Hk j k := fun j k => hH0 _ _ _
  have hBp : ∀ i : Fin m, 0 ≤ ∏ j ∈ Finset.univ.filter (i < ·), Bd j := fun i =>
    Finset.prod_nonneg fun j _ => hBd j
  -- Hölder and `reads`
  have hreadsE : ∀ i : Fin m, (∑ k ∈ T, μ k * E i k ^ u) ^ u⁻¹ ≤
      readsConst (Paper.bStar b) w u *
        (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Wf B i y - G B i y| ^ w) ^
          (1 / w) := by
    intro i
    have h := reads_estimate b i P hP x hx wt hwt hsite A hA
      (fun B y => Wf B i y - G B i y) L hL (s := w) (t := u) hu huw
    rw [one_div] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [hT, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n hn => ?_
    simp only [hpts a n hn i, ↓reduceIte]
    rfl
  have hreadsH : ∀ j : Fin m, (∑ k ∈ T, μ k * Hk j k ^ (r / 2)) ^ (r / 2)⁻¹ ≤
      readsConst (Paper.bStar b) r (r / 2) *
        (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Hf B j y| ^ r) ^ (1 / r) := by
    intro j
    have h := reads_estimate b j P hP x hx wt hwt hsite A hA (fun B y => Hf B j y) L hL
      (s := r) (t := r / 2) hq1 hqr
    rw [one_div (r / 2)] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [hT, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n hn => ?_
    simp only [hpts a n hn j, ↓reduceIte, abs_of_nonneg (hH0 _ _ _)]
    rfl
  have hhold : ∀ i : Fin m, ∑ k ∈ T, μ k * (E i k * ∏ j ∈ Finset.univ.filter (· < i), Hk j k) ≤
      (∑ k ∈ T, μ k * E i k ^ u) ^ u⁻¹ *
        ∏ j ∈ Finset.univ.filter (· < i), (∑ k ∈ T, μ k * Hk j k ^ (r / 2)) ^ (r / 2)⁻¹ := by
    intro i
    refine holder_two T μ hμ0 hμ1 (E i) (hE0 i) _ Hk hHk0 hu hq1 ?_
    have hc : ((Finset.univ.filter (· < i)).card : ℝ) ≤ m := by
      have : (Finset.univ.filter (· < i)).card ≤ m := by
        calc (Finset.univ.filter (· < i)).card ≤ (Finset.univ : Finset (Fin m)).card :=
              Finset.card_filter_le _ _
          _ = m := by simp
      exact_mod_cast this
    have hq0 : 0 ≤ (r / 2)⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith
  calc ∑ a, wt a * |Paper.intAverage b (G (A a)) (L a) (x a) -
        Paper.intAverage b (Wf (A a)) (L a) (x a)|
      ≤ ∑ a, ∑ i, ∑ n ∈ Finset.Icc 1 (L a), P.card * μ ⟨a, n⟩ *
        ((∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
          (|Wf (A a) i (x a + b i * n) - G (A a) i (x a + b i * n)| *
            ∏ j ∈ Finset.univ.filter (· < i), Hf (A a) j (x a + b j * n))) :=
        Finset.sum_le_sum fun a _ => hstep1 a
    _ = ∑ i, ∑ k ∈ T, P.card * μ k *
        ((∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
          (E i k * ∏ j ∈ Finset.univ.filter (· < i), Hk j k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hT, Finset.sum_sigma]
    _ = P.card * ∑ i, (∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
        ∑ k ∈ T, μ k * (E i k * ∏ j ∈ Finset.univ.filter (· < i), Hk j k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ P.card * ∑ i, (∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
        ((∑ k ∈ T, μ k * E i k ^ u) ^ u⁻¹ *
          ∏ j ∈ Finset.univ.filter (· < i), (∑ k ∈ T, μ k * Hk j k ^ (r / 2)) ^ (r / 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hPpos.le
        exact mul_le_mul_of_nonneg_left (hhold i) (hBp i)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hPpos.le
        have hrc : 0 ≤ ∑ k ∈ T, μ k * E i k ^ u := Finset.sum_nonneg fun k _ =>
          mul_nonneg (hμ0 k) (Real.rpow_nonneg (hE0 i k) _)
        have hprod : ∏ j ∈ Finset.univ.filter (· < i), (∑ k ∈ T, μ k * Hk j k ^ (r / 2)) ^
            (r / 2)⁻¹ ≤ ∏ j ∈ Finset.univ.filter (· < i), (readsConst (Paper.bStar b) r (r / 2) *
              (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Hf B j y| ^ r) ^
                (1 / r)) :=
          Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (Finset.sum_nonneg fun k _ =>
            mul_nonneg (hμ0 k) (Real.rpow_nonneg (hHk0 j k) _)) _) fun j _ => hreadsH j
        calc (∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
            ((∑ k ∈ T, μ k * E i k ^ u) ^ u⁻¹ *
              ∏ j ∈ Finset.univ.filter (· < i), (∑ k ∈ T, μ k * Hk j k ^ (r / 2)) ^ (r / 2)⁻¹)
            ≤ (∏ j ∈ Finset.univ.filter (i < ·), Bd j) *
            ((readsConst (Paper.bStar b) w u *
              (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Wf B i y - G B i y| ^ w) ^
                (1 / w)) *
              ∏ j ∈ Finset.univ.filter (· < i), (readsConst (Paper.bStar b) r (r / 2) *
                (∑ B ∈ Finset.univ.image A, ∑ y ∈ B, (P.card : ℝ)⁻¹ * |Hf B j y| ^ r) ^
                  (1 / r))) := by
              refine mul_le_mul_of_nonneg_left ?_ (hBp i)
              exact mul_le_mul (hreadsE i) hprod
                (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (Finset.sum_nonneg fun k _ =>
                  mul_nonneg (hμ0 k) (Real.rpow_nonneg (hHk0 j k) _)) _)
                (le_trans (Real.rpow_nonneg hrc _) (hreadsE i))
          _ = _ := by ring

end OneIncModel

end MultilinearJumps

end
