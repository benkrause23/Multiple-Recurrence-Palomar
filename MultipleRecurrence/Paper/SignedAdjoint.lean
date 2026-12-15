module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Basic.ENNReal.Basic
public import MultipleRecurrence.Paper.Basic

/-! # The signed adjoint (Section 3 of the source, display `dualdef`)
The explicit signed adjoint `D`, the characterizing identity, uniqueness, and the bound
`|D| ≤ C₀`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

variable {m : ℕ}

/-- The signed adjoint of source display (dualdef), in explicit form. -/
noncomputable def signedAdjoint (b : Fin m → ℤ) (i : Fin m) (I E : Finset ℤ) (N : ℤ → ℕ)
    (χ : ℤ → ℝ) (u : Fin m → ℤ → ℝ) (y : ℤ) : ℝ :=
  ((I.card : ℝ) / E.card) * ∑ x ∈ E, χ x / N x *
    ∑ n ∈ Finset.Icc 1 (N x), (if y = x + b i * n then (1 : ℝ) else 0) *
      ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)

namespace SignedAdjoint

private lemma mem_of_admissible (b : Fin m → ℤ) (i : Fin m) {C₀ : ℝ} {lo hi : ℤ} {x : ℤ}
    {N : ℕ} (h : Paper.Admissible b C₀ (Finset.Icc lo hi) x N) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 N) : x + b i * n ∈ Finset.Icc lo hi := by
  obtain ⟨-, hx, hxN, -⟩ := h
  have hxN := hxN i
  rw [Finset.mem_Icc] at hx hxN ⊢
  rw [Finset.mem_Icc] at hn
  have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hn.1
  have h2 : (n : ℤ) ≤ N := by exact_mod_cast hn.2
  rcases le_total 0 (b i) with hb | hb
  · constructor <;> nlinarith
  · constructor <;> nlinarith

private lemma prod_update (b : Fin m → ℤ) (i : Fin m) (u : Fin m → ℤ → ℝ) (a : ℤ → ℝ)
    (x : ℤ) (n : ℕ) :
    ∏ j, Function.update u i a j (x + b j * n) =
      a (x + b i * n) * ∏ j ∈ Finset.univ.erase i, u j (x + b j * n) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end SignedAdjoint

theorem signedAdjoint_spec (b : Fin m → ℤ) (i : Fin m) {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ}
    (hE : E.Nonempty) (hEI : E ⊆ Finset.Icc lo hi) (N : ℤ → ℕ)
    (hN : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x))
    (χ : ℤ → ℝ) (u : Fin m → ℤ → ℝ) (a : ℤ → ℝ) :
    ((Finset.Icc lo hi).card : ℝ)⁻¹ * ∑ y ∈ Finset.Icc lo hi,
        a y * signedAdjoint b i (Finset.Icc lo hi) E N χ u y =
      (E.card : ℝ)⁻¹ * ∑ x ∈ E, χ x * Paper.intAverage b (Function.update u i a) (N x) x := by
  have hc : ((Finset.Icc lo hi).card : ℝ) ≠ 0 := by
    have : (Finset.Icc lo hi).Nonempty := hE.mono hEI
    exact_mod_cast this.card_pos.ne'
  have he : (E.card : ℝ) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
  have key : ∀ x ∈ E, ∑ y ∈ Finset.Icc lo hi, a y * (χ x / N x *
      ∑ n ∈ Finset.Icc 1 (N x), (if y = x + b i * n then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)) =
      χ x * Paper.intAverage b (Function.update u i a) (N x) x := by
    intro x hx
    have h1 : ∀ y, a y * (χ x / N x *
      ∑ n ∈ Finset.Icc 1 (N x), (if y = x + b i * n then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)) =
        χ x / N x * ∑ n ∈ Finset.Icc 1 (N x), a y * ((if y = x + b i * n then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)) := by
      intro y
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∀ n ∈ Finset.Icc 1 (N x), ∑ y ∈ Finset.Icc lo hi,
        a y * ((if y = x + b i * n then (1 : ℝ) else 0) *
          ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)) =
        a (x + b i * n) * ∏ j ∈ Finset.univ.erase i, u j (x + b j * n) := by
      intro n hn
      have hm := SignedAdjoint.mem_of_admissible b i (hN x hx) hn
      have : ∀ y, a y * ((if y = x + b i * n then (1 : ℝ) else 0) *
          ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)) =
          if y = x + b i * n then a (x + b i * n) *
            ∏ j ∈ Finset.univ.erase i, u j (x + b j * n) else 0 := by
        intro y
        split_ifs with h
        · rw [h]; ring
        · simp
      simp_rw [this]
      rw [Finset.sum_ite_eq' (Finset.Icc lo hi) (x + b i * n)]
      simp [hm]
    rw [Finset.sum_congr rfl h2]
    unfold Paper.intAverage
    simp_rw [SignedAdjoint.prod_update]
    ring
  unfold signedAdjoint
  have : ∑ y ∈ Finset.Icc lo hi, a y * (((Finset.Icc lo hi).card : ℝ) / E.card *
      ∑ x ∈ E, χ x / N x *
    ∑ n ∈ Finset.Icc 1 (N x), (if y = x + b i * n then (1 : ℝ) else 0) *
      ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)) =
      ((Finset.Icc lo hi).card : ℝ) / E.card * ∑ x ∈ E, χ x *
        Paper.intAverage b (Function.update u i a) (N x) x := by
    have h3 : ∀ y ∈ Finset.Icc lo hi, a y * (((Finset.Icc lo hi).card : ℝ) / E.card *
        ∑ x ∈ E, χ x / N x *
          ∑ n ∈ Finset.Icc 1 (N x), (if y = x + b i * n then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)) =
        ((Finset.Icc lo hi).card : ℝ) / E.card * ∑ x ∈ E, a y * (χ x / N x *
          ∑ n ∈ Finset.Icc 1 (N x), (if y = x + b i * n then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)) := by
      intro y _
      rw [mul_left_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl key
  rw [this]
  field_simp

theorem signedAdjoint_unique (b : Fin m → ℤ) (i : Fin m) {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ}
    (hE : E.Nonempty) (hEI : E ⊆ Finset.Icc lo hi) (N : ℤ → ℕ)
    (hN : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x))
    (χ : ℤ → ℝ) (u : Fin m → ℤ → ℝ) (D : ℤ → ℝ)
    (hD : ∀ a : ℤ → ℝ, ((Finset.Icc lo hi).card : ℝ)⁻¹ * ∑ y ∈ Finset.Icc lo hi, a y * D y =
      (E.card : ℝ)⁻¹ * ∑ x ∈ E, χ x * Paper.intAverage b (Function.update u i a) (N x) x) :
    ∀ y ∈ Finset.Icc lo hi, D y = signedAdjoint b i (Finset.Icc lo hi) E N χ u y := by
  intro y hy
  have hc : ((Finset.Icc lo hi).card : ℝ) ≠ 0 := by
    have : (Finset.Icc lo hi).Nonempty := hE.mono hEI
    exact_mod_cast this.card_pos.ne'
  set a : ℤ → ℝ := fun z => if y = z then 1 else 0 with ha
  have h1 := hD a
  have h2 := signedAdjoint_spec b i hE hEI N hN χ u a
  rw [← h2] at h1
  have e1 : ∀ f : ℤ → ℝ, ∑ z ∈ Finset.Icc lo hi, a z * f z = f y := by
    intro f
    simp_rw [ha, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.Icc lo hi) y]
    simp [hy]
  rw [e1, e1] at h1
  exact mul_left_cancel₀ (inv_ne_zero hc) h1

theorem abs_signedAdjoint_le (b : Fin m → ℤ) (i : Fin m) (hbi : b i ≠ 0) {C₀ : ℝ} {lo hi : ℤ}
    {E : Finset ℤ} (hE : E.Nonempty) (hEI : E ⊆ Finset.Icc lo hi) (N : ℤ → ℕ)
    (hN : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x))
    (χ : ℤ → ℝ) (hχ : ∀ x ∈ E, |χ x| ≤ 1) (u : Fin m → ℤ → ℝ)
    (hu : ∀ j, j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1) (y : ℤ) :
    |signedAdjoint b i (Finset.Icc lo hi) E N χ u y| ≤ C₀ := by
  have hcpos : (0 : ℝ) < ((Finset.Icc lo hi).card : ℝ) := by
    have : (Finset.Icc lo hi).Nonempty := hE.mono hEI
    exact_mod_cast this.card_pos
  have hepos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  -- per-x bound
  have hx : ∀ x ∈ E, |χ x / N x *
      ∑ n ∈ Finset.Icc 1 (N x), (if y = x + b i * n then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)| ≤
        C₀ / ((Finset.Icc lo hi).card : ℝ) := by
    intro x hxE
    obtain ⟨hNpos, -, -, hcard⟩ := hN x hxE
    have hNr : (0 : ℝ) < N x := by exact_mod_cast hNpos
    have hsum : |∑ n ∈ Finset.Icc 1 (N x), (if y = x + b i * n then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)| ≤ 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ n ∈ Finset.Icc 1 (N x), |(if y = x + b i * n then (1 : ℝ) else 0) *
          ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)| ≤
          if y = x + b i * n then (1 : ℝ) else 0 := by
        intro n hn
        rw [abs_mul]
        split_ifs with h
        · rw [abs_one, one_mul, Finset.abs_prod]
          refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
          exact hu j (Finset.ne_of_mem_erase hj) _
            (SignedAdjoint.mem_of_admissible b j (hN x hxE) hn)
        · simp
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_boole]
      have : (Finset.filter (fun n : ℕ => y = x + b i * (n : ℤ))
          (Finset.Icc 1 (N x))).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun n1 h1 n2 h2 => ?_
        rw [Finset.mem_filter] at h1 h2
        have : b i * (n1 : ℤ) = b i * n2 := by linarith [h1.2, h2.2]
        have h3 := mul_left_cancel₀ hbi this
        exact_mod_cast h3
      exact_mod_cast this
    rw [abs_mul, abs_div, abs_of_pos hNr]
    have hχx := hχ x hxE
    have hfrac : 1 / (N x : ℝ) ≤ C₀ / ((Finset.Icc lo hi).card : ℝ) := by
      rw [div_le_div_iff₀ hNr hcpos]; linarith
    calc |χ x| / (N x : ℝ) * |∑ n ∈ Finset.Icc 1 (N x), _| ≤ 1 / N x * 1 := by
          gcongr
      _ ≤ _ := by rw [mul_one]; exact hfrac
  unfold signedAdjoint
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < ((Finset.Icc lo hi).card : ℝ) / E.card)]
  have hs := (Finset.abs_sum_le_sum_abs _ E).trans (Finset.sum_le_sum hx)
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  calc _ ≤ ((Finset.Icc lo hi).card : ℝ) / E.card *
        (E.card * (C₀ / ((Finset.Icc lo hi).card : ℝ))) := by gcongr
    _ = C₀ := by field_simp

end MultilinearJumps

end
