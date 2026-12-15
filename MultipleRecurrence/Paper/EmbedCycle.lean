module

public import Mathlib.Algebra.Field.ZMod
public import MultipleRecurrence.Paper.SignedAdjoint

/-! # Embedding the interval problem in a prime cycle (proof of Proposition `adj`)
The signed adjoint on an interval `[lo, hi]` equals `C₀` times a cyclic average over `ZMod n`
(`n` prime, larger than the interval length and all `|b j|`), with the embedded weights. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

variable {m : ℕ}

namespace EmbedCycle

lemma val_emb {lo hi : ℤ} (n : ℕ) [NeZero n] (hn : hi - lo + 1 < n) {w : ℤ}
    (h1 : lo ≤ w) (h2 : w ≤ hi) :
    (((w - lo : ℤ) : ZMod n)).val = (w - lo).toNat := by
  have h := ZMod.val_intCast (n := n) (w - lo)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

lemma back_emb {lo hi : ℤ} (n : ℕ) [NeZero n] (hn : hi - lo + 1 < n) {w : ℤ}
    (h1 : lo ≤ w) (h2 : w ≤ hi) :
    lo + ((((w - lo : ℤ) : ZMod n)).val : ℤ) = w := by
  rw [val_emb n hn h1 h2]; omega

lemma ne_zero_of_abs_lt (n : ℕ) [Fact n.Prime] {a : ℤ} (ha : a ≠ 0) (h : |a| < n) :
    (a : ZMod n) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact ha (Int.eq_zero_of_abs_lt_dvd h0 h)

lemma mem_of_admissible' (b : Fin m → ℤ) (i : Fin m) {C₀ : ℝ} {lo hi : ℤ} {x : ℤ}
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

lemma ut_arg (n : ℕ) [Fact n.Prime] {lo bi bj x y t : ℤ} (hbi : bi ≠ 0) (hbj : bj ≠ 0)
    (hbi' : |bi| < n) (hbj' : |bj| < n) (hy : y = x + bi * t) :
    (bj : ZMod n) * (bi : ZMod n)⁻¹ *
      (((y - lo : ℤ) : ZMod n) + ((bi : ZMod n) * (bj : ZMod n)⁻¹ - 1) * ((x - lo : ℤ) : ZMod n)) =
      ((x + bj * t - lo : ℤ) : ZMod n) := by
  have h1 := ne_zero_of_abs_lt n hbi hbi'
  have h2 := ne_zero_of_abs_lt n hbj hbj'
  subst hy
  push_cast
  field_simp
  ring

lemma inner_sum (b : Fin m → ℤ) (i : Fin m) (hb0 : ∀ j, b j ≠ 0) {C₀ : ℝ} {lo hi : ℤ}
    (x : ℤ) (Nx : ℕ) (hN : Paper.Admissible b C₀ (Finset.Icc lo hi) x Nx)
    (n : ℕ) [Fact n.Prime] (hn : hi - lo + 1 < n) (hnb : ∀ j, |b j| < n)
    (u : Fin m → ℤ → ℝ) (y : ℤ) :
    ∑ t ∈ Finset.Icc 1 Nx, (if y = x + b i * t then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase i, u j (x + b j * t) =
      (if b i ∣ (y - x) ∧ 1 ≤ (y - x) / b i ∧ (y - x) / b i ≤ Nx then (1 : ℝ) else 0) *
      ∏ j ∈ Finset.univ.erase i,
        (if ((b j : ZMod n) * (b i : ZMod n)⁻¹ *
            (((y - lo : ℤ) : ZMod n) + ((b i : ZMod n) * (b j : ZMod n)⁻¹ - 1) *
              ((x - lo : ℤ) : ZMod n))).val < (hi - lo + 1).toNat then
          u j (lo + ((((b j : ZMod n) * (b i : ZMod n)⁻¹ *
            (((y - lo : ℤ) : ZMod n) + ((b i : ZMod n) * (b j : ZMod n)⁻¹ - 1) *
              ((x - lo : ℤ) : ZMod n))).val : ℕ) : ℤ)) else 0) := by
  split_ifs with hc
  · obtain ⟨hd, h1, h2⟩ := hc
    obtain ⟨t0, ht0⟩ := hd
    have hbi := hb0 i
    have hq : (y - x) / b i = t0 := by rw [ht0]; exact Int.mul_ediv_cancel_left _ hbi
    rw [hq] at h1 h2
    have hy : y = x + b i * t0 := by linarith
    lift t0 to ℕ using (by omega) with t
    rw [one_mul, Finset.sum_eq_single_of_mem t (Finset.mem_Icc.mpr ⟨by exact_mod_cast h1,
      by exact_mod_cast h2⟩)]
    · have h1' : (if y = x + b i * (t : ℤ) then (1 : ℝ) else 0) = 1 := by simp [hy]
      rw [h1', one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hmem := mem_of_admissible' b j hN (n := t)
        (Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
      rw [Finset.mem_Icc] at hmem
      rw [ut_arg n (hb0 i) (hb0 j) (hnb i) (hnb j) hy,
        val_emb n hn (w := x + b j * t) hmem.1 hmem.2]
      have h3 : (x + b j * (t : ℤ) - lo).toNat < (hi - lo + 1).toNat := by omega
      simp only [h3, ↓reduceIte]
      congr 1
      omega
    · intro t' ht' hne
      have : y ≠ x + b i * t' := by
        intro h
        apply hne
        have : b i * (t' : ℤ) = b i * t := by linarith
        exact_mod_cast (mul_left_cancel₀ hbi this)
      simp [this]
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    have : y ≠ x + b i * t := by
      intro h
      apply hc
      have hbi := hb0 i
      have e : y - x = b i * t := by linarith
      refine ⟨⟨t, e⟩, ?_⟩
      rw [e, Int.mul_ediv_cancel_left _ hbi]
      exact_mod_cast ht
    simp [this]

lemma real_alg {C₀ n N E : ℝ} (hC : C₀ ≠ 0) (hn : n ≠ 0) (hN : N ≠ 0) (hE : E ≠ 0)
    (H χ K P : ℝ) :
    H / E * (χ / N * (K * P)) = C₀ * (n⁻¹ * (n / E * (χ * H / (C₀ * N)) * K * P)) := by
  field_simp

end EmbedCycle

theorem signedAdjoint_eq_cyclic (b : Fin m → ℤ) (hb0 : ∀ j, b j ≠ 0) (i : Fin m) {C₀ : ℝ}
    (hC₀ : 0 < C₀) {lo hi : ℤ} {E : Finset ℤ} (hEI : E ⊆ Finset.Icc lo hi) (N : ℤ → ℕ)
    (hN : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x))
    (n : ℕ) [Fact n.Prime] (hn : hi - lo + 1 < n) (hnb : ∀ j, |b j| < n)
    (χ : ℤ → ℝ) (u : Fin m → ℤ → ℝ) (y : ℤ) (hy : y ∈ Finset.Icc lo hi) :
    let H : ℕ := (hi - lo + 1).toNat
    let emb : ℤ → ZMod n := fun x ↦ ((x - lo : ℤ) : ZMod n)
    let back : ZMod n → ℤ := fun z ↦ lo + (z.val : ℤ)
    let μ : ZMod n → ℝ := fun z ↦ if back z ∈ E then (n : ℝ) / E.card else 0
    let χt : ZMod n → ℝ := fun z ↦ χ (back z) * H / (C₀ * N (back z))
    let ut : Fin m → ZMod n → ℝ := fun j z ↦
      if ((b j : ZMod n) * (b i : ZMod n)⁻¹ * z).val < H then
        u j (back ((b j : ZMod n) * (b i : ZMod n)⁻¹ * z)) else 0
    let c : Fin m → ZMod n := fun j ↦ (b i : ZMod n) * (b j : ZMod n)⁻¹ - 1
    let κ : ZMod n → ℝ := fun z ↦
      if b i ∣ (y - back z) ∧ 1 ≤ (y - back z) / b i ∧ (y - back z) / b i ≤ N (back z) then 1 else 0
    signedAdjoint b i (Finset.Icc lo hi) E N χ u y =
      C₀ * ((n : ℝ)⁻¹ * ∑ z : ZMod n,
        μ z * χt z * κ z * ∏ j ∈ Finset.univ.erase i, ut j (emb y + c j * z)) := by
  intro H emb back μ χt ut c κ
  have hy' := hy
  have hcard : ((Finset.Icc lo hi).card : ℝ) = H := by
    rw [Int.card_Icc]
    congr 2; omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).pos
  -- reindex the cyclic sum
  have hre : ∑ z : ZMod n, μ z * χt z * κ z * ∏ j ∈ Finset.univ.erase i, ut j (emb y + c j * z) =
      ∑ x ∈ E, μ (emb x) * χt (emb x) * κ (emb x) *
        ∏ j ∈ Finset.univ.erase i, ut j (emb y + c j * emb x) := by
    have h1 : ∑ z : ZMod n, μ z * χt z * κ z * ∏ j ∈ Finset.univ.erase i,
        ut j (emb y + c j * z) =
        ∑ z ∈ Finset.univ.filter (fun z : ZMod n => back z ∈ E),
          μ z * χt z * κ z * ∏ j ∈ Finset.univ.erase i, ut j (emb y + c j * z) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : back z ∈ E
      · simp [hz]
      · simp [hz, μ]
    rw [h1]
    refine Finset.sum_nbij' back emb ?_ ?_ ?_ ?_ ?_
    · intro z hz; simpa using hz
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := Finset.mem_Icc.mp (hEI hx)
      change lo + _ ∈ E
      rw [EmbedCycle.back_emb n hn this.1 this.2]; exact hx
    · intro z _
      simp only [back, emb]
      push_cast
      simp
    · intro x hx
      have := Finset.mem_Icc.mp (hEI hx)
      exact EmbedCycle.back_emb n hn this.1 this.2
    · intro z hz
      have : emb (back z) = z := by
        simp only [back, emb]
        push_cast
        simp
      rw [this]
  rw [hre, Finset.mul_sum, Finset.mul_sum]
  unfold signedAdjoint
  rw [hcard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxI := Finset.mem_Icc.mp (hEI hx)
  have hb : back (emb x) = x := EmbedCycle.back_emb n hn hxI.1 hxI.2
  obtain ⟨hNpos, -, -, -⟩ := hN x hx
  have hNr : (0 : ℝ) < N x := by exact_mod_cast hNpos
  have hEr : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have hin := EmbedCycle.inner_sum b i hb0 x (N x) (hN x hx) n hn hnb u y
  have hκ : κ (emb x) = if b i ∣ (y - x) ∧ 1 ≤ (y - x) / b i ∧ (y - x) / b i ≤ N x
      then (1 : ℝ) else 0 := by
    simp only [κ, hb]
  have hμ : μ (emb x) = (n : ℝ) / E.card := by simp only [μ, hb, hx, ite_true]
  have hχ : χt (emb x) = χ x * H / (C₀ * N x) := by simp only [χt, hb]
  rw [hμ, hχ, hκ]
  have hu : ∏ j ∈ Finset.univ.erase i, ut j (emb y + c j * emb x) = ∏ j ∈ Finset.univ.erase i,
        (if ((b j : ZMod n) * (b i : ZMod n)⁻¹ *
            (((y - lo : ℤ) : ZMod n) + ((b i : ZMod n) * (b j : ZMod n)⁻¹ - 1) *
              ((x - lo : ℤ) : ZMod n))).val < (hi - lo + 1).toNat then
          u j (lo + ((((b j : ZMod n) * (b i : ZMod n)⁻¹ *
            (((y - lo : ℤ) : ZMod n) + ((b i : ZMod n) * (b j : ZMod n)⁻¹ - 1) *
              ((x - lo : ℤ) : ZMod n))).val : ℕ) : ℤ)) else 0) := rfl
  rw [hu, hin]
  exact EmbedCycle.real_alg hC₀.ne' hnpos.ne' hNr.ne' hEr.ne' _ _ _ _

theorem embedded_weights_bounds {lo hi : ℤ} {E : Finset ℤ} (hE : E.Nonempty)
    (hEI : E ⊆ Finset.Icc lo hi) (n : ℕ) [NeZero n] (hn : hi - lo + 1 < n) :
    let back : ZMod n → ℤ := fun z ↦ lo + (z.val : ℤ)
    let μ : ZMod n → ℝ := fun z ↦ if back z ∈ E then (n : ℝ) / E.card else 0
    (∀ z, 0 ≤ μ z ∧ μ z ≤ n / E.card) ∧ (n : ℝ)⁻¹ * ∑ z, μ z = 1 := by
  intro back μ
  have hepos : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨fun z => ?_, ?_⟩
  · simp only [μ]
    split_ifs
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  · have key : ∑ z, μ z = ∑ x ∈ E, (n : ℝ) / E.card := by
      have h1 : ∑ z, μ z = ∑ z ∈ Finset.univ.filter (fun z : ZMod n => back z ∈ E),
          (n : ℝ) / E.card := by
        rw [Finset.sum_filter]
      rw [h1]
      refine Finset.sum_nbij' back (fun x : ℤ => ((x - lo : ℤ) : ZMod n)) ?_ ?_ ?_ ?_ ?_
      · intro z hz; simpa using hz
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := Finset.mem_Icc.mp (hEI hx)
        change lo + _ ∈ E
        rw [EmbedCycle.back_emb n hn this.1 this.2]; exact hx
      · intro z _
        simp only [back]
        push_cast
        simp
      · intro x hx
        have := Finset.mem_Icc.mp (hEI hx)
        exact EmbedCycle.back_emb n hn this.1 this.2
      · intro _ _; rfl
    rw [key, Finset.sum_const, nsmul_eq_mul]
    field_simp

theorem embedded_center_weight_le_one (b : Fin m → ℤ) {C₀ : ℝ} (hC₀ : 0 < C₀) {lo hi : ℤ}
    {E : Finset ℤ} (N : ℤ → ℕ) (hN : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x))
    (χ : ℤ → ℝ) (hχ : ∀ x, |χ x| ≤ 1) (x : ℤ) (hx : x ∈ E) :
    |χ x * ((hi - lo + 1).toNat : ℕ) / (C₀ * N x)| ≤ 1 := by
  obtain ⟨hNpos, -, -, hcard⟩ := hN x hx
  have hNr : (0 : ℝ) < N x := by exact_mod_cast hNpos
  rw [Int.card_Icc] at hcard
  have h0 : (0 : ℝ) < C₀ * N x := by positivity
  have hH : (0 : ℝ) ≤ (((hi - lo + 1).toNat : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_pos h0, abs_mul, abs_of_nonneg hH, div_le_one h0]
  calc |χ x| * (((hi - lo + 1).toNat : ℕ) : ℝ) ≤ 1 * (((hi - lo + 1).toNat : ℕ) : ℝ) := by
        gcongr; exact hχ x
    _ ≤ _ := by
        rw [one_mul]
        have : ((hi + 1 - lo).toNat : ℝ) = (((hi - lo + 1).toNat : ℕ) : ℝ) := by
          congr 2; omega
        rw [← this]; exact hcard

end MultilinearJumps

end
