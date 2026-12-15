module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.ZMod.Basic
public import MultipleRecurrence.Nilseq.ResidueBox

/-! # Property N4 layer: residue counts

Counting residue classes in the sides of `motionBox`, and the resulting comparison of the residue
weights of two boxes with sides in `[T₀, ∞)`. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

namespace W62A

section Count

variable {r : ℕ} [NeZero r]

/-- the number of `x ∈ [a, a + n)` with `x ≡ c mod r` -/
def resCount (r : ℕ) (a : ℤ) (n : ℕ) (c : ZMod r) : ℕ :=
  ((Finset.Ico a (a + n)).filter (fun x : ℤ => (x : ZMod r) = c)).card

theorem resCount_eq (a : ℤ) (n : ℕ) (c : ZMod r) :
    (resCount r a n c : ℤ) =
      max (⌈(((a + n : ℤ) : ℤ) - (c.val : ℤ)) / (r : ℚ)⌉ - ⌈(a - (c.val : ℤ)) / (r : ℚ)⌉) 0 := by
  have hr : (0 : ℤ) < (r : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hfil : (Finset.Ico a (a + n)).filter (fun x : ℤ => (x : ZMod r) = c) =
      (Finset.Ico a (a + n)).filter (fun x : ℤ => x ≡ (c.val : ℤ) [ZMOD (r : ℤ)]) := by
    refine Finset.filter_congr fun x _ => ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  unfold resCount
  rw [hfil]
  exact_mod_cast Int.Ico_filter_modEq_card a (a + n) hr (c.val : ℤ)

theorem resCount_bounds (a : ℤ) (n : ℕ) (c : ZMod r) :
    |(resCount r a n c : ℝ) - n / r| ≤ 1 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hrq : (0 : ℚ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have h := resCount_eq (r := r) a n c
  set m : ℤ := ⌈(((a + n : ℤ) : ℤ) - (c.val : ℤ)) / (r : ℚ)⌉ - ⌈(a - (c.val : ℤ)) / (r : ℚ)⌉ with hm
  have h1 : ((⌈(((a + n : ℤ) : ℤ) - (c.val : ℤ)) / (r : ℚ)⌉ : ℤ) : ℚ) <
      (((a + n : ℤ) : ℤ) - (c.val : ℤ)) / (r : ℚ) + 1 := Int.ceil_lt_add_one _
  have h2 : (((a - (c.val : ℤ)) / (r : ℚ) : ℚ)) ≤ ((⌈(a - (c.val : ℤ)) / (r : ℚ)⌉ : ℤ) : ℚ) :=
    Int.le_ceil _
  have h3 : (((a + n : ℤ) : ℤ) - (c.val : ℤ)) / (r : ℚ) - (a - (c.val : ℤ)) / (r : ℚ) = n / r := by
    push_cast; field_simp; ring
  have hmq : ((m : ℤ) : ℚ) < n / r + 1 := by
    rw [hm, Int.cast_sub]; linarith
  have h1' : (((a + n : ℤ) : ℤ) - (c.val : ℤ)) / (r : ℚ) ≤
      ((⌈(((a + n : ℤ) : ℤ) - (c.val : ℤ)) / (r : ℚ)⌉ : ℤ) : ℚ) := Int.le_ceil _
  have h2' : ((⌈(a - (c.val : ℤ)) / (r : ℚ)⌉ : ℤ) : ℚ) < (a - (c.val : ℤ)) / (r : ℚ) + 1 :=
    Int.ceil_lt_add_one _
  have hmq' : (n : ℚ) / r - 1 < ((m : ℤ) : ℚ) := by
    rw [hm, Int.cast_sub]; linarith
  have hn : (0 : ℚ) ≤ n / r := by positivity
  have hc : ((resCount r a n c : ℕ) : ℚ) = (max m 0 : ℤ) := by
    have : ((resCount r a n c : ℕ) : ℤ) = max m 0 := h
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) this
  have hq : |((resCount r a n c : ℕ) : ℚ) - n / r| ≤ 1 := by
    rw [hc, abs_le]
    rcases le_total m 0 with hm0 | hm0
    · rw [max_eq_right hm0]
      have : ((m : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hm0
      push_cast
      constructor <;> linarith
    · rw [max_eq_left hm0]
      constructor <;> linarith
  have : ((|((resCount r a n c : ℕ) : ℚ) - n / r| : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hq
  simpa using this

theorem sum_resCount (a : ℤ) (n : ℕ) : ∑ c : ZMod r, resCount r a n c = n := by
  unfold resCount
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : ℤ => (x : ZMod r))
    (fun _ _ => Finset.mem_univ _)]
  simp

end Count

section Weights

variable {r : ℕ} [NeZero r]

theorem sum_fin3_prod (f g h : ZMod r → ℝ) :
    ∑ ω : Fin 3 → ZMod r, f (ω 0) * g (ω 1) * h (ω 2) =
      (∑ c, f c) * (∑ c, g c) * (∑ c, h c) := by
  have := Finset.prod_univ_sum (fun _ : Fin 3 => (Finset.univ : Finset (ZMod r)))
    (fun (i : Fin 3) (c : ZMod r) => (![f, g, h] i) c)
  rw [Fintype.piFinset_univ] at this
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at this
  exact this.symm

theorem sum_abs_prod_diff (x y₀ y₁ z₀ z₁ : ZMod r → ℝ) (hx : ∀ c, 0 ≤ x c)
    (hy₁ : ∀ c, 0 ≤ y₁ c) (hz₀ : ∀ c, 0 ≤ z₀ c)
    (hxs : ∑ c, x c = 1) (hy₁s : ∑ c, y₁ c = 1) (hz₀s : ∑ c, z₀ c = 1) {δ : ℝ}
    (hy : ∀ c, |y₀ c - y₁ c| ≤ δ) (hz : ∀ c, |z₀ c - z₁ c| ≤ δ) :
    ∑ ω : Fin 3 → ZMod r, |x (ω 0) * y₀ (ω 1) * z₀ (ω 2) - x (ω 0) * y₁ (ω 1) * z₁ (ω 2)| ≤
      2 * r * δ := by
  have hpt : ∀ ω : Fin 3 → ZMod r,
      |x (ω 0) * y₀ (ω 1) * z₀ (ω 2) - x (ω 0) * y₁ (ω 1) * z₁ (ω 2)| ≤
        x (ω 0) * δ * z₀ (ω 2) + x (ω 0) * y₁ (ω 1) * δ := by
    intro ω
    have e : x (ω 0) * y₀ (ω 1) * z₀ (ω 2) - x (ω 0) * y₁ (ω 1) * z₁ (ω 2) =
        x (ω 0) * ((y₀ (ω 1) - y₁ (ω 1)) * z₀ (ω 2)) +
          x (ω 0) * (y₁ (ω 1) * (z₀ (ω 2) - z₁ (ω 2))) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hx _), abs_of_nonneg (hz₀ (ω 2)),
      abs_of_nonneg (hy₁ (ω 1))]
    have h1 := hy (ω 1)
    have h2 := hz (ω 2)
    have := hx (ω 0)
    have := hz₀ (ω 2)
    have := hy₁ (ω 1)
    have e1 : x (ω 0) * (|y₀ (ω 1) - y₁ (ω 1)| * z₀ (ω 2)) ≤ x (ω 0) * δ * z₀ (ω 2) := by
      rw [← mul_assoc]; gcongr
    have e2 : x (ω 0) * (y₁ (ω 1) * |z₀ (ω 2) - z₁ (ω 2)|) ≤ x (ω 0) * y₁ (ω 1) * δ := by
      rw [← mul_assoc]; gcongr
    linarith
  calc _ ≤ ∑ ω : Fin 3 → ZMod r, (x (ω 0) * δ * z₀ (ω 2) + x (ω 0) * y₁ (ω 1) * δ) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = (∑ ω : Fin 3 → ZMod r, x (ω 0) * δ * z₀ (ω 2)) +
        ∑ ω : Fin 3 → ZMod r, x (ω 0) * y₁ (ω 1) * δ := Finset.sum_add_distrib
    _ = 2 * r * δ := by
        rw [show (∑ ω : Fin 3 → ZMod r, x (ω 0) * δ * z₀ (ω 2)) = _ from
          sum_fin3_prod x (fun _ => δ) z₀,
          show (∑ ω : Fin 3 → ZMod r, x (ω 0) * y₁ (ω 1) * δ) = _ from
          sum_fin3_prod x y₁ (fun _ => δ)]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hxs, hz₀s, hy₁s]
        ring

/-- the residue class of `v` modulo `r` -/
def resOf (r : ℕ) (v : Var → ℤ) : Var → ZMod r := fun i => (v i : ZMod r)

theorem card_filter_motionBox (a : ℤ) (ℓ : ℕ) (N : Fin 2 → ℕ) (ω : Var → ZMod r) :
    ((motionBox a ℓ N).filter (fun v => resOf r v = ω)).card =
      resCount r a ℓ (ω 0) * resCount r 1 (N 0) (ω 1) * resCount r 1 (N 1) (ω 2) := by
  have : (motionBox a ℓ N).filter (fun v => resOf r v = ω) = Fintype.piFinset
      ![(Finset.Ico a (a + ℓ)).filter (fun x : ℤ => (x : ZMod r) = ω 0),
        (Finset.Ico 1 (1 + (N 0 : ℤ))).filter (fun x : ℤ => (x : ZMod r) = ω 1),
        (Finset.Ico 1 (1 + (N 1 : ℤ))).filter (fun x : ℤ => (x : ZMod r) = ω 2)] := by
    ext v
    rw [Finset.mem_filter, motionBox_eq_piFinset, Fintype.mem_piFinset, Fintype.mem_piFinset]
    simp [Fin.forall_fin_succ, funext_iff, resOf, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    tauto
  rw [this, Fintype.card_piFinset, Fin.prod_univ_three]
  simp [resCount]

/-- the proportion of the box `motionBox a ℓ N` lying in the residue class `ω` -/
noncomputable def wt (r : ℕ) (a : ℤ) (ℓ : ℕ) (N : Fin 2 → ℕ) (ω : Var → ZMod r) : ℝ :=
  (((motionBox a ℓ N).filter (fun v => resOf r v = ω)).card : ℝ) / ((motionBox a ℓ N).card : ℝ)

theorem wt_eq (a : ℤ) (ℓ : ℕ) (N : Fin 2 → ℕ) (ω : Var → ZMod r) :
    wt r a ℓ N ω = ((resCount r a ℓ (ω 0) : ℝ) / ℓ) * ((resCount r 1 (N 0) (ω 1) : ℝ) / N 0) *
      ((resCount r 1 (N 1) (ω 2) : ℝ) / N 1) := by
  rw [wt, card_filter_motionBox, card_motionBox]
  push_cast
  rw [div_mul_div_comm, div_mul_div_comm]

theorem wt_nonneg (a : ℤ) (ℓ : ℕ) (N : Fin 2 → ℕ) (ω : Var → ZMod r) : 0 ≤ wt r a ℓ N ω := by
  unfold wt; positivity

theorem sum_wt (a : ℤ) (ℓ : ℕ) (N : Fin 2 → ℕ) (hpos : 0 < ℓ * N 0 * N 1) :
    ∑ ω : Var → ZMod r, wt r a ℓ N ω = 1 := by
  unfold wt
  rw [← Finset.sum_div]
  have h : ∑ ω : Var → ZMod r, (((motionBox a ℓ N).filter (fun v => resOf r v = ω)).card : ℝ) =
      ((motionBox a ℓ N).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun v => resOf r v)
      (s := motionBox a ℓ N) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  rw [h]
  have : ((motionBox a ℓ N).card : ℝ) ≠ 0 := by
    rw [card_motionBox]; exact_mod_cast hpos.ne'
  exact div_self this

theorem abs_ratio_sub_le (a : ℤ) (n : ℕ) (hn : 0 < n) (c : ZMod r) :
    |(resCount r a n c : ℝ) / n - 1 / r| ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := resCount_bounds (r := r) a n c
  have e : (resCount r a n c : ℝ) / n - 1 / r = ((resCount r a n c : ℝ) - n / r) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right h hn'.le

theorem sum_abs_wt_diff (a : ℤ) (ℓ : ℕ) (N : Fin 2 → Fin 2 → ℕ) (hℓ : 0 < ℓ) {T₀ : ℕ}
    (hT : 0 < T₀) (hN : ∀ b i, T₀ ≤ N b i) :
    ∑ ω : Var → ZMod r, |wt r a ℓ (N 0) ω - wt r a ℓ (N 1) ω| ≤ 4 * r / T₀ := by
  have hT' : (0 : ℝ) < T₀ := by exact_mod_cast hT
  have hNpos : ∀ b i, 0 < N b i := fun b i => lt_of_lt_of_le hT (hN b i)
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set x : ZMod r → ℝ := fun c => (resCount r a ℓ c : ℝ) / ℓ with hx
  set y : Fin 2 → ZMod r → ℝ := fun b c => (resCount r 1 (N b 0) c : ℝ) / N b 0 with hy
  set z : Fin 2 → ZMod r → ℝ := fun b c => (resCount r 1 (N b 1) c : ℝ) / N b 1 with hz
  have hsum : ∀ (a' : ℤ) (n : ℕ), 0 < n → ∑ c : ZMod r, (resCount r a' n c : ℝ) / n = 1 := by
    intro a' n hn
    rw [← Finset.sum_div]
    have : ∑ c : ZMod r, (resCount r a' n c : ℝ) = n := by exact_mod_cast sum_resCount a' n
    rw [this]
    exact div_self (by exact_mod_cast hn.ne')
  have hdiff : ∀ (i : Fin 2) (c : ZMod r),
      |(resCount r 1 (N 0 i) c : ℝ) / (N 0 i) - (resCount r 1 (N 1 i) c : ℝ) / (N 1 i)| ≤
        2 / T₀ := by
    intro i c
    have h0 := abs_ratio_sub_le (r := r) 1 (N 0 i) (hNpos 0 i) c
    have h1 := abs_ratio_sub_le (r := r) 1 (N 1 i) (hNpos 1 i) c
    have h0' : 1 / (N 0 i : ℝ) ≤ 1 / T₀ :=
      one_div_le_one_div_of_le hT' (by exact_mod_cast hN 0 i)
    have h1' : 1 / (N 1 i : ℝ) ≤ 1 / T₀ :=
      one_div_le_one_div_of_le hT' (by exact_mod_cast hN 1 i)
    have e : (resCount r 1 (N 0 i) c : ℝ) / (N 0 i) - (resCount r 1 (N 1 i) c : ℝ) / (N 1 i) =
        ((resCount r 1 (N 0 i) c : ℝ) / (N 0 i) - 1 / r) -
          ((resCount r 1 (N 1 i) c : ℝ) / (N 1 i) - 1 / r) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have : (2 : ℝ) / T₀ = 1 / T₀ + 1 / T₀ := by ring
    rw [this]
    linarith
  have key := sum_abs_prod_diff (r := r) x (y 0) (y 1) (z 0) (z 1)
    (fun c => by simp only [hx]; positivity) (fun c => by simp only [hy]; positivity)
    (fun c => by simp only [hz]; positivity) (hsum a ℓ hℓ) (hsum 1 (N 1 0) (hNpos 1 0))
    (hsum 1 (N 0 1) (hNpos 0 1)) (δ := 2 / T₀) (fun c => hdiff 0 c) (fun c => hdiff 1 c)
  calc ∑ ω : Var → ZMod r, |wt r a ℓ (N 0) ω - wt r a ℓ (N 1) ω|
      = ∑ ω : Fin 3 → ZMod r, |x (ω 0) * y 0 (ω 1) * z 0 (ω 2) - x (ω 0) * y 1 (ω 1) * z 1 (ω 2)| := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [wt_eq, wt_eq]
    _ ≤ 2 * r * (2 / T₀) := key
    _ = 4 * r / T₀ := by ring

end Weights

end W62A

end MultilinearJumps.Nilseq

end
