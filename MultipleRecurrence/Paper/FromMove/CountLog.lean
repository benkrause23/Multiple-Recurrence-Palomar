module

public import MultipleRecurrence.Paper.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! # Counting retained pairs: averages and list counting lemmas
The bound `|A_v - A_u| <= 2 log (v/u)` for one-bounded functions, a logarithmic packing lemma for
chains of intervals, and elementary counting lemmas for lists. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps.FromMove

open MultilinearJumps.Paper

variable {m : ℕ}

lemma abs_intAverage_sub_le (b : Fin m → ℤ) (vf : Fin m → ℤ → ℝ) (x : ℤ) {u v : ℕ}
    (hu : 1 ≤ u) (huv : u < v)
    (hv1 : ∀ n ∈ Finset.Icc 1 v, ∀ i, |vf i (x + b i * (n : ℤ))| ≤ 1) :
    |intAverage b vf v x - intAverage b vf u x| ≤ 2 * Real.log ((v : ℝ) / u) := by
  set g : ℕ → ℝ := fun n ↦ ∏ i, vf i (x + b i * (n : ℤ)) with hg
  have hg1 : ∀ n ∈ Finset.Icc 1 v, |g n| ≤ 1 := by
    intro n hn
    rw [hg]
    simp only
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hv1 n hn i)
  have hIoc : ∀ N : ℕ, Finset.Icc 1 N = Finset.Ioc 0 N := by
    intro N; ext y; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hS : ∑ n ∈ Finset.Icc 1 v, g n = ∑ n ∈ Finset.Icc 1 u, g n + ∑ n ∈ Finset.Ioc u v, g n := by
    rw [hIoc, hIoc, Finset.sum_Ioc_consecutive _ (Nat.zero_le u) huv.le]
  have hAv : intAverage b vf v x = (v : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 v, g n := rfl
  have hAu : intAverage b vf u x = (u : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 u, g n := rfl
  rw [hAv, hAu, hS]
  set a := ∑ n ∈ Finset.Icc 1 u, g n with ha_def
  set t := ∑ n ∈ Finset.Ioc u v, g n with ht_def
  have ha : |a| ≤ u := by
    calc |a| ≤ ∑ n ∈ Finset.Icc 1 u, |g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 u, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ hg1 n (by simp only [Finset.mem_Icc] at hn ⊢; omega)
      _ = u := by simp
  have ht : |t| ≤ (v : ℝ) - u := by
    calc |t| ≤ ∑ n ∈ Finset.Ioc u v, |g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ioc u v, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn ↦
            hg1 n (by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega)
      _ = (v : ℝ) - u := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub huv.le]
  have hU : (0 : ℝ) < u := by exact_mod_cast hu
  have hUV : (u : ℝ) < v := by exact_mod_cast huv
  have hV : (0 : ℝ) < v := hU.trans hUV
  have key : |(u : ℝ) * t - ((v : ℝ) - u) * a| ≤ 2 * u * ((v : ℝ) - u) := by
    have h1 : |(u : ℝ) * t| ≤ u * ((v : ℝ) - u) := by
      rw [abs_mul, abs_of_pos hU]; exact mul_le_mul_of_nonneg_left ht hU.le
    have h2 : |((v : ℝ) - u) * a| ≤ ((v : ℝ) - u) * u := by
      rw [abs_mul, abs_of_pos (sub_pos.2 hUV)]
      exact mul_le_mul_of_nonneg_left ha (sub_pos.2 hUV).le
    calc _ ≤ |(u : ℝ) * t| + |((v : ℝ) - u) * a| := abs_sub _ _
      _ ≤ _ := by linarith
  have eq : (v : ℝ)⁻¹ * (a + t) - (u : ℝ)⁻¹ * a =
      ((u : ℝ) * t - ((v : ℝ) - u) * a) / ((u : ℝ) * v) := by
    field_simp; ring
  have hlog : 1 - (u : ℝ) / v ≤ Real.log ((v : ℝ) / u) := by
    have := Real.log_le_sub_one_of_pos (div_pos hU hV)
    have e : Real.log ((v : ℝ) / u) = - Real.log ((u : ℝ) / v) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hfin : |(v : ℝ)⁻¹ * (a + t) - (u : ℝ)⁻¹ * a| ≤ 2 * (1 - (u : ℝ) / v) := by
    rw [eq, abs_div, abs_of_pos (mul_pos hU hV), div_le_iff₀ (mul_pos hU hV)]
    have : 2 * (1 - (u : ℝ) / v) * ((u : ℝ) * v) = 2 * u * ((v : ℝ) - u) := by
      field_simp
    rw [this]; exact key
  linarith

lemma chain_log_sum : ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun a b ↦ a.2 ≤ b.1) →
    (∀ a ∈ l, 0 < a.1 ∧ a.1 ≤ a.2) → ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    (∀ a ∈ l, lo ≤ a.1) → (∀ a ∈ l, (a.2 : ℝ) ≤ hi) →
    (l.map fun a ↦ Real.log ((a.2 : ℝ) / a.1)).sum ≤ Real.log hi - Real.log lo
  | [], _, _, lo, hi, hlo, hlohi, _, _ => by
      simp only [List.map_nil, List.sum_nil]
      have := Real.log_le_log hlo hlohi
      linarith
  | a :: l, hl, hpos, lo, hi, hlo, hlohi, hlo', hhi => by
      rw [List.pairwise_cons] at hl
      have ha := hpos a (by simp)
      have ha1 : (0 : ℝ) < a.1 := by exact_mod_cast ha.1
      have ha12 : (a.1 : ℝ) ≤ a.2 := by exact_mod_cast ha.2
      have ha2 : (0 : ℝ) < a.2 := ha1.trans_le ha12
      have ih := chain_log_sum l hl.2 (fun c hc ↦ hpos c (by simp [hc])) (a.2 : ℝ) hi ha2
        (hhi a (by simp)) (fun c hc ↦ by exact_mod_cast hl.1 c hc)
        (fun c hc ↦ hhi c (by simp [hc]))
      rw [List.map_cons, List.sum_cons, Real.log_div ha2.ne' ha1.ne']
      have := Real.log_le_log hlo (hlo' a (by simp))
      linarith

lemma length_mul_le_sum : ∀ (l : List ℝ) (c : ℝ), (∀ a ∈ l, c ≤ a) → (l.length : ℝ) * c ≤ l.sum
  | [], _, _ => by simp
  | a :: l, c, h => by
      rw [List.length_cons, List.sum_cons]
      have := length_mul_le_sum l c (fun y hy ↦ h y (by simp [hy]))
      have := h a (by simp)
      push_cast; linarith

lemma length_le_one_of_pairwise {α : Type*} : ∀ {l : List α}, l.Pairwise (fun _ _ ↦ False) →
    l.length ≤ 1
  | [], _ => by simp
  | [_], _ => by simp
  | _ :: b :: _, h => by
      rw [List.pairwise_cons] at h
      exact (h.1 b (by simp)).elim

lemma length_le_three {α : Type*} (l : List α) (p q r : α → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred r] (h : ∀ a ∈ l, p a ∨ q a ∨ r a) :
    l.length ≤ (l.filter p).length + (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ih' := ih (fun y hy ↦ h y (by simp [hy]))
      have ha := h a (by simp)
      rw [List.length_cons]
      have e1 : (List.filter (fun b ↦ decide (p b)) (a :: l)).length =
          (l.filter p).length + if p a then 1 else 0 := by
        by_cases hp : p a <;> simp [hp]
      have e2 : (List.filter (fun b ↦ decide (q b)) (a :: l)).length =
          (l.filter q).length + if q a then 1 else 0 := by
        by_cases hp : q a <;> simp [hp]
      have e3 : (List.filter (fun b ↦ decide (r b)) (a :: l)).length =
          (l.filter r).length + if r a then 1 else 0 := by
        by_cases hp : r a <;> simp [hp]
      rw [e1, e2, e3]
      rcases ha with ha | ha | ha <;> split_ifs <;> omega

lemma length_le_of_fibres {α β : Type*} [DecidableEq β] (l : List α) (f : α → β) (s : Finset β)
    (hs : ∀ a ∈ l, f a ∈ s) (c : ℝ)
    (hc : ∀ y ∈ s, ((l.filter fun a ↦ f a = y).length : ℝ) ≤ c) :
    (l.length : ℝ) ≤ c * s.card := by
  have key : ∀ l : List α, (∀ a ∈ l, f a ∈ s) →
      ∑ y ∈ s, (l.filter fun a ↦ f a = y).length = l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
        intro h
        have ih' := ih (fun y hy ↦ h y (by simp [hy]))
        have hfa := h a (by simp)
        have : ∀ y ∈ s, ((a :: l).filter fun a ↦ f a = y).length =
            (l.filter fun a ↦ f a = y).length + if f a = y then 1 else 0 := by
          intro y _
          by_cases hy : f a = y <;> simp [hy]
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ih']
        simp [hfa]
  have := key l hs
  calc (l.length : ℝ) = ∑ y ∈ s, ((l.filter fun a ↦ f a = y).length : ℝ) := by
        rw [← this]; push_cast; rfl
    _ ≤ ∑ y ∈ s, c := Finset.sum_le_sum hc
    _ = c * s.card := by simp [mul_comm]

lemma length_filter_mul_le_sum {α : Type*} (l : List α) (c : α → ℝ) (δ : ℝ) (p : α → Prop)
    [DecidablePred p] (hc : ∀ a ∈ l, 0 ≤ c a) (hp : ∀ a ∈ l, p a → δ ≤ c a) :
    ((l.filter p).length : ℝ) * δ ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ih' := ih (fun y hy ↦ hc y (by simp [hy])) (fun y hy ↦ hp y (by simp [hy]))
      have h0 := hc a (by simp)
      rw [List.map_cons, List.sum_cons]
      by_cases hpa : p a
      · rw [List.filter_cons_of_pos (by simpa using hpa), List.length_cons]
        have := hp a (by simp) hpa
        push_cast; linarith
      · rw [List.filter_cons_of_neg (by simpa using hpa)]
        linarith

end MultilinearJumps.FromMove

end
