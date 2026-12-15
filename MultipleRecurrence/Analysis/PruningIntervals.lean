module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic

/-! # Pruning loss and rank intervals
The mass lost to pruning is at most `d γ Σ_v r_v`, and the ranks split into at most `A + 1`
intervals of `η`-mass at most `2/A`. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace PruningIntervals

open Classical in
lemma card_add_dim_le {V : Type u} (vtx : ℕ → V) (dim : ℕ → V → ℕ) (N : ℕ) (v : V)
    (hmono : ∀ k < N, ∀ v, dim (k + 1) v ≤ dim k v)
    (hdrop : ∀ k < N, dim (k + 1) (vtx k) < dim k (vtx k)) :
    ∀ n ≤ N, ((Finset.range n).filter (fun k => vtx k = v)).card + dim n v ≤ dim 0 v := by
  classical
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : vtx n = v
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      have := hdrop n (by omega)
      rw [h] at this
      omega
    · simp only [h, ↓reduceIte]
      have := hmono n (by omega) v
      omega

lemma step {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) {A : ℕ} (hA : 1 ≤ A) (hηA : ∀ k, η k ≤ 1 / A)
    (Kmax m : ℕ) :
    ∃ n, m < n ∧ ∑ k ∈ Finset.Ico m n, η k ≤ 2 / A ∧
      (1 / (A : ℝ) ≤ ∑ k ∈ Finset.Ico m n, η k ∨ Kmax < n) := by
  classical
  have _ := hη0
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  by_cases h : ∃ n, m < n ∧ 1 / (A : ℝ) ≤ ∑ k ∈ Finset.Ico m n, η k
  · obtain ⟨hlt, hge⟩ := Nat.find_spec h
    set n := Nat.find h with hn
    have hmin : ∑ k ∈ Finset.Ico m (n - 1), η k ≤ 1 / A := by
      by_cases hm : m < n - 1
      · have := Nat.find_min h (m := n - 1) (by omega)
        push Not at this
        exact (this hm).le
      · have : n - 1 ≤ m := by omega
        rw [Finset.Ico_eq_empty_of_le this]
        simp
    refine ⟨n, hlt, ?_, Or.inl hge⟩
    have hs : ∑ k ∈ Finset.Ico m n, η k = ∑ k ∈ Finset.Ico m (n - 1), η k + η (n - 1) := by
      have := Finset.sum_Ico_succ_top (a := m) (b := n - 1) (by omega) η
      rw [show n - 1 + 1 = n by omega] at this
      exact this
    rw [hs]
    have := hηA (n - 1)
    have h2 : (2 : ℝ) / A = 1 / A + 1 / A := by ring
    linarith
  · push Not at h
    refine ⟨max (m + 1) (Kmax + 1), by omega, ?_, Or.inr (by omega)⟩
    have := h (max (m + 1) (Kmax + 1)) (by omega)
    have h2 : (1 : ℝ) / A ≤ 2 / A := by gcongr; norm_num
    linarith

end PruningIntervals

theorem pruning_loss_le {V : Type u} [Fintype V] (r : V → ℝ) (hr : ∀ v, 0 ≤ r v) {γ : ℝ}
    (hγ : 0 ≤ γ)
    (d N : ℕ) (vtx : ℕ → V) (loss : ℕ → ℝ) (dim : ℕ → V → ℕ)
    (hloss : ∀ k < N, loss k ≤ γ * r (vtx k))
    (hdim0 : ∀ v, dim 0 v ≤ d)
    (hmono : ∀ k < N, ∀ v, dim (k + 1) v ≤ dim k v)
    (hdrop : ∀ k < N, dim (k + 1) (vtx k) < dim k (vtx k)) :
    ∑ k ∈ Finset.range N, loss k ≤ d * γ * ∑ v, r v := by
  classical
  calc ∑ k ∈ Finset.range N, loss k
      ≤ ∑ k ∈ Finset.range N, γ * r (vtx k) :=
        Finset.sum_le_sum fun k hk => hloss k (Finset.mem_range.mp hk)
    _ = ∑ v, ∑ k ∈ (Finset.range N).filter (fun k => vtx k = v), γ * r (vtx k) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ v, (((Finset.range N).filter (fun k => vtx k = v)).card : ℝ) * (γ * r v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => γ * r v)
          (fun k hk => by rw [(Finset.mem_filter.mp hk).2])]
        simp
    _ ≤ ∑ v, (d : ℝ) * (γ * r v) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have h1 := PruningIntervals.card_add_dim_le vtx dim N v hmono hdrop N le_rfl
        have h2 := hdim0 v
        have : ((Finset.range N).filter (fun k => vtx k = v)).card ≤ d := by omega
        have h3 : (((Finset.range N).filter (fun k => vtx k = v)).card : ℝ) ≤ d := by
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right h3 (mul_nonneg hγ (hr v))
    _ = d * γ * ∑ v, r v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring

theorem exists_rank_intervals (η : ℕ → ℝ) (hη0 : ∀ k, 0 ≤ η k)
    (hη1 : ∀ s : Finset ℕ, ∑ k ∈ s, η k ≤ 1) {A : ℕ} (hA : 1 ≤ A) (hηA : ∀ k, η k ≤ 1 / A)
    (Kmax : ℕ) :
    ∃ (J : ℕ) (e : ℕ → ℕ), J ≤ A + 1 ∧ e 0 = 0 ∧ Kmax < e J ∧ StrictMono e ∧
      ∀ j < J, ∑ k ∈ Finset.Ico (e j) (e (j + 1)), η k ≤ 2 / A := by
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  choose g hg1 hg2 hg3 using PruningIntervals.step hη0 hA hηA Kmax
  let e : ℕ → ℕ := fun j => Nat.rec 0 (fun _ x => g x) j
  have he0 : e 0 = 0 := rfl
  have heS : ∀ j, e (j + 1) = g (e j) := fun j => rfl
  have hmono : StrictMono e := strictMono_nat_of_lt_succ fun j => by
    rw [heS]; exact hg1 _
  have hmass : ∀ j, ∑ k ∈ Finset.Ico (e j) (e (j + 1)), η k ≤ 2 / A := fun j => by
    rw [heS]; exact hg2 _
  refine ⟨A + 1, e, le_rfl, he0, ?_, hmono, fun j _ => hmass j⟩
  by_contra hcon
  push Not at hcon
  have hall : ∀ j ≤ A, 1 / (A : ℝ) ≤ ∑ k ∈ Finset.Ico (e j) (e (j + 1)), η k := by
    intro j hj
    rw [heS]
    rcases hg3 (e j) with h | h
    · exact h
    · exfalso
      have : e (j + 1) ≤ e (A + 1) := hmono.monotone (show j + 1 ≤ A + 1 by omega)
      rw [heS] at this
      omega
  have hsum : ∀ n, ∑ k ∈ Finset.Ico 0 (e n), η k = ∑ j ∈ Finset.range n,
      ∑ k ∈ Finset.Ico (e j) (e (j + 1)), η k := by
    intro n
    induction n with
    | zero => simp [he0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (Finset.sum_Ico_consecutive η (Nat.zero_le _) (hmono.monotone (Nat.le_succ n))).symm
  have h1 : ∑ j ∈ Finset.range (A + 1),
      ∑ k ∈ Finset.Ico (e j) (e (j + 1)), η k ≤ 1 := by
    rw [← hsum]; exact hη1 _
  have h2 : ∑ j ∈ Finset.range (A + 1), (1 / (A : ℝ)) ≤ ∑ j ∈ Finset.range (A + 1),
      ∑ k ∈ Finset.Ico (e j) (e (j + 1)), η k :=
    Finset.sum_le_sum fun j hj => hall j (by simp at hj; omega)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  push_cast at h2
  have : ((A : ℝ) + 1) * (1 / A) = 1 + 1 / A := by field_simp
  have h3 : (0 : ℝ) < 1 / A := by positivity
  linarith

end MultilinearJumps

end
