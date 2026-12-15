module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Losses of the two retention tests
The slot-`i` marginal of the tuple law, the loss of the small-label test, and the loss of the
span-drop test in the proof of Theorem 8.1. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u v

namespace RetentionTests

lemma sum_filter_prod_eq {m : ℕ} (Ω : Fin m → Type) [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (f : (a : Fin m) → Ω a → ℝ) (hf : ∀ a, ∑ v, f a v = 1)
    (i : Fin m) (u : Ω i) :
    ∑ τ ∈ Finset.univ.filter (fun τ : (a : Fin m) → Ω a ↦ τ i = u), ∏ a, f a (τ a) =
      f i u := by
  classical
  have hset : Finset.univ.filter (fun τ : (a : Fin m) → Ω a ↦ τ i = u) =
      Fintype.piFinset (fun a => if h : a = i then {h ▸ u} else Finset.univ) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hτ a
      by_cases h : a = i
      · subst h; simp [hτ]
      · simp [h]
    · intro hτ
      have := hτ i
      simpa using this
  rw [hset, ← Finset.prod_univ_sum (fun a => if h : a = i then {h ▸ u} else Finset.univ)
    (fun a v => f a v)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro a _ ha
    simp [ha, hf a]
  · simp

lemma sum_biUnion_le_of_nonneg {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

end RetentionTests

theorem label_marginal_eq {m : ℕ} (b : Fin m → ℤ) (Ω : Fin m → Type)
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (q : ℕ) [NeZero q]
    (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh1 : ∀ i y, ∑ u, h i u y = 1) (i : Fin m) (u : Ω i) :
    ∑ τ ∈ Finset.univ.filter (fun τ : (a : Fin m) → Ω a ↦ τ i = u),
        ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ a, h a (τ a) (x + (b a : ZMod q) * n) =
      (q : ℝ)⁻¹ * ∑ y : ZMod q, h i u y := by
  classical
  have key : ∀ x n : ZMod q,
      ∑ τ ∈ Finset.univ.filter (fun τ : (a : Fin m) → Ω a ↦ τ i = u),
        (q : ℝ)⁻¹ ^ 2 * ∏ a, h a (τ a) (x + (b a : ZMod q) * n) =
      (q : ℝ)⁻¹ ^ 2 * h i u (x + (b i : ZMod q) * n) := by
    intro x n
    rw [← Finset.mul_sum]
    congr 1
    exact RetentionTests.sum_filter_prod_eq Ω (fun a v => h a v (x + (b a : ZMod q) * n))
      (fun a => hh1 a _) i u
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ.filter _) (t := (Finset.univ : Finset (ZMod q)))]
  have : ∀ x : ZMod q, ∑ n : ZMod q, ∑ τ ∈ Finset.univ.filter
      (fun τ : (a : Fin m) → Ω a ↦ τ i = u),
        (q : ℝ)⁻¹ ^ 2 * ∏ a, h a (τ a) (x + (b a : ZMod q) * n) =
      ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * h i u (x + (b i : ZMod q) * n) := by
    intro x
    exact Finset.sum_congr rfl (fun n _ => key x n)
  simp_rw [this]
  rw [Finset.sum_comm]
  have h2 : ∀ n : ZMod q, ∑ x : ZMod q, (q : ℝ)⁻¹ ^ 2 * h i u (x + (b i : ZMod q) * n) =
      (q : ℝ)⁻¹ ^ 2 * ∑ y : ZMod q, h i u y := by
    intro n
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight ((b i : ZMod q) * n)) _ _ (fun x => rfl)
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

theorem small_label_loss {m : ℕ} (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (R : Type) [Fintype R] (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    (ρ : (i : Fin m) → Ω i → ℝ) {D p τ : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (hcard : ∀ i, (Fintype.card (Ω i) : ℝ) ≤ Real.exp p)
    (hmarg : ∀ i u, ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u), π e ≤ D * ρ i u) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ ∃ i, ρ i (T e i) < τ), π e ≤ m * D * Real.exp p * τ := by
  classical
  have hsub : Finset.univ.filter (fun e ↦ ∃ i, ρ i (T e i) < τ) ⊆
      Finset.univ.biUnion (fun i : Fin m => (Finset.univ.filter (fun u : Ω i => ρ i u < τ)).biUnion
        (fun u => Finset.univ.filter (fun e ↦ T e i = u))) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨i, hi⟩ := he
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨i, T e i, hi, rfl⟩
  calc ∑ e ∈ Finset.univ.filter (fun e ↦ ∃ i, ρ i (T e i) < τ), π e
      ≤ ∑ e ∈ Finset.univ.biUnion (fun i : Fin m =>
          (Finset.univ.filter (fun u : Ω i => ρ i u < τ)).biUnion
            (fun u => Finset.univ.filter (fun e ↦ T e i = u))), π e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hπ0 e)
    _ ≤ ∑ i : Fin m, ∑ e ∈ (Finset.univ.filter (fun u : Ω i => ρ i u < τ)).biUnion
            (fun u => Finset.univ.filter (fun e ↦ T e i = u)), π e :=
        RetentionTests.sum_biUnion_le_of_nonneg _ _ _ (fun e => hπ0 e)
    _ ≤ ∑ i : Fin m, ∑ u ∈ Finset.univ.filter (fun u : Ω i => ρ i u < τ),
          ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u), π e := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact RetentionTests.sum_biUnion_le_of_nonneg _ _ _ (fun e => hπ0 e)
    _ ≤ ∑ i : Fin m, ∑ u ∈ Finset.univ.filter (fun u : Ω i => ρ i u < τ), D * τ := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun u hu => ?_))
        have hu' : ρ i u < τ := (Finset.mem_filter.mp hu).2
        exact (hmarg i u).trans (mul_le_mul_of_nonneg_left hu'.le hD)
    _ ≤ ∑ i : Fin m, (Real.exp p * (D * τ)) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        have hDτ : 0 ≤ D * τ := mul_nonneg hD hτ
        refine mul_le_mul_of_nonneg_right ?_ hDτ
        refine le_trans ?_ (hcard i)
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    _ = m * D * Real.exp p * τ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem span_drop_loss {m : ℕ} (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (R : Type) [Fintype R] (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    (K : R → ℕ) {B : ℝ} (hB : 0 ≤ B) (η : ℕ → ℝ) (hη0 : ∀ k, 0 ≤ η k)
    (μ : (i : Fin m) → Ω i → ℝ) (hμ0 : ∀ i u, 0 ≤ μ i u) (hμ1 : ∀ i, ∑ u, μ i u = 1)
    (hbound : ∀ (k : ℕ) (i : Fin m) (u : Ω i),
      ∑ e ∈ Finset.univ.filter (fun e ↦ K e = k ∧ T e i = u), π e ≤ B * η k * μ i u)
    (jdx : ℕ → ℕ) {A : ℝ} (hA : 0 < A)
    (hmass : ∀ (j : ℕ) (s : Finset ℕ), (∀ k ∈ s, jdx k = j) → ∑ k ∈ s, η k ≤ 2 / A)
    (d : ℕ) (drop : (i : Fin m) → Ω i → Finset ℕ) (hdrop : ∀ i u, (drop i u).card ≤ d) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ ∃ i, jdx (K e) ∈ drop i (T e i)), π e ≤
      2 * m * d * B / A := by
  classical
  have _ := hη0
  -- fiber bound
  have hfib : ∀ (i : Fin m) (u : Ω i) (j : ℕ),
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u ∧ jdx (K e) = j), π e ≤
        B * (2 / A) * μ i u := by
    intro i u j
    set S : Finset ℕ := (Finset.univ.image K).filter (fun k => jdx k = j) with hS
    have hsub : Finset.univ.filter (fun e ↦ T e i = u ∧ jdx (K e) = j) =
        S.biUnion (fun k => Finset.univ.filter (fun e ↦ K e = k ∧ T e i = u)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hS,
        Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨K e, ⟨⟨e, rfl⟩, h2⟩, rfl, h1⟩
      · rintro ⟨k, ⟨_, hk⟩, h1, h2⟩
        subst h1
        exact ⟨h2, hk⟩
    rw [hsub]
    refine (RetentionTests.sum_biUnion_le_of_nonneg _ _ _ (fun e => hπ0 e)).trans ?_
    calc ∑ k ∈ S, ∑ e ∈ Finset.univ.filter (fun e ↦ K e = k ∧ T e i = u), π e
        ≤ ∑ k ∈ S, B * η k * μ i u := Finset.sum_le_sum (fun k _ => hbound k i u)
      _ = B * (∑ k ∈ S, η k) * μ i u := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ B * (2 / A) * μ i u := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB) (hμ0 i u)
          exact hmass j S (fun k hk => (Finset.mem_filter.mp hk).2)
  have hsub : Finset.univ.filter (fun e ↦ ∃ i, jdx (K e) ∈ drop i (T e i)) ⊆
      Finset.univ.biUnion (fun i : Fin m => Finset.univ.biUnion (fun u : Ω i =>
        (drop i u).biUnion (fun j =>
          Finset.univ.filter (fun e ↦ T e i = u ∧ jdx (K e) = j)))) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨i, hi⟩ := he
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨i, T e i, jdx (K e), hi, rfl, rfl⟩
  have hnn : 0 ≤ B * (2 / A) := mul_nonneg hB (by positivity)
  calc ∑ e ∈ Finset.univ.filter (fun e ↦ ∃ i, jdx (K e) ∈ drop i (T e i)), π e
      ≤ ∑ e ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.biUnion (fun u : Ω i =>
        (drop i u).biUnion (fun j =>
          Finset.univ.filter (fun e ↦ T e i = u ∧ jdx (K e) = j)))), π e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hπ0 e)
    _ ≤ ∑ i : Fin m, ∑ e ∈ Finset.univ.biUnion (fun u : Ω i =>
        (drop i u).biUnion (fun j =>
          Finset.univ.filter (fun e ↦ T e i = u ∧ jdx (K e) = j))), π e :=
        RetentionTests.sum_biUnion_le_of_nonneg _ _ _ (fun e => hπ0 e)
    _ ≤ ∑ i : Fin m, ∑ u : Ω i, ∑ e ∈ (drop i u).biUnion (fun j =>
          Finset.univ.filter (fun e ↦ T e i = u ∧ jdx (K e) = j)), π e :=
        Finset.sum_le_sum (fun i _ =>
          RetentionTests.sum_biUnion_le_of_nonneg _ _ _ (fun e => hπ0 e))
    _ ≤ ∑ i : Fin m, ∑ u : Ω i, ∑ j ∈ drop i u,
          ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u ∧ jdx (K e) = j), π e :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun u _ =>
          RetentionTests.sum_biUnion_le_of_nonneg _ _ _ (fun e => hπ0 e)))
    _ ≤ ∑ i : Fin m, ∑ u : Ω i, (d : ℝ) * (B * (2 / A) * μ i u) := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun u _ => ?_))
        calc ∑ j ∈ drop i u, ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u ∧ jdx (K e) = j), π e
            ≤ ∑ j ∈ drop i u, B * (2 / A) * μ i u :=
              Finset.sum_le_sum (fun j _ => hfib i u j)
          _ = ((drop i u).card : ℝ) * (B * (2 / A) * μ i u) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (B * (2 / A) * μ i u) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hdrop i u)
                (mul_nonneg hnn (hμ0 i u))
    _ = 2 * m * d * B / A := by
        simp_rw [← Finset.mul_sum, hμ1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end MultilinearJumps

end
