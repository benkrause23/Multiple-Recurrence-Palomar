module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MultipleRecurrence.Analysis.EdgeMasses
public import MultipleRecurrence.Analysis.RetentionTests

/-! # Incident mass at a marked site
The total edge mass meeting a marked site `(i, y, u)` is at most `D q⁻¹ h_{i,u}(y)`. -/

@[expose] public section

namespace MultilinearJumps

theorem marked_site_incident_mass {m : ℕ} (b : Fin m → ℤ) (Ω : Fin m → Type)
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (q : ℕ) [NeZero q]
    (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y)
    (hh1 : ∀ i y, ∑ u, h i u y = 1)
    (R : Type) [Fintype R] (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    {D : ℝ} (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (i : Fin m) (y : ZMod q) (u : Ω i) :
    let 𝔞 : ZMod q → ZMod q → ((i : Fin m) → Ω i) → ℝ := fun x n τ ↦
      (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n)
    let ν : ((i : Fin m) → Ω i) → ℝ := fun τ ↦ ∑ x, ∑ n, 𝔞 x n τ
    let πt : R → ZMod q → ZMod q → ℝ := fun e x n ↦ π e * 𝔞 x n (T e) / ν (T e)
    ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u),
        ∑ x : ZMod q, ∑ n ∈ Finset.univ.filter (fun n : ZMod q ↦ x + (b i : ZMod q) * n = y),
          πt e x n ≤ D * ((q : ℝ)⁻¹ * h i u y) := by
  classical
  intro 𝔞 ν πt
  have hfib := (edge_mass_properties b Ω q h hh0 hh1 R π hπ0 T hD hπD).2.1
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  -- bound at a single (x, n) with x + b n = y
  have key : ∀ x n : ZMod q, x + (b i : ZMod q) * n = y →
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u), πt e x n ≤
        D * ((q : ℝ)⁻¹ ^ 2 * h i u y) := by
    intro x n hxn
    have h1 : ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u), πt e x n =
        ∑ τ ∈ Finset.univ.filter (fun τ : (a : Fin m) → Ω a ↦ τ i = u),
          ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), πt e x n := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := T)
        (s := Finset.univ.filter (fun e ↦ T e i = u))
        (t := Finset.univ.filter (fun τ : (a : Fin m) → Ω a ↦ τ i = u))]
      · refine Finset.sum_congr rfl fun τ hτ => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e
        have : τ i = u := (Finset.mem_filter.1 hτ).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨this, rfl⟩
      · intro e he
        simpa using he
    rw [h1]
    calc _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : (a : Fin m) → Ω a ↦ τ i = u), D * 𝔞 x n τ :=
          Finset.sum_le_sum fun τ _ => hfib x n τ
      _ = D * ((q : ℝ)⁻¹ ^ 2 *
          ∑ τ ∈ Finset.univ.filter (fun τ : (a : Fin m) → Ω a ↦ τ i = u),
            ∏ a, h a (τ a) (x + (b a : ZMod q) * n)) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
      _ = _ := by
          have := RetentionTests.sum_filter_prod_eq Ω
            (fun a v => h a v (x + (b a : ZMod q) * n)) (fun a => hh1 a _) i u
          rw [this, hxn]
  have hsw : ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u),
        ∑ x : ZMod q, ∑ n ∈ Finset.univ.filter (fun n : ZMod q ↦ x + (b i : ZMod q) * n = y),
          πt e x n =
      ∑ x : ZMod q, ∑ n ∈ Finset.univ.filter (fun n : ZMod q ↦ x + (b i : ZMod q) * n = y),
        ∑ e ∈ Finset.univ.filter (fun e ↦ T e i = u), πt e x n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [hsw]
  calc _ ≤ ∑ x : ZMod q, ∑ n ∈ Finset.univ.filter (fun n : ZMod q ↦ x + (b i : ZMod q) * n = y),
        D * ((q : ℝ)⁻¹ ^ 2 * h i u y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun n hn =>
          key x n (Finset.mem_filter.1 hn).2
    _ = ∑ x : ZMod q, ∑ n : ZMod q,
        if x + (b i : ZMod q) * n = y then D * ((q : ℝ)⁻¹ ^ 2 * h i u y) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ n : ZMod q, ∑ x : ZMod q,
        if x + (b i : ZMod q) * n = y then D * ((q : ℝ)⁻¹ ^ 2 * h i u y) else 0 :=
        Finset.sum_comm
    _ = ∑ n : ZMod q, D * ((q : ℝ)⁻¹ ^ 2 * h i u y) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_eq_single (y - (b i : ZMod q) * n)]
        · simp
        · intro x _ hx
          have hc : ¬ x + (b i : ZMod q) * n = y := by
            intro hc; apply hx; rw [← hc]; ring
          simp [hc]
        · simp
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp

end MultilinearJumps

end
