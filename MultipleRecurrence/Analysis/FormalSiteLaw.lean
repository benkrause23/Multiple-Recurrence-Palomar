module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import MultipleRecurrence.Analysis.PairwiseSites

/-! # The joint law of two formal sites with their marks

For the formal sites `y(c) = Y + ∑ c_ℓ Z_ℓ` with independent marks `ξ_c` drawn from a kernel
`κ(y(c), ·)`, the pair `(y(c), ξ_c)`, `(y(c'), ξ_{c'})` for `c ≠ c'` has the product law, and each
`(y(c), ξ_c)` has law `|G|⁻¹ κ(a, s)`. -/

@[expose] public section

universe u v

namespace MultilinearJumps

namespace FormalSiteLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]

theorem xi_sum2 (w : ι → Ξ → ℝ) (hw : ∀ k, ∑ s, w k s = 1) (i j : ι) (hij : i ≠ j) (s s' : Ξ) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ι → Ξ => ξ i = s ∧ ξ j = s'), ∏ k, w k (ξ k) =
      w i s * w j s' := by
  let P : ι → Finset Ξ := fun k => if k = i then {s} else if k = j then {s'} else Finset.univ
  have hF : Finset.univ.filter (fun ξ : ι → Ξ => ξ i = s ∧ ξ j = s') = Fintype.piFinset P := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simp [h1]
      · by_cases hk' : k = j
        · subst hk'; simp [hk, h2]
        · simp [hk, hk']
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h i
      · simpa [hij.symm] using h j
  rw [hF, ← Finset.prod_univ_sum]
  have : ∀ k, ∑ x ∈ P k, w k x =
      (if k = i then w i s else 1) * (if k = j then w j s' else 1) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [P, hij]
    · by_cases hk' : k = j
      · subst hk'; simp [P, hk]
      · simp [P, hk, hk', hw k]
  simp only [this]
  rw [Finset.prod_mul_distrib]
  simp

theorem xi_sum1 (w : ι → Ξ → ℝ) (hw : ∀ k, ∑ s, w k s = 1) (i : ι) (s : Ξ) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ι → Ξ => ξ i = s), ∏ k, w k (ξ k) = w i s := by
  let P : ι → Finset Ξ := fun k => if k = i then {s} else Finset.univ
  have hF : Finset.univ.filter (fun ξ : ι → Ξ => ξ i = s) = Fintype.piFinset P := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P]
    constructor
    · intro h1 k
      by_cases hk : k = i
      · subst hk; simp [h1]
      · simp [hk]
    · intro h
      simpa using h i
  rw [hF, ← Finset.prod_univ_sum]
  have : ∀ k, ∑ x ∈ P k, w k x = (if k = i then w i s else 1) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [P]
    · simp [P, hk, hw k]
  simp only [this]
  simp

end FormalSiteLaw

open FormalSiteLaw

/-- Joint law of two distinct formal sites and their marks. -/
theorem formal_site_pair_law {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {Ξ : Type v} [Fintype Ξ] [DecidableEq Ξ] (κ : G → Ξ → ℝ) (hκ1 : ∀ y, ∑ s, κ y s = 1)
    (c c' : Fin t → Fin 2) (hne : c ≠ c') (a a' : G) (s s' : Ξ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : (G × (Fin t → G)) × ((Fin t → Fin 2) → Ξ) ↦
        ω.1.1 + ∑ l, ((c l : ℕ) • ω.1.2 l) = a ∧ ω.2 c = s ∧
        ω.1.1 + ∑ l, ((c' l : ℕ) • ω.1.2 l) = a' ∧ ω.2 c' = s'),
      ((Fintype.card G : ℝ)⁻¹) ^ (t + 1) *
        ∏ c₀ : Fin t → Fin 2, κ (ω.1.1 + ∑ l, ((c₀ l : ℕ) • ω.1.2 l)) (ω.2 c₀) =
      ((Fintype.card G : ℝ)⁻¹ * κ a s) * ((Fintype.card G : ℝ)⁻¹ * κ a' s') := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hN
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have key : ∀ YZ : G × (Fin t → G),
      (∑ ξ : (Fin t → Fin 2) → Ξ,
        if YZ.1 + ∑ l, ((c l : ℕ) • YZ.2 l) = a ∧ ξ c = s ∧
            YZ.1 + ∑ l, ((c' l : ℕ) • YZ.2 l) = a' ∧ ξ c' = s' then
          N⁻¹ ^ (t + 1) * ∏ c₀ : Fin t → Fin 2,
            κ (YZ.1 + ∑ l, ((c₀ l : ℕ) • YZ.2 l)) (ξ c₀) else 0) =
      if YZ.1 + ∑ l, ((c l : ℕ) • YZ.2 l) = a ∧ YZ.1 + ∑ l, ((c' l : ℕ) • YZ.2 l) = a' then
        N⁻¹ ^ (t + 1) * (κ a s * κ a' s') else 0 := by
    intro YZ
    by_cases h : YZ.1 + ∑ l, ((c l : ℕ) • YZ.2 l) = a ∧
        YZ.1 + ∑ l, ((c' l : ℕ) • YZ.2 l) = a'
    · simp only [h.1, h.2, and_self, ite_true, true_and]
      rw [← Finset.sum_filter, ← Finset.mul_sum,
        xi_sum2 (fun c₀ s => κ (YZ.1 + ∑ l, ((c₀ l : ℕ) • YZ.2 l)) s)
          (fun _ => hκ1 _) c c' hne s s', h.1, h.2]
    · simp only [h, ite_false]
      apply Finset.sum_eq_zero
      intro ξ _
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨h1, _, h2, _⟩
      exact absurd ⟨h1, h2⟩ h
  simp only [key]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_formal_site_pair (G := G) (t := t) (fun l => (c l : ℕ))
    (fun l => (c' l : ℕ)) (fun l => by have := (c l).is_le; omega)
    (fun l => by have := (c' l).is_le; omega)
    (fun h => hne (funext fun l => Fin.ext (congrFun h l))) a a'
  have hcard' : ((Finset.univ.filter (fun YZ : G × (Fin t → G) =>
      YZ.1 + ∑ l, ((c l : ℕ) • YZ.2 l) = a ∧ YZ.1 + ∑ l, ((c' l : ℕ) • YZ.2 l) = a')).card : ℝ)
      = N ^ (t - 1) := by
    rw [hcard]; push_cast; rfl
  have ht : 1 ≤ t := by
    by_contra h0
    have : t = 0 := by omega
    subst this
    exact hne (funext fun l => l.elim0)
  have hNpos : N ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [hN]; exact_mod_cast this.ne'
  rw [hcard']
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : N ^ (t' + 1 + 1) ≠ 0 := pow_ne_zero _ hNpos
  rw [inv_pow]
  field_simp
  ring

/-- Law of a single formal site and its mark. -/
theorem formal_site_law {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {Ξ : Type v} [Fintype Ξ] [DecidableEq Ξ] (κ : G → Ξ → ℝ) (hκ1 : ∀ y, ∑ s, κ y s = 1)
    (c : Fin t → Fin 2) (a : G) (s : Ξ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : (G × (Fin t → G)) × ((Fin t → Fin 2) → Ξ) ↦
        ω.1.1 + ∑ l, ((c l : ℕ) • ω.1.2 l) = a ∧ ω.2 c = s),
      ((Fintype.card G : ℝ)⁻¹) ^ (t + 1) *
        ∏ c₀ : Fin t → Fin 2, κ (ω.1.1 + ∑ l, ((c₀ l : ℕ) • ω.1.2 l)) (ω.2 c₀) =
      (Fintype.card G : ℝ)⁻¹ * κ a s := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hN
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have key : ∀ YZ : G × (Fin t → G),
      (∑ ξ : (Fin t → Fin 2) → Ξ,
        if YZ.1 + ∑ l, ((c l : ℕ) • YZ.2 l) = a ∧ ξ c = s then
          N⁻¹ ^ (t + 1) * ∏ c₀ : Fin t → Fin 2,
            κ (YZ.1 + ∑ l, ((c₀ l : ℕ) • YZ.2 l)) (ξ c₀) else 0) =
      if YZ.1 + ∑ l, ((c l : ℕ) • YZ.2 l) = a then
        N⁻¹ ^ (t + 1) * κ a s else 0 := by
    intro YZ
    by_cases h : YZ.1 + ∑ l, ((c l : ℕ) • YZ.2 l) = a
    · simp only [h, true_and, ite_true]
      rw [← Finset.sum_filter, ← Finset.mul_sum,
        xi_sum1 (fun c₀ s => κ (YZ.1 + ∑ l, ((c₀ l : ℕ) • YZ.2 l)) s)
          (fun _ => hκ1 _) c s, h]
    · simp only [h, false_and, ite_false]
      exact Finset.sum_const_zero
  simp only [key]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun YZ : G × (Fin t → G) =>
      YZ.1 + ∑ l, ((c l : ℕ) • YZ.2 l) = a)).card = Fintype.card G ^ t := by
    have h0 : Fintype.card G ^ t = (Finset.univ : Finset (Fin t → G)).card := by simp
    rw [h0]
    apply Finset.card_nbij' (fun YZ => YZ.2) (fun Z => (a - ∑ l, ((c l : ℕ) • Z l), Z))
    · intro YZ _; simp
    · intro Z _; simp
    · intro YZ hYZ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hYZ
      ext
      · simp only; rw [← hYZ]; abel
      · rfl
    · intro Z _; rfl
  rw [hcard, Nat.cast_pow, ← hN]
  have hNpos : N ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [hN]; exact_mod_cast this.ne'
  rw [inv_pow]
  field_simp
  ring

end MultilinearJumps

end
