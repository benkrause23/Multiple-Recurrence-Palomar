module

public import MultipleRecurrence.Analysis.DescentTree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp

/-! # Coefficient denominators are invertible modulo `q`

Section 8, proof of Theorem 8.1 (source lines 811–816): "The denominators are invertible modulo `q`
by the choice of `q`". Every possible coefficient value, i.e. every element of `valSet`, has a
denominator not divisible by the prime `q`, where `q > |b_a - b_i|` for `a ≠ i`. -/

@[expose] public section

namespace MultilinearJumps.Descent

variable {t A m : ℕ}

namespace Denominators

/-- A rational whose denominator is not divisible by `q`. -/
private def Good (q : ℕ) (x : ℚ) : Prop := ¬ q ∣ x.den

private lemma good_mul {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : Good q x) (hy : Good q y) :
    Good q (x * y) := by
  intro h
  rcases (hq.dvd_mul).1 (h.trans (Rat.mul_den_dvd x y)) with h | h
  · exact hx h
  · exact hy h

private lemma good_int (q : ℕ) (hq : q.Prime) (z : ℤ) : Good q (z : ℚ) := by
  simp [Good, hq.one_lt.ne', Nat.dvd_one]

private lemma good_one (q : ℕ) (hq : q.Prime) : Good q 1 := by
  simpa using good_int q hq 1

private lemma good_div {q : ℕ} (β β' : ℤ) (h0 : β' ≠ 0) (hlt : |β'| < q) :
    Good q (1 - (β : ℚ) / (β' : ℚ)) := by
  have hx : (1 - (β : ℚ) / (β' : ℚ)) = Rat.divInt (β' - β) β' := by
    have h0' : (β' : ℚ) ≠ 0 := by exact_mod_cast h0
    rw [Rat.divInt_eq_div]
    push_cast
    field_simp
  rw [Good, hx]
  intro hd
  have h1 : (q : ℤ) ∣ β' := (Int.natCast_dvd_natCast.2 hd).trans (Rat.den_dvd (β' - β) β')
  have h3 : 0 < |β'| := abs_pos.2 h0
  have h4 := Int.le_of_dvd h3 ((dvd_abs _ _).2 h1)
  exact absurd h4 (not_le.2 hlt)

end Denominators

open Denominators in
theorem valSet_den_ne_zero (q : ℕ) [Fact q.Prime] (b : Fin m → ℤ)
    (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q) (R ℓ : ℕ) (x : ℚ)
    (hx : x ∈ valSet b R ℓ) : ((x.den : ℕ) : ZMod q) ≠ 0 := by
  have hq : q.Prime := Fact.out
  rw [Ne, ZMod.natCast_eq_zero_iff]
  have hfac : ∀ y ∈ allFactors b, Good q y := by
    intro y hy
    simp only [allFactors, factorSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_image, Finset.mem_erase, ne_eq] at hy
    obtain ⟨i, a, rfl | ⟨a', ha', rfl⟩⟩ := hy
    · exact good_one q hq
    · obtain ⟨h1, h2⟩ := hbq a' i ha'.1
      exact good_div _ _ (sub_ne_zero.2 h1) h2
  have hprod : ∀ n, ∀ y ∈ factorProds b n, Good q y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simp only [factorProds, Finset.mem_singleton] at hy
      subst hy; exact good_one q hq
    | succ n ih =>
      intro y hy
      simp only [factorProds, Finset.mem_union] at hy
      rcases hy with hy | hy
      · exact ih y hy
      · obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_mul.1 hy
        exact good_mul hq (ih u hu) (hfac w hw)
  have hinit : ∀ y ∈ initVals b R, Good q y := by
    intro y hy
    simp only [initVals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hy
    rcases hy with (rfl | rfl) | ⟨i, a, v, -, rfl⟩
    · simpa using good_int q hq 0
    · exact good_one q hq
    · have := good_int q hq ((b a - b i) * (v : ℤ))
      simpa using this
  obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_mul.1 hx
  exact good_mul hq (hinit u hu) (hprod ℓ w hw)

end MultilinearJumps.Descent

end
