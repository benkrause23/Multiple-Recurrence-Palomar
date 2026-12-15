module

public import MultipleRecurrence.Analysis.DescentSites
public import MultipleRecurrence.Analysis.DescentFactors
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The evaluated site of a child in the descent

The evaluated site of the child `y(c) + (b_a - b_i) n_v` equals the parent's site plus
`(b_a - b_i) n_v` modulo `q` (source lines 811–816), when all denominators are invertible. -/

@[expose] public section

namespace MultilinearJumps.Descent

variable {t A m : ℕ}

namespace SiteChild

theorem den_div_ok (q : ℕ) [Fact q.Prime] (x : ℚ) (n : ℤ) (hx : ((x.den : ℕ) : ZMod q) ≠ 0)
    (hn : (n : ZMod q) ≠ 0) : (((x / (n : ℚ)).den : ℕ) : ZMod q) ≠ 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have h1 : x / (n : ℚ) = Rat.divInt x.num ((x.den : ℤ) * n) := by
    rw [Rat.divInt_eq_div]
    have : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    push_cast
    conv_lhs => rw [← Rat.num_div_den x]
    field_simp
  have h2 := Rat.den_dvd x.num ((x.den : ℤ) * n)
  rw [← h1] at h2
  have h3 := map_dvd (Int.castRingHom (ZMod q)) h2
  intro h0
  have h4 : (((x / (n : ℚ)).den : ℤ) : ZMod q) = 0 := by exact_mod_cast h0
  simp only [eq_intCast, h4] at h3
  have h5 := zero_dvd_iff.mp h3
  push_cast at h5
  rcases mul_eq_zero.mp h5 with h | h
  · exact hx h
  · exact hn h

theorem ok_of_dvd (q : ℕ) [Fact q.Prime] (r a b : ℚ) (h : r.den ∣ a.den * b.den)
    (ha : ((a.den : ℕ) : ZMod q) ≠ 0) (hb : ((b.den : ℕ) : ZMod q) ≠ 0) :
    ((r.den : ℕ) : ZMod q) ≠ 0 := by
  have h3 := Nat.cast_dvd_cast (α := ZMod q) h
  intro h0
  rw [h0] at h3
  have h5 := zero_dvd_iff.mp h3
  rw [Nat.cast_mul] at h5
  rcases mul_eq_zero.mp h5 with h | h
  · exact ha h
  · exact hb h

theorem cast_mul_factor (q : ℕ) [Fact q.Prime] (b : Fin m → ℤ) (i a : Fin m) (x : ℚ)
    (hx : ((x.den : ℕ) : ZMod q) ≠ 0) (o : Option (Fin m))
    :
    (∀ a', o = some a' → ((b a' - b i : ℤ) : ZMod q) ≠ 0) →
    ((x * factor b i a o : ℚ) : ZMod q) = (x : ZMod q) - ((b a - b i : ℤ) : ZMod q) *
      (match o with
        | none => 0
        | some a' => (x : ZMod q) / ((b a' - b i : ℤ) : ZMod q)) := by
  intro ho
  cases o with
  | none => simp [factor]
  | some a' =>
    have hb := ho a' rfl
    have hd := den_div_ok q x (b a' - b i) hx hb
    have e : x * factor b i a (some a') =
        x - ((b a - b i : ℤ) : ℚ) * (x / ((b a' - b i : ℤ) : ℚ)) := by
      simp only [factor]; ring
    have hden1 : ((((b a - b i : ℤ) : ℚ).den : ℕ) : ZMod q) ≠ 0 := by simp
    have hm : ((((b a - b i : ℤ) : ℚ) * (x / ((b a' - b i : ℤ) : ℚ))).den : ZMod q) ≠ 0 := by
      have := Rat.mul_den_dvd (((b a - b i : ℤ) : ℚ)) (x / ((b a' - b i : ℤ) : ℚ))
      have h3 := Nat.cast_dvd_cast (α := ZMod q) this
      intro h0
      rw [h0] at h3
      have h5 := zero_dvd_iff.mp h3
      simp only [Rat.den_intCast, one_mul] at h5
      exact hd h5
    rw [e, Rat.cast_sub_of_ne_zero hx hm, Rat.cast_mul_of_ne_zero hden1 hd,
      Rat.cast_div_of_ne_zero hx (by rw [Rat.num_intCast]; exact hb)]
    simp only [Rat.cast_intCast]

theorem den_mul_factor_ok (q : ℕ) [Fact q.Prime] (b : Fin m → ℤ) (i a : Fin m) (x : ℚ)
    (hx : ((x.den : ℕ) : ZMod q) ≠ 0) (o : Option (Fin m))
    (ho : ∀ a', o = some a' → ((b a' - b i : ℤ) : ZMod q) ≠ 0) :
    (((x * factor b i a o).den : ℕ) : ZMod q) ≠ 0 := by
  cases o with
  | none => simpa [factor] using hx
  | some a' =>
    have hb := ho a' rfl
    have hd := den_div_ok q x (b a' - b i) hx hb
    have e : x * factor b i a (some a') =
        x - ((b a - b i : ℤ) : ℚ) * (x / ((b a' - b i : ℤ) : ℚ)) := by
      simp only [factor]; ring
    have hm : ((((b a - b i : ℤ) : ℚ) * (x / ((b a' - b i : ℤ) : ℚ))).den : ZMod q) ≠ 0 := by
      refine ok_of_dvd q _ _ _ (Rat.mul_den_dvd _ _) (by simp) hd
    rw [e]
    exact ok_of_dvd q _ _ _ (Rat.sub_den_dvd _ _) hx hm

theorem owner_ne (q : ℕ) [Fact q.Prime] (b : Fin m → ℤ)
    (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q) (i a' : Fin m) (h : a' ∈ others i) :
    ((b a' - b i : ℤ) : ZMod q) ≠ 0 := by
  have h' : a' ≠ i := by
    have : a' ∈ Finset.univ.erase i := by simpa [others] using h
    exact (Finset.mem_erase.mp this).1
  obtain ⟨h1, h2⟩ := hbq a' i h'
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have := Int.eq_zero_of_abs_lt_dvd h0 h2
  exact h1 (by omega)

end SiteChild

open SiteChild in
theorem site_child (q : ℕ) [Fact q.Prime] (b : Fin m → ℤ)
    (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q) (c : FormalVec t A) (i a : Fin m)
    (hai : a ≠ i) (z₁ z₂ : Fin A) (hz : z₁ ≠ z₂) (hz₁ : c.aux z₁ = 0) (hz₂ : c.aux z₂ = 0) (v : ℕ)
    (hden : (∀ l, (((c.prim l).den : ℕ) : ZMod q) ≠ 0) ∧ ∀ l, (((c.aux l).den : ℕ) : ZMod q) ≠ 0)
    (Y : ZMod q) (Z : Fin t → ZMod q) (Zaux : Fin A → ZMod q) :
    site q (child b c i a z₁ z₂ v) Y Z Zaux =
      site q c Y Z Zaux + ((b a - b i : ℤ) : ZMod q) *
        (npar q b c i Z Zaux + Zaux z₁ + (v : ZMod q) * Zaux z₂) := by
  have _ := hai
  have _ := hz
  have _ := hz₁
  have _ := hz₂
  set β : ZMod q := ((b a - b i : ℤ) : ZMod q) with hβ
  have hprim : ∑ l, ((child b c i a z₁ z₂ v).prim l : ZMod q) * Z l =
      ∑ l, (c.prim l : ZMod q) * Z l - β * ∑ l, match primOwner c i l with
        | none => 0
        | some a' => (c.prim l : ZMod q) * Z l / ((b a' - b i : ℤ) : ZMod q) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := cast_mul_factor q b i a (c.prim l) (hden.1 l) (primOwner c i l)
      (fun a' h' => owner_ne q b hbq i a' (Factors.primOwner_mem c i l a' h'))
    change ((c.prim l * factor b i a (primOwner c i l) : ℚ) : ZMod q) * Z l = _
    rw [h]
    generalize primOwner c i l = o
    cases o
    · simp
    · simp [mul_div_assoc, hβ]; ring
  have haux : ∑ l, ((child b c i a z₁ z₂ v).aux l : ZMod q) * Zaux l =
      ∑ l, (c.aux l : ZMod q) * Zaux l - β * ∑ l, (match auxOwner c i l with
        | none => 0
        | some a' => (c.aux l : ZMod q) * Zaux l / ((b a' - b i : ℤ) : ZMod q)) +
      β * Zaux z₁ + β * (v : ZMod q) * Zaux z₂ := by
    have key : ∀ l, ((child b c i a z₁ z₂ v).aux l : ZMod q) * Zaux l =
        ((c.aux l : ZMod q) * Zaux l - β * (match auxOwner c i l with
        | none => 0
        | some a' => (c.aux l : ZMod q) * Zaux l / ((b a' - b i : ℤ) : ZMod q))) +
        ((if l = z₁ then β * Zaux z₁ else 0) +
          (if l = z₂ then β * (v : ZMod q) * Zaux z₂ else 0)) := by
      intro l
      have hho : ∀ a', auxOwner c i l = some a' → ((b a' - b i : ℤ) : ZMod q) ≠ 0 :=
        fun a' h' => owner_ne q b hbq i a' (Factors.auxOwner_mem c i l a' h')
      have h := cast_mul_factor q b i a (c.aux l) (hden.2 l) (auxOwner c i l) hho
      have hd1 := den_mul_factor_ok q b i a (c.aux l) (hden.2 l) (auxOwner c i l) hho
      have hi1 : ((((if l = z₁ then ((b a - b i : ℤ) : ℚ) else 0) : ℚ).den : ℕ) : ZMod q) ≠ 0 := by
        split_ifs <;> simp
      have hi2 : ((((if l = z₂ then ((b a - b i : ℤ) : ℚ) * v else 0) : ℚ).den : ℕ) :
          ZMod q) ≠ 0 := by
        split_ifs
        · exact ok_of_dvd q _ _ _ (Rat.mul_den_dvd _ _) (by simp) (by simp)
        · simp
      have hs : (((c.aux l * factor b i a (auxOwner c i l) +
          (if l = z₁ then ((b a - b i : ℤ) : ℚ) else 0)).den : ℕ) : ZMod q) ≠ 0 :=
        ok_of_dvd q _ _ _ (Rat.add_den_dvd _ _) hd1 hi1
      change (((c.aux l * factor b i a (auxOwner c i l) +
          (if l = z₁ then ((b a - b i : ℤ) : ℚ) else 0) +
          (if l = z₂ then ((b a - b i : ℤ) : ℚ) * v else 0) : ℚ) : ZMod q)) * Zaux l = _
      rw [Rat.cast_add_of_ne_zero hs hi2, Rat.cast_add_of_ne_zero hd1 hi1, h]
      have e1 : (((if l = z₁ then ((b a - b i : ℤ) : ℚ) else 0) : ℚ) : ZMod q) =
          if l = z₁ then β else 0 := by
        split_ifs <;> simp only [Rat.cast_intCast, Rat.cast_zero, hβ]
      have e2 : (((if l = z₂ then ((b a - b i : ℤ) : ℚ) * v else 0) : ℚ) : ZMod q) =
          if l = z₂ then β * (v : ZMod q) else 0 := by
        split_ifs
        · rw [Rat.cast_mul_of_ne_zero (by simp) (by simp)]
          simp only [Rat.cast_intCast, Rat.cast_natCast, hβ]
        · simp
      rw [e1, e2]
      generalize auxOwner c i l = o
      split_ifs <;> subst_vars <;> cases o <;> simp [mul_div_assoc, hβ] <;> ring
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hn : npar q b c i Z Zaux = -((∑ l, match primOwner c i l with
      | none => 0
      | some a' => (c.prim l : ZMod q) * Z l / ((b a' - b i : ℤ) : ZMod q)) +
      ∑ l, match auxOwner c i l with
      | none => 0
      | some a' => (c.aux l : ZMod q) * Zaux l / ((b a' - b i : ℤ) : ZMod q)) := rfl
  rw [hn]
  unfold site
  rw [hprim, haux]
  ring

end MultilinearJumps.Descent

end
