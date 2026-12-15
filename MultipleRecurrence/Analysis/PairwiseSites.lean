module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Pairwise independence of formal sites and batch trials

Counting lemmas for the formal sites `Y + ∑ c_ℓ Z_ℓ` (distinct sites are pairwise independent
uniforms), for the two forms `c + Z₁ + v Z₂`, `c + Z₁ + v' Z₂` of a batch, and nonvanishing of
the new `Z''`-coefficients. -/

@[expose] public section

universe u

namespace MultilinearJumps

namespace PairwiseSites

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {t : ℕ}

/-- Extension of a function on `{l // l ≠ l₀}` by `0` at `l₀`. -/
def ext0 (l₀ : Fin t) (w : {l : Fin t // l ≠ l₀} → G) (l : Fin t) : G :=
  if h : l = l₀ then 0 else w ⟨l, h⟩

/-- The sum over the indices other than `l₀`. -/
def rest (l₀ : Fin t) (c : Fin t → ℕ) (Z : Fin t → G) : G :=
  ∑ l ∈ Finset.univ.erase l₀, c l • Z l

omit [Fintype G] [DecidableEq G] in
lemma sum_split (l₀ : Fin t) (c : Fin t → ℕ) (Z : Fin t → G) :
    ∑ l, c l • Z l = c l₀ • Z l₀ + rest l₀ c Z := by
  unfold rest
  exact (Finset.add_sum_erase _ (fun l => c l • Z l) (Finset.mem_univ l₀)).symm

omit [Fintype G] [DecidableEq G] in
lemma rest_update (l₀ : Fin t) (c : Fin t → ℕ) (Z : Fin t → G) (x : G) :
    rest l₀ c (Function.update Z l₀ x) = rest l₀ c Z := by
  unfold rest
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

omit [Fintype G] [DecidableEq G] in
lemma rest_ext0 (l₀ : Fin t) (c : Fin t → ℕ) (Z : Fin t → G) :
    rest l₀ c (ext0 l₀ (fun l => Z l.1)) = rest l₀ c Z := by
  unfold rest
  refine Finset.sum_congr rfl fun l hl => ?_
  have h := Finset.ne_of_mem_erase hl
  simp [ext0, h]

lemma card_key (l₀ : Fin t) (c c' : Fin t → ℕ) (h1 : c l₀ = 1) (h0 : c' l₀ = 0) (a a' : G) :
    (Finset.univ.filter (fun YZ : G × (Fin t → G) =>
        YZ.1 + ∑ l, c l • YZ.2 l = a ∧ YZ.1 + ∑ l, c' l • YZ.2 l = a')).card =
      Fintype.card G ^ (t - 1) := by
  have hcard : Fintype.card ({l : Fin t // l ≠ l₀} → G) = Fintype.card G ^ (t - 1) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_bij' (fun YZ _ => fun l => YZ.2 l.1)
    (fun w _ => (a' - rest l₀ c' (ext0 l₀ w),
      Function.update (ext0 l₀ w) l₀ (a - a' + rest l₀ c' (ext0 l₀ w) - rest l₀ c (ext0 l₀ w))))
    ?_ ?_ ?_ ?_
  · intro YZ _
    exact Finset.mem_univ _
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sum_split l₀ c, sum_split l₀ c', rest_update, rest_update, h1, h0]
    simp only [Function.update_self, one_smul, zero_smul]
    constructor <;> abel
  · rintro ⟨Y, Z⟩ hYZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hYZ
    obtain ⟨e1, e2⟩ := hYZ
    rw [sum_split l₀ c, h1, one_smul] at e1
    rw [sum_split l₀ c', h0, zero_smul, zero_add] at e2
    subst e1 e2
    rw [rest_ext0, rest_ext0]
    refine Prod.ext ?_ ?_
    · simp only
      abel
    · funext l
      by_cases hl : l = l₀
      · subst hl
        simp only [Function.update_self]
        abel
      · simp [ext0, hl]
  · intro w _
    funext l
    simp [ext0, l.2]

end PairwiseSites

theorem card_formal_site_pair {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    (c c' : Fin t → ℕ) (hc : ∀ l, c l ≤ 1) (hc' : ∀ l, c' l ≤ 1) (hne : c ≠ c') (a a' : G) :
    (Finset.univ.filter (fun YZ : G × (Fin t → G) =>
        YZ.1 + ∑ l, c l • YZ.2 l = a ∧ YZ.1 + ∑ l, c' l • YZ.2 l = a')).card =
      Fintype.card G ^ (t - 1) := by
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hne
  have h1 := hc l₀
  have h2 := hc' l₀
  have hcases : (c l₀ = 1 ∧ c' l₀ = 0) ∨ (c l₀ = 0 ∧ c' l₀ = 1) := by omega
  rcases hcases with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact PairwiseSites.card_key l₀ c c' e1 e2 a a'
  · rw [← PairwiseSites.card_key l₀ c' c e2 e1 a' a]
    congr 1
    ext YZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm

theorem card_batch_pair {q : ℕ} [Fact q.Prime] {R : ℕ} (hRq : R < q) (c : ZMod q) {v v' : ℕ}
    (hv : v ≤ R) (hv' : v' ≤ R) (hvv : v ≠ v') (a a' : ZMod q) :
    (Finset.univ.filter (fun Z : ZMod q × ZMod q =>
        c + Z.1 + (v : ZMod q) * Z.2 = a ∧ c + Z.1 + (v' : ZMod q) * Z.2 = a')).card = 1 := by
  have hne : (v : ZMod q) - (v' : ZMod q) ≠ 0 := by
    intro h
    have h' : (v : ZMod q) = (v' : ZMod q) := sub_eq_zero.mp h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h'
    exact hvv h'
  rw [Finset.card_eq_one]
  refine ⟨(a - c - (v : ZMod q) * ((a - a') / ((v : ZMod q) - v')), (a - a') / ((v : ZMod q) - v')),
    ?_⟩
  ext ⟨Z1, Z2⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨e1, e2⟩
    have h2 : Z2 = (a - a') / ((v : ZMod q) - v') := by
      rw [eq_div_iff hne]
      linear_combination e1 - e2
    refine ⟨?_, h2⟩
    rw [← h2]
    linear_combination e1
  · rintro ⟨rfl, rfl⟩
    have key : (a - a') / ((v : ZMod q) - v') * ((v : ZMod q) - v') = a - a' :=
      div_mul_cancel₀ _ hne
    constructor
    · ring
    · linear_combination (-1 : ZMod q) * key

theorem batch_child_coeff_ne {q : ℕ} [Fact q.Prime] {R : ℕ} (hRq : R < q) {β : ℤ} (hβ0 : β ≠ 0)
    (hβq : |β| < q) {v v' : ℕ} (hv1 : 1 ≤ v) (hv : v ≤ R) (hv' : v' ≤ R) :
    (β : ZMod q) * (v : ZMod q) ≠ 0 ∧
      (v ≠ v' → (β : ZMod q) * (v : ZMod q) ≠ (β : ZMod q) * (v' : ZMod q)) := by
  have _ := hv'
  have hβ : (β : ZMod q) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact hβ0 (Int.eq_zero_of_abs_lt_dvd h hβq)
  have hvne : (v : ZMod q) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  refine ⟨mul_ne_zero hβ hvne, fun hvv h => ?_⟩
  have h' : (v : ZMod q) = (v' : ZMod q) := mul_left_cancel₀ hβ h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h'
  exact hvv h'

end MultilinearJumps

end
