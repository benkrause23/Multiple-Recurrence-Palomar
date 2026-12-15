module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Pi

/-! # The translation set
Second step of Lemma `localap`: a counting argument produces a tuple `c` and a large set `X ⊆ B`
of translations such that `c - b` is a good tuple for every `b ∈ X`, and two good translates of
an empirical mean differ from each other by at most `2 ε |K|^{1/p₀}` in `ℓ^{p₀}`. -/

@[expose] public section

open Pointwise

universe u

namespace MultilinearJumps

namespace TranslationSet

lemma lp_root_le {p₀ : ℕ} (hp : 1 ≤ p₀) {S ε M : ℝ} (hS : 0 ≤ S) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (h : S ≤ ε ^ p₀ * M) : S ^ (1 / (p₀ : ℝ)) ≤ ε * M ^ (1 / (p₀ : ℝ)) := by
  have hp0 : p₀ ≠ 0 := by omega
  calc S ^ (1 / (p₀ : ℝ)) ≤ (ε ^ p₀ * M) ^ (1 / (p₀ : ℝ)) :=
        Real.rpow_le_rpow hS h (by positivity)
    _ = ε * M ^ (1 / (p₀ : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hM, one_div, Real.pow_rpow_inv_natCast hε hp0]

end TranslationSet

set_option linter.unusedFintypeInType false in
theorem exists_translation_set {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {k : ℕ}
    (A₂ B : Finset G) (hA₂ : A₂.Nonempty) (hB : B.Nonempty) (good : Finset (Fin k → G))
    (hgood : good ⊆ Fintype.piFinset fun _ ↦ A₂)
    (hcard : ((A₂.card ^ k : ℕ) : ℝ) / 2 ≤ good.card) {S' q : ℝ}
    (hsum : ((A₂ + B).card : ℝ) ≤ 2 * S') (hdens : Real.exp (-q) * S' ≤ A₂.card) :
    ∃ c : Fin k → G, ∃ X ⊆ B, (2 * Real.exp q) ^ (-(k : ℝ)) / 2 * B.card ≤ X.card ∧
      ∀ b ∈ X, (fun i ↦ c i - b) ∈ good := by
  classical
  set P : Finset ((Fin k → G) × G) := good ×ˢ B with hP
  set T : Finset (Fin k → G) := Fintype.piFinset fun _ ↦ (A₂ + B) with hT
  set f : (Fin k → G) × G → (Fin k → G) := fun p i ↦ p.1 i + p.2 with hf
  have hmaps : ∀ p ∈ P, f p ∈ T := by
    intro p hp
    rw [hP, Finset.mem_product] at hp
    rw [hT, Fintype.mem_piFinset]
    intro i
    have h1 := Fintype.mem_piFinset.mp (hgood hp.1) i
    exact Finset.add_mem_add h1 hp.2
  have hAB : (A₂ + B).Nonempty := hA₂.add hB
  have hTcard : T.card = (A₂ + B).card ^ k := by
    rw [hT, Fintype.card_piFinset]; simp
  have hTne : T.Nonempty := ⟨fun _ ↦ hAB.choose, by
    rw [hT, Fintype.mem_piFinset]; intro i; exact hAB.choose_spec⟩
  have hnpos : (0 : ℝ) < (A₂ + B).card := by exact_mod_cast hAB.card_pos
  have hmpos : (0 : ℝ) < A₂.card := by exact_mod_cast hA₂.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTne.card_pos
  have hPcard : (P.card : ℝ) = good.card * B.card := by
    rw [hP, Finset.card_product]; push_cast; ring
  obtain ⟨c, hcT, hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := P) (t := T) (f := f) (b := (P.card : ℝ) / T.card) hmaps hTne (by
      rw [nsmul_eq_mul]
      have : (T.card : ℝ) * ((P.card : ℝ) / T.card) = P.card := by field_simp
      exact_mod_cast this.le)
  refine ⟨c, B.filter (fun b ↦ (fun i ↦ c i - b) ∈ good), Finset.filter_subset _ _, ?_, ?_⟩
  · have hfib : ((P.filter fun x ↦ f x = c).card : ℝ) ≤
        ((B.filter (fun b ↦ (fun i ↦ c i - b) ∈ good)).card : ℕ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn Prod.snd ?_ ?_)
      · intro p hp
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, hP, Finset.mem_product] at hp
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        refine ⟨hp.1.2, ?_⟩
        have : (fun i ↦ c i - p.2) = p.1 := by
          funext i; rw [← hp.2]; simp [hf]
        rw [this]; exact hp.1.1
      · intro p hp q hq hpq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
        have h2 : p.2 = q.2 := hpq
        refine Prod.ext ?_ h2
        funext i
        have e1 := congrFun hp.2 i
        have e2 := congrFun hq.2 i
        simp only [hf] at e1 e2
        rw [h2] at e1
        simpa using e1.trans e2.symm
    refine le_trans ?_ (le_trans hc hfib)
    -- numerics
    have hdens' : S' ≤ Real.exp q * A₂.card := by
      have := mul_le_mul_of_nonneg_left hdens (Real.exp_pos q).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    have hn : ((A₂ + B).card : ℝ) ≤ 2 * Real.exp q * A₂.card := by nlinarith
    have hnk : ((A₂ + B).card : ℝ) ^ k ≤ (2 * Real.exp q * A₂.card) ^ k :=
      pow_le_pow_left₀ hnpos.le hn k
    have hTc : (T.card : ℝ) = ((A₂ + B).card : ℝ) ^ k := by rw [hTcard]; push_cast; rfl
    have hepos : 0 < 2 * Real.exp q := by positivity
    have hrp : (2 * Real.exp q) ^ (-(k : ℝ)) = ((2 * Real.exp q) ^ k)⁻¹ := by
      rw [Real.rpow_neg hepos.le, Real.rpow_natCast]
    rw [hrp, hPcard, hTc]
    have hgc : (A₂.card : ℝ) ^ k / 2 ≤ good.card := by exact_mod_cast hcard
    have hBnn : (0 : ℝ) ≤ B.card := by positivity
    have hden : (0 : ℝ) < (2 * Real.exp q * A₂.card) ^ k := by positivity
    calc ((2 * Real.exp q) ^ k)⁻¹ / 2 * B.card
        = ((A₂.card : ℝ) ^ k / 2 * B.card) / (2 * Real.exp q * A₂.card) ^ k := by
          rw [mul_pow, mul_pow]
          have : (A₂.card : ℝ) ^ k ≠ 0 := by positivity
          have : (2 * Real.exp q) ^ k ≠ 0 := by positivity
          field_simp
          ring
      _ ≤ (good.card * B.card) / (2 * Real.exp q * A₂.card) ^ k := by
          gcongr
      _ ≤ (good.card * B.card) / ((A₂ + B).card : ℝ) ^ k := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hnk
  · intro b hb
    exact (Finset.mem_filter.mp hb).2

theorem translation_bound_of_good {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k p₀ : ℕ} (hp : 1 ≤ p₀) (K : Finset G) (F : G → ℝ) (c : Fin k → G) {ε : ℝ} (hε : 0 ≤ ε)
    (b b' : G)
    (hb : ∑ x, |(k : ℝ)⁻¹ * ∑ j, (if x - (c j - b) ∈ K then (1 : ℝ) else 0) - F x| ^ p₀ ≤
      ε ^ p₀ * K.card)
    (hb' : ∑ x, |(k : ℝ)⁻¹ * ∑ j, (if x - (c j - b') ∈ K then (1 : ℝ) else 0) - F x| ^ p₀ ≤
      ε ^ p₀ * K.card) :
    ∑ x, |F (x + (b' - b)) - F x| ^ p₀ ≤ (2 * ε) ^ p₀ * K.card := by
  classical
  set E : G → ℝ := fun x ↦ (k : ℝ)⁻¹ * ∑ j, (if x - (c j - b') ∈ K then (1 : ℝ) else 0) with hE
  set d : G := b' - b with hd
  have hb2 : ∑ x, |E x - F (x + d)| ^ p₀ ≤ ε ^ p₀ * K.card := by
    have := (Equiv.sum_comp (Equiv.addRight d)
      (fun x ↦ |(k : ℝ)⁻¹ * ∑ j, (if x - (c j - b) ∈ K then (1 : ℝ) else 0) - F x| ^ p₀)).le.trans
      hb
    -- `this` is the shifted sum
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.coe_addRight, hE]
    have e : ∀ j, x + d - (c j - b) = x - (c j - b') := fun j ↦ by simp only [hd]; abel
    simp only [e]
  have hp0 : (1 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp
  have hKnn : (0 : ℝ) ≤ K.card := by positivity
  have hsr : ∀ v : G → ℝ, ∑ x, |v x| ^ p₀ = ∑ x, |v x| ^ (p₀ : ℝ) := fun v ↦ by
    simp [Real.rpow_natCast]
  have hmink := Real.Lp_add_le (Finset.univ : Finset G) (fun x ↦ E x - F x)
    (fun x ↦ -(E x - F (x + d))) hp0
  have hsum_eq : ∀ x, (E x - F x) + -(E x - F (x + d)) = F (x + d) - F x := fun x ↦ by ring
  simp only [hsum_eq, abs_neg] at hmink
  rw [← hsr (fun x ↦ F (x + d) - F x), ← hsr (fun x ↦ E x - F x),
    ← hsr (fun x ↦ E x - F (x + d))] at hmink
  have h1 := TranslationSet.lp_root_le hp (S := ∑ x, |E x - F x| ^ p₀) (Finset.sum_nonneg
    fun x _ ↦ by positivity) hε hKnn hb'
  have h2 := TranslationSet.lp_root_le hp (S := ∑ x, |E x - F (x + d)| ^ p₀) (Finset.sum_nonneg
    fun x _ ↦ by positivity) hε hKnn hb2
  have hS : 0 ≤ ∑ x, |F (x + d) - F x| ^ p₀ := Finset.sum_nonneg fun x _ ↦ by positivity
  have h3 : (∑ x, |F (x + d) - F x| ^ p₀) ^ (1 / (p₀ : ℝ)) ≤
      2 * ε * (K.card : ℝ) ^ (1 / (p₀ : ℝ)) := by
    linarith
  have h4 := Real.rpow_le_rpow (by positivity) h3 (show (0 : ℝ) ≤ p₀ by positivity)
  rw [← Real.rpow_mul hS, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast,
    ← Real.rpow_mul hKnn, inv_mul_cancel₀ (by positivity), Real.rpow_one] at h4
  exact h4

end MultilinearJumps

end
