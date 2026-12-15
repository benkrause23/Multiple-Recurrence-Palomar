module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import MultipleRecurrence.Basecase.Local
public import MultipleRecurrence.Analysis.BasecaseSetupFacts
public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Tests.Products
public import MultipleRecurrence.Tests.Basic

/-! # Minorization by torus tests

`torus_bound_of_comp`: the comparison hypothesis, tested against the torus test
`min 1 (max 0 ((1 - d_z/ω)/t))` (a Lipschitz function of the frequencies `Ω`, hence a nilsequence
by `torus_mem_Nils`), gives `E_{s∈S}(f-g)(z+s) ≤ η/100` on every regular Bohr set of bounded rank
and width (paper L1267-L1271). Helpers live in `W55B.Torus`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct
open scoped BigOperators

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]
namespace W55B
namespace Torus
open scoped Real

/-- `x ↦ ‖1 - e(x)‖` on the circle. -/
noncomputable def cU (x : UnitAddCircle) : ℝ := ‖(1 : ℂ) - ((AddCircle.toCircle x : Circle) : ℂ)‖

lemma cU_lipschitz (x y : UnitAddCircle) : |cU x - cU y| ≤ 2 * π * dist x y := by
  set u : ℂ := ((AddCircle.toCircle x : Circle) : ℂ) with hu
  set w : ℂ := ((AddCircle.toCircle y : Circle) : ℂ) with hw
  have h1 : |cU x - cU y| ≤ ‖u - w‖ := by
    unfold cU
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (1 : ℂ) - u - (1 - w) = -(u - w) by ring, norm_neg]
  refine h1.trans ?_
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (x - y)
  have hxy : x = y + (x - y) := by abel
  have hmul : ((AddCircle.toCircle x : Circle) : ℂ) - ((AddCircle.toCircle y : Circle) : ℂ) =
      ((AddCircle.toCircle y : Circle) : ℂ) *
        (((AddCircle.toCircle (x - y) : Circle) : ℂ) - 1) := by
    conv_lhs => rw [hxy]
    rw [AddCircle.toCircle_add, Circle.coe_mul]
    ring
  rw [hmul, norm_mul, Circle.norm_coe, one_mul]
  have hd : dist x y = |a - round a| := by
    rw [dist_eq_norm, ← ha]
    exact UnitAddCircle.norm_eq
  have hval : ((AddCircle.toCircle (x - y) : Circle) : ℂ) =
      Complex.exp (Complex.I * ((2 * π * (a - round a) : ℝ) : ℂ)) := by
    rw [← ha]
    show ((AddCircle.toCircle (a : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have : (2 * π / 1 * a : ℝ) = 2 * π * (a - round a) + (round a : ℤ) * (2 * π) := by ring
    rw [this]
    push_cast
    rw [mul_comm Complex.I]
    rw [add_mul, Complex.exp_add]
    have h : Complex.exp (((round a : ℤ) : ℂ) * (2 * ↑π) * Complex.I) = 1 := by
      rw [mul_assoc]; exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h, mul_one]
  rw [hval, hd]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * (a - round a))
  refine this.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]


lemma cU_toAddCircle {N : ℕ} [NeZero N] (a : ZMod N) :
    cU (ZMod.toAddCircle a) = ‖(1 : ℂ) - Bohr.psi a‖ := by
  unfold cU
  have : ((AddCircle.toCircle (ZMod.toAddCircle a) : Circle) : ℂ) = Bohr.psi a := by
    have h := ZMod.toCircle_apply a
    unfold Bohr.psi
    rw [← h]
    rfl
  rw [this]

/-- Clamped affine function. -/
noncomputable def G (ω t r : ℝ) : ℝ := min 1 (max 0 ((1 - r / ω) / t))

lemma G_nonneg (ω t r : ℝ) : 0 ≤ G ω t r := le_min zero_le_one (le_max_left _ _)
lemma G_le_one (ω t r : ℝ) : G ω t r ≤ 1 := min_le_left _ _

lemma G_lip {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (r r' : ℝ) :
    |G ω t r - G ω t r'| ≤ |r - r'| / (ω * t) := by
  have hl : LipschitzWith 1 (fun u : ℝ => min 1 (max 0 u)) :=
    (LipschitzWith.id.const_max 0).const_min 1
  have h := hl.dist_le_mul ((1 - r / ω) / t) ((1 - r' / ω) / t)
  rw [Real.dist_eq, Real.dist_eq] at h
  have e : (1 - r / ω) / t - (1 - r' / ω) / t = -((r - r') / (ω * t)) := by
    field_simp
    ring
  rw [e, abs_neg, abs_div, abs_of_pos (mul_pos hω ht)] at h
  simpa [G] using h

lemma G_eq_one {ω t r : ℝ} (hω : 0 < ω) (ht : 0 < t) (h : r ≤ (1 - t) * ω) : G ω t r = 1 := by
  unfold G
  have h1 : r / ω ≤ 1 - t := by rw [div_le_iff₀ hω]; exact h
  have h2 : 1 ≤ (1 - r / ω) / t := by rw [le_div_iff₀ ht]; linarith
  exact min_eq_left (le_max_of_le_right h2)

lemma G_eq_zero {ω t r : ℝ} (hω : 0 < ω) (ht : 0 < t) (h : ω ≤ r) : G ω t r = 0 := by
  unfold G
  have h1 : 1 ≤ r / ω := by rw [le_div_iff₀ hω]; linarith
  have h2 : (1 - r / ω) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
  rw [max_eq_left h2]
  exact min_eq_right zero_le_one

/-- The torus test: infimum over the frequencies. -/
noncomputable def torusTest (D : ℕ) (hne : (Finset.univ : Finset (Fin D)).Nonempty) (ω t : ℝ)
    (v : Fin D → UnitAddCircle) : ℝ :=
  Finset.univ.inf' hne fun i => G ω t (cU (v i))

lemma torusTest_mem (D : ℕ) (hne : (Finset.univ : Finset (Fin D)).Nonempty) (ω t : ℝ)
    (v : Fin D → UnitAddCircle) : 0 ≤ torusTest D hne ω t v ∧ torusTest D hne ω t v ≤ 1 := by
  refine ⟨Finset.le_inf' _ _ fun i _ => G_nonneg _ _ _, ?_⟩
  obtain ⟨i, hi⟩ := hne
  exact (Finset.inf'_le _ hi).trans (G_le_one _ _ _)

lemma torusTest_lip (D : ℕ) (hne : (Finset.univ : Finset (Fin D)).Nonempty) {ω t : ℝ}
    (hω : 0 < ω) (ht : 0 < t) :
    LipschitzWith (Real.toNNReal (2 * π / (ω * t))) (torusTest D hne ω t) := by
  refine LipschitzWith.of_le_add_mul' _ fun v w => ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hne (fun i => G ω t (cU (w i)))
  have h1 : torusTest D hne ω t v ≤ G ω t (cU (v i)) := Finset.inf'_le _ (Finset.mem_univ i)
  have h2 : torusTest D hne ω t w = G ω t (cU (w i)) := hi
  rw [h2]
  have h3 := G_lip hω ht (cU (v i)) (cU (w i))
  have h4 := cU_lipschitz (v i) (w i)
  have h5 : dist (v i) (w i) ≤ dist v w := dist_le_pi_dist v w i
  have hωt : 0 < ω * t := mul_pos hω ht
  have h6 : |cU (v i) - cU (w i)| / (ω * t) ≤ 2 * π / (ω * t) * dist v w := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hωt.le
    calc |cU (v i) - cU (w i)| ≤ 2 * π * dist (v i) (w i) := h4
      _ ≤ 2 * π * dist v w := by gcongr
  have := (le_abs_self _).trans h3
  linarith



/-- The frequencies of `Ω` indexed by `Fin Ω.card`. -/
noncomputable def ek (Ω : Finset (ZMod N)) (i : Fin Ω.card) : ZMod N := (Ω.equivFin.symm i : ZMod N)

omit [NeZero N] in
lemma ek_mem (Ω : Finset (ZMod N)) (i : Fin Ω.card) : ek Ω i ∈ Ω := (Ω.equivFin.symm i).2

omit [NeZero N] in
lemma exists_ek (Ω : Finset (ZMod N)) {k : ZMod N} (hk : k ∈ Ω) : ∃ i, ek Ω i = k :=
  ⟨Ω.equivFin ⟨k, hk⟩, by simp [ek]⟩

noncomputable def alpha (Ω : Finset (ZMod N)) : Fin Ω.card → UnitAddCircle :=
  fun i => ZMod.toAddCircle (ek Ω i)

noncomputable def beta (Ω : Finset (ZMod N)) (z : ZMod N) : Fin Ω.card → UnitAddCircle :=
  fun i => -ZMod.toAddCircle (ek Ω i * z)

lemma point_eq (Ω : Finset (ZMod N)) (z y : ZMod N) :
    ((y.val : ℤ) • alpha Ω + beta Ω z) = fun i => ZMod.toAddCircle (ek Ω i * (y - z)) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, alpha, beta]
  rw [← map_zsmul, zsmul_eq_mul, mul_sub, map_sub]
  have : ((y.val : ℤ) : ZMod N) * ek Ω i = ek Ω i * y := by
    rw [mul_comm]; simp
  rw [this]
  abel

/-- The test as a function of `s = y - z`. -/
noncomputable def Phi (Ω : Finset (ZMod N)) (hne : (Finset.univ : Finset (Fin Ω.card)).Nonempty)
    (ω t : ℝ) (s : ZMod N) : ℝ :=
  Finset.univ.inf' hne fun i => G ω t ‖(1 : ℂ) - Bohr.psi (ek Ω i * s)‖

lemma torusTest_point (Ω : Finset (ZMod N)) (hne : (Finset.univ : Finset (Fin Ω.card)).Nonempty)
    (ω t : ℝ) (z y : ZMod N) :
    torusTest Ω.card hne ω t ((y.val : ℤ) • alpha Ω + beta Ω z) = Phi Ω hne ω t (y - z) := by
  rw [point_eq]
  unfold torusTest Phi
  simp only [cU_toAddCircle]

omit [NeZero N] in
lemma Phi_mem (Ω : Finset (ZMod N)) (hne : (Finset.univ : Finset (Fin Ω.card)).Nonempty)
    (ω t : ℝ) (s : ZMod N) : 0 ≤ Phi Ω hne ω t s ∧ Phi Ω hne ω t s ≤ 1 := by
  refine ⟨Finset.le_inf' _ _ fun i _ => G_nonneg _ _ _, ?_⟩
  obtain ⟨i, hi⟩ := hne
  exact (Finset.inf'_le _ hi).trans (G_le_one _ _ _)

lemma mem_bohr_iff (Ω : Finset (ZMod N)) (r : ℝ) (s : ZMod N) :
    s ∈ bohrSet N Ω r ↔ ∀ k ∈ Ω, ‖(1 : ℂ) - Bohr.psi (k * s)‖ ≤ r := by
  unfold bohrSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bohr.zchar_eq]

lemma Phi_eq_one (Ω : Finset (ZMod N)) (hne : (Finset.univ : Finset (Fin Ω.card)).Nonempty)
    {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) {s : ZMod N}
    (hs : s ∈ bohrSet N Ω ((1 - t) * ω)) : Phi Ω hne ω t s = 1 := by
  refine le_antisymm (Phi_mem Ω hne ω t s).2 (Finset.le_inf' _ _ fun i _ => ?_)
  exact (G_eq_one hω ht ((mem_bohr_iff Ω _ s).1 hs _ (ek_mem Ω i))).ge

lemma Phi_eq_zero (Ω : Finset (ZMod N)) (hne : (Finset.univ : Finset (Fin Ω.card)).Nonempty)
    {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) {s : ZMod N}
    (hs : s ∉ bohrSet N Ω ω) : Phi Ω hne ω t s = 0 := by
  refine le_antisymm ?_ (Phi_mem Ω hne ω t s).1
  rw [mem_bohr_iff] at hs
  push Not at hs
  obtain ⟨k, hk, hlt⟩ := hs
  obtain ⟨i, rfl⟩ := exists_ek Ω hk
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (G_eq_zero hω ht hlt.le).le


lemma avg_le_of_test {S S1 : Finset (ZMod N)} (hS1 : S1 ⊆ S) {h Φ : ZMod N → ℝ} {E : ℝ}
    (hE : 0 ≤ E) (hh : ∀ x, h x ≤ E) (hΦ0 : ∀ s, 0 ≤ Φ s) (hΦ1 : ∀ s, Φ s ≤ 1)
    (hS1' : ∀ s ∈ S1, Φ s = 1) (hS' : ∀ s ∉ S, Φ s = 0) (z : ZMod N) :
    ∑ s ∈ S, h (z + s) ≤ ∑ y, h y * Φ (y - z) + E * ((S.card : ℝ) - S1.card) := by
  classical
  have hre : ∑ y, h y * Φ (y - z) = ∑ s, h (z + s) * Φ s :=
    Fintype.sum_equiv (Equiv.subRight z) _ _ (fun y => by
      change h y * Φ (y - z) = h (z + (y - z)) * Φ (y - z)
      rw [add_sub_cancel])
  have hcard : ((S \ S1).card : ℝ) = (S.card : ℝ) - S1.card := by
    rw [Finset.card_sdiff_of_subset hS1]
    rw [Nat.cast_sub (Finset.card_le_card hS1)]
  have hsum : ∑ s, (if s ∈ S \ S1 then E else 0) = E * ((S.card : ℝ) - S1.card) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hcard]
    have : Finset.univ.filter (fun s => s ∈ S \ S1) = S \ S1 := by ext; simp
    rw [this]; ring
  have key : ∀ s, (if s ∈ S then h (z + s) else 0) ≤
      h (z + s) * Φ s + (if s ∈ S \ S1 then E else 0) := by
    intro s
    by_cases hs : s ∈ S
    · by_cases hs1 : s ∈ S1
      · simp [hs, hs1, hS1' s hs1]
      · have hm : s ∈ S \ S1 := Finset.mem_sdiff.2 ⟨hs, hs1⟩
        simp only [hs, hm, ↓reduceIte]
        have h1 := hh (z + s)
        have h2 := hΦ0 s
        have h3 := hΦ1 s
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)]
    · simp [hs, hS' s hs, Finset.mem_sdiff]
  calc ∑ s ∈ S, h (z + s) = ∑ s, (if s ∈ S then h (z + s) else 0) := by
        rw [← Finset.sum_filter]
        congr 1; ext; simp
    _ ≤ ∑ s, (h (z + s) * Φ s + (if s ∈ S \ S1 then E else 0)) := Finset.sum_le_sum fun s _ => key s
    _ = _ := by rw [Finset.sum_add_distrib, hsum, hre]


omit [NeZero N] in
lemma lip_const_le {Ω : Finset (ZMod N)} {ω t p η Dmax Wmax : ℝ} (hω0 : 0 < ω) (hη0 : 0 < η)
    (hDpos : 0 < Ω.card) (hDle : (Ω.card : ℝ) ≤ Dmax) (hWle : Real.log (1 / ω) ≤ Wmax)
    (ht : t = η * Real.exp (-p) / (80000 * Ω.card)) :
    2 * π / (ω * t) ≤ 600000 * Dmax * Real.exp p * η⁻¹ * Real.exp Wmax := by
  have hD0 : (0 : ℝ) < Ω.card := by exact_mod_cast hDpos
  have hω1 : ω⁻¹ ≤ Real.exp Wmax := by
    have := (Real.log_le_iff_le_exp (by positivity)).1 hWle
    simpa using this
  have hπ : 2 * π * 80000 ≤ 600000 := by
    have := Real.pi_lt_d2
    linarith
  have e : 2 * π / (ω * t) = (2 * π * 80000) * Ω.card * Real.exp p * η⁻¹ * ω⁻¹ := by
    rw [ht, Real.exp_neg]
    field_simp
  rw [e]
  have hDmax : 0 ≤ Dmax := hD0.le.trans hDle
  gcongr

lemma tail_le {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty) {ω P η Dmax Wmax : ℝ} (hω0 : 0 < ω)
    (hω1 : ω ≤ 1) (hη0 : 0 < η) (hDle : (Ω.card : ℝ) ≤ Dmax)
    (hWle : Real.log (1 / ω) ≤ Wmax)
    (hP₂ : Dmax * (Real.log 10 + Wmax) + Real.log (200 / η) ≤ P) :
    ((N : ℝ) / (bohrSet N Ω ω).card) * Real.exp (-P) ≤ η / 200 := by
  have hc := card_bohrSet_ge N Ω hΩ hω0 hω1
  have hS : (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω hω0.le
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hD0 : (0 : ℝ) ≤ Ω.card := Nat.cast_nonneg _
  have h1 : (N : ℝ) / (bohrSet N Ω ω).card ≤ (10 / ω) ^ Ω.card := by
    rw [div_le_iff₀ hS]
    have : (10 / ω) ^ Ω.card * ((ω / 10) ^ Ω.card * N) = N := by
      rw [← mul_assoc, ← mul_pow, show 10 / ω * (ω / 10) = 1 by field_simp, one_pow, one_mul]
    calc (N : ℝ) = (10 / ω) ^ Ω.card * ((ω / 10) ^ Ω.card * N) := this.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  have hlog : Real.log ((10 / ω) ^ Ω.card * (200 / η)) ≤ P := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h10 : Real.log (10 / ω) = Real.log 10 + Real.log (1 / ω) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    rw [h10]
    have hnn : 0 ≤ Real.log 10 + Real.log (1 / ω) := by
      have : 0 ≤ Real.log (1 / ω) := Real.log_nonneg (by rw [le_div_iff₀ hω0]; linarith)
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)
      linarith
    have : (Ω.card : ℝ) * (Real.log 10 + Real.log (1 / ω)) ≤ Dmax * (Real.log 10 + Wmax) :=
      mul_le_mul hDle (by linarith) hnn (hD0.trans hDle)
    linarith
  have h2 : (10 / ω) ^ Ω.card * (200 / η) ≤ Real.exp P :=
    (Real.log_le_iff_le_exp (by positivity)).1 hlog
  calc (N : ℝ) / (bohrSet N Ω ω).card * Real.exp (-P) ≤ (10 / ω) ^ Ω.card * Real.exp (-P) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ η / 200 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        rw [mul_div_assoc', div_le_iff₀ hη0] at h2
        nlinarith
end Torus
end W55B

open W55B.Torus in
open scoped Real in
theorem torus_bound_of_comp {P p η Dmax Wmax : ℝ} (f g : ZMod N → ℝ)
    (hf : ∀ z, f z ≤ Real.exp p) (hg0 : ∀ z, 0 ≤ g z) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hD : 1 ≤ Dmax) (hW : 0 ≤ Wmax)
    (hcomp : ∀ ψ ∈ Nils 1 P, 𝔼 y, (f y - g y) * ψ (y.val : ℤ) ≤ Real.exp (-P))
    (hP₁ : 2 + Dmax + Real.log (2 + 600000 * Dmax * Real.exp p * η⁻¹ * Real.exp Wmax) ≤ P)
    (hP₂ : Dmax * (Real.log 10 + Wmax) + Real.log (200 / η) ≤ P) :
    TorusBound f g η Dmax Wmax := by
  have _ := hη1
  have _ := hD
  have _ := hW
  intro Ω ω hΩ hω0 hω1 hreg hDle hWle z
  have hDpos : 0 < Ω.card := hΩ.card_pos
  have hD0 : (0 : ℝ) < Ω.card := by exact_mod_cast hDpos
  have hD1 : (1 : ℝ) ≤ Ω.card := by exact_mod_cast hDpos
  have hSpos : (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω hω0.le
  have hSne : (bohrSet N Ω ω).Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet Ω hω0.le⟩
  by_cases hsmall : Real.exp p ≤ η / 100
  · -- trivial case
    have : avg (bohrSet N Ω ω) (fun s => f (z + s) - g (z + s)) ≤ avg (bohrSet N Ω ω)
        (fun _ => Real.exp p) :=
      Facts.avg_mono _ fun s => by linarith [hf (z + s), hg0 (z + s)]
    have hc : avg (bohrSet N Ω ω) (fun _ => Real.exp p) = Real.exp p := by
      unfold avg
      have : ((bohrSet N Ω ω).card : ℝ) ≠ 0 := hSpos.ne'
      simp [Finset.sum_const]
      field_simp
    rw [hc] at this
    linarith
  push Not at hsmall
  have hne : (Finset.univ : Finset (Fin Ω.card)).Nonempty := ⟨⟨0, hDpos⟩, Finset.mem_univ _⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = η * Real.exp (-p) / (80000 * Ω.card) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hηe : η * Real.exp (-p) ≤ 100 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have htle : t ≤ 1 / (Creg * Ω.card) := by
    have hC : (Creg : ℝ) = 400 := rfl
    rw [ht, hC, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the test
  obtain ⟨K, hK⟩ : ∃ K : NNReal, K = Real.toNNReal (2 * π / (ω * t)) := ⟨_, rfl⟩
  have hKr : (K : ℝ) = 2 * π / (ω * t) := by
    rw [hK, Real.coe_toNNReal _ (by positivity)]
  have hmemN := torus_mem_Nils Ω.card (alpha Ω) (beta Ω z) (torusTest Ω.card hne ω t) K
    (torusTest_mem Ω.card hne ω t) (hK ▸ torusTest_lip Ω.card hne hω0 ht0)
  have hPle : 2 + (Ω.card : ℝ) + Real.log (2 + K) ≤ P := by
    have hb := lip_const_le (Ω := Ω) (ω := ω) (t := t) (p := p) hω0 hη0 hDpos hDle hWle ht
    rw [hKr]
    have h2 : Real.log (2 + 2 * π / (ω * t)) ≤
        Real.log (2 + 600000 * Dmax * Real.exp p * η⁻¹ * Real.exp Wmax) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hψ := Nils.mono hmemN le_rfl hPle
  have hc := hcomp _ hψ
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))] at hc
  have hsumΦ : ∑ y, (f y - g y) * Phi Ω hne ω t (y - z) ≤ Real.exp (-P) * N := by
    refine le_trans (le_of_eq ?_) hc
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← torusTest_point Ω hne ω t z y]
  -- apply the test
  have hS1 : bohrSet N Ω ((1 - t) * ω) ⊆ bohrSet N Ω ω :=
    BohrRegular.bohrSet_mono Ω (by nlinarith)
  have hmain := avg_le_of_test hS1 (h := fun y => f y - g y) (Φ := Phi Ω hne ω t)
    (E := Real.exp p) (Real.exp_pos p).le (fun x => by linarith [hf x, hg0 x])
    (fun s => (Phi_mem Ω hne ω t s).1) (fun s => (Phi_mem Ω hne ω t s).2)
    (fun s hs => Phi_eq_one Ω hne hω0 ht0 hs) (fun s hs => Phi_eq_zero Ω hne hω0 ht0 hs) z
  -- regularity
  have hreg' := hreg (-t) (by rw [abs_neg, abs_of_pos ht0]; exact htle)
  rw [show (1 + -t) * ω = (1 - t) * ω by ring, abs_neg, abs_of_pos ht0] at hreg'
  have hcardS1 : (1 - Creg * Ω.card * t) * (bohrSet N Ω ω).card ≤
      (bohrSet N Ω ((1 - t) * ω)).card := by
    have h1 := (abs_le.1 hreg').1
    have h2 : 1 - Creg * Ω.card * t ≤ ((bohrSet N Ω ((1 - t) * ω)).card : ℝ) /
        (bohrSet N Ω ω).card := by linarith
    rwa [le_div_iff₀ hSpos] at h2
  have htail := tail_le hΩ hω0 hω1 hη0 hDle hWle hP₂ (P := P)
  have hexpt : Real.exp p * (Creg * Ω.card * t) = η / 200 := by
    have hC : (Creg : ℝ) = 400 := rfl
    rw [ht, hC, Real.exp_neg]
    have := Real.exp_pos p
    field_simp
    ring
  have hcardle : ((bohrSet N Ω ω).card : ℝ) - (bohrSet N Ω ((1 - t) * ω)).card ≤
      Creg * Ω.card * t * (bohrSet N Ω ω).card := by nlinarith
  unfold avg
  calc ((bohrSet N Ω ω).card : ℝ)⁻¹ * ∑ s ∈ bohrSet N Ω ω, (f (z + s) - g (z + s))
      ≤ ((bohrSet N Ω ω).card : ℝ)⁻¹ * (Real.exp (-P) * N + Real.exp p *
          (((bohrSet N Ω ω).card : ℝ) - (bohrSet N Ω ((1 - t) * ω)).card)) :=
        mul_le_mul_of_nonneg_left (hmain.trans (add_le_add_left hsumΦ _)) (by positivity)
    _ = (N : ℝ) / (bohrSet N Ω ω).card * Real.exp (-P) + Real.exp p *
          (((bohrSet N Ω ω).card : ℝ) - (bohrSet N Ω ((1 - t) * ω)).card) /
            (bohrSet N Ω ω).card := by
        field_simp
    _ ≤ η / 200 + η / 200 := by
        refine add_le_add htail ?_
        rw [div_le_iff₀ hSpos, ← hexpt, mul_assoc]
        exact mul_le_mul_of_nonneg_left hcardle (Real.exp_pos p).le
    _ = η / 100 := by ring


end BasecaseSetup
end MultilinearJumps

end
