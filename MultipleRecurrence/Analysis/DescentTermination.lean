module

public import MultipleRecurrence.Analysis.DescentTree
public import MultipleRecurrence.Analysis.DescentCounts
public import MultipleRecurrence.Analysis.DescentArithmetic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Support counts and termination along descendants

Along every descendant of the formal descent (proof of Theorem 8.1, source lines 808–828): the
number `w` of nonzero auxiliary coefficients stays at most `3 (m - 1)`, the number `k` of nonzero
primary coefficients is at most `t (1 - 1/(2(m-1)))^level`, and a descendant at level at least
`1 + ⌈2 (m - 1) log (2 + t)⌉` is terminal. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace Descent

variable {t m : ℕ}

namespace Termination

lemma auxIdx_injective {L J : ℕ} {ℓ ℓ' : Fin L} {k k' : Fin J} {e e' : Fin 2}
    (h : auxIdx ℓ k e = auxIdx ℓ' k' e') : ℓ = ℓ' ∧ k = k' ∧ e = e' := by
  unfold auxIdx at h
  have h1 := finProdFinEquiv.injective h
  simp only [Prod.mk.injEq] at h1
  obtain ⟨h2, h3⟩ := h1
  have h4 := finProdFinEquiv.injective h2
  simp only [Prod.mk.injEq] at h4
  exact ⟨h4.1, h4.2, h3⟩

/-- Freshness: auxiliary coordinates of levels at least the current level vanish. -/
lemma aux_fresh (b : Fin m → ℤ) {L J R : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m}
    {p : List (Fin m)} {i : Fin m} {c : FormalVec t (L * J * 2)}
    (hc : IsDesc b L J R c₀ i₀ p i c) (ℓ : Fin L) (k : Fin J) (e : Fin 2)
    (hℓ : p.length ≤ ℓ.val) : c.aux (auxIdx ℓ k e) = 0 := by
  induction hc generalizing ℓ k e with
  | start => simp [start]
  | step hc hnt hℓ' a hai k' v hv1 hvR ih =>
    rename_i p' i' c'
    simp only [List.length_append, List.length_singleton] at hℓ
    have h0 : c'.aux (auxIdx ℓ k e) = 0 := ih ℓ k e (by omega)
    have hne : ∀ e' : Fin 2, auxIdx ℓ k e ≠ auxIdx ⟨p'.length, hℓ'⟩ k' e' := by
      intro e' h
      have := (auxIdx_injective h).1
      have := congrArg Fin.val this
      simp at this
      omega
    simp [child, h0, (hne 0), (hne 1)]

lemma wCount_le (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m) {L J R : ℕ}
    {c₀ : Fin t → Fin 2} {i₀ : Fin m} {p : List (Fin m)} {i : Fin m}
    {c : FormalVec t (L * J * 2)} (hc : IsDesc b L J R c₀ i₀ p i c) :
    wCount c ≤ 3 * (m - 1) := by
  induction hc with
  | start => simp [wCount, auxSupp, start]
  | step hc hnt hℓ a hai k v hv1 hvR ih =>
    rename_i p' i' c'
    have hz : auxIdx ⟨p'.length, hℓ⟩ k 0 ≠ auxIdx ⟨p'.length, hℓ⟩ k 1 := by
      intro h
      have := (auxIdx_injective h).2.2
      exact absurd this (by decide)
    rw [child_wCount b hb hm c' i' a hai _ _ hz (aux_fresh b hc _ _ _ le_rfl)
      (aux_fresh b hc _ _ _ le_rfl) v hv1]
    exact auxiliary_support_bound (by omega) ih

lemma kCount_start_le (c₀ : Fin t → Fin 2) {A : ℕ} : kCount (start (A := A) c₀) ≤ t := by
  unfold kCount primSupp
  rw [Finset.length_sort]
  calc _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
    _ = t := by simp

lemma kCount_le (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m) {L J R : ℕ}
    {c₀ : Fin t → Fin 2} {i₀ : Fin m} {p : List (Fin m)} {i : Fin m}
    {c : FormalVec t (L * J * 2)} (hc : IsDesc b L J R c₀ i₀ p i c) :
    (kCount c : ℝ) ≤ t * (1 - 1 / (2 * ((m : ℝ) - 1))) ^ p.length := by
  induction hc with
  | start =>
    have h : (kCount (start (A := L * J * 2) c₀) : ℝ) ≤ t := by
      exact_mod_cast kCount_start_le (A := L * J * 2) c₀
    simpa using h
  | step hc hnt hℓ a hai k v hv1 hvR ih =>
    rename_i p' i' c'
    rw [child_kCount b hb hm c' i' a hai]
    have hnt' : 2 * (m - 1) ≤ kCount c' := by
      unfold IsTerminal at hnt; omega
    have h1 := primary_descent (r₀ := m - 1) (k := kCount c') (by omega) hnt'
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at h1
    have hr : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hx : 0 ≤ 1 - 1 / (2 * ((m : ℝ) - 1)) := by
      have : 1 / (2 * ((m : ℝ) - 1)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    rw [List.length_append, List.length_singleton, pow_succ]
    calc _ ≤ _ := h1
      _ ≤ (1 - 1 / (2 * ((m : ℝ) - 1))) * (t * (1 - 1 / (2 * ((m : ℝ) - 1))) ^ p'.length) :=
          mul_le_mul_of_nonneg_left ih hx
      _ = _ := by ring

lemma terminal_of_level (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m)
    {L J R : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m} {p : List (Fin m)} {i : Fin m}
    {c : FormalVec t (L * J * 2)} (hc : IsDesc b L J R c₀ i₀ p i c)
    (hp : 1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + t)⌉₊ ≤ p.length) :
    IsTerminal (m := m) c := by
  have hk := kCount_le b hb hm hc
  set r : ℝ := (m : ℝ) - 1 with hr_def
  have hr : (1 : ℝ) ≤ r := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set x : ℝ := 1 / (2 * r) with hx_def
  have hxpos : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx_def, div_le_one (by linarith)]; linarith
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hlog : 2 * r * Real.log (2 + t) ≤ ((p.length : ℕ) : ℝ) - 1 := by
    have h1 := Nat.le_ceil (2 * r * Real.log (2 + t))
    have h2 : ((1 + ⌈2 * r * Real.log (2 + t)⌉₊ : ℕ) : ℝ) ≤ p.length := by exact_mod_cast hp
    push_cast at h2
    linarith
  have hn : x + Real.log (2 + t) ≤ x * p.length := by
    have : x * (2 * r * Real.log (2 + t)) = Real.log (2 + t) := by
      rw [hx_def]; field_simp
    have h3 := mul_le_mul_of_nonneg_left hlog hxpos.le
    nlinarith
  have hpow : (1 - x) ^ p.length ≤ Real.exp (-(x * p.length)) := by
    calc (1 - x) ^ p.length ≤ (Real.exp (-x)) ^ p.length :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp : Real.exp (-(x * p.length)) ≤ 1 / (2 + t) := by
    calc Real.exp (-(x * p.length)) ≤ Real.exp (-(x + Real.log (2 + t))) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-x) * (1 / (2 + t)) := by
          rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity)]
          simp
      _ ≤ 1 * (1 / (2 + t)) := by
          gcongr
          rw [Real.exp_le_one_iff]; linarith
      _ = _ := one_mul _
  have hkt : (kCount c : ℝ) ≤ t / (2 + t) := by
    calc (kCount c : ℝ) ≤ t * (1 - x) ^ p.length := hk
      _ ≤ t * (1 / (2 + t)) := mul_le_mul_of_nonneg_left (hpow.trans hexp) ht
      _ = _ := by ring
  have hlt : (t : ℝ) / (2 + t) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  unfold IsTerminal
  have : (kCount c : ℝ) < 2 * ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact_mod_cast this

end Termination

theorem desc_wCount_le (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m) {L J R : ℕ}
    {c₀ : Fin t → Fin 2} {i₀ : Fin m} {p : List (Fin m)} {i : Fin m}
    {c : FormalVec t (L * J * 2)} (hc : IsDesc b L J R c₀ i₀ p i c) :
    wCount c ≤ 3 * (m - 1) :=
  Termination.wCount_le b hb hm hc

theorem desc_kCount_le (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m) {L J R : ℕ}
    {c₀ : Fin t → Fin 2} {i₀ : Fin m} {p : List (Fin m)} {i : Fin m}
    {c : FormalVec t (L * J * 2)} (hc : IsDesc b L J R c₀ i₀ p i c) :
    (kCount c : ℝ) ≤ t * (1 - 1 / (2 * ((m : ℝ) - 1))) ^ p.length :=
  Termination.kCount_le b hb hm hc

theorem desc_terminal_of_level (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m)
    {L J R : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m} {p : List (Fin m)} {i : Fin m}
    {c : FormalVec t (L * J * 2)} (hc : IsDesc b L J R c₀ i₀ p i c)
    (hp : 1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + t)⌉₊ ≤ p.length) :
    IsTerminal (m := m) c :=
  Termination.terminal_of_level b hb hm hc hp

end Descent

end MultilinearJumps

end
