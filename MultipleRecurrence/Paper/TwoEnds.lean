module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The sampling step behind (twoends)

Abstract form of the probabilistic step of Section 4, Step 2 (lines 435–440 of
`sources/Multilinear_Jumps_Standalone.tex`, graph node `eq:twoends`): entries with weights at most
one per site are sampled independently at each site, and the "last bound" applied to the sampled
set of distinct centers is averaged.  The random draw is modelled as a finite sum over selections
`σ : J → Option ι`. -/

@[expose] public section

universe u

namespace MultilinearJumps

namespace TwoEnds

open Classical in
/-- Marginal of the product weights at a single site. -/
theorem marginal {α β : Type*} [Fintype α] [Fintype β] (p : α → β → ℝ)
    (hp : ∀ y, ∑ o, p y o = 1) (y₀ : α) (h : β → ℝ) :
    ∑ σ : α → β, (∏ y, p y (σ y)) * h (σ y₀) = ∑ o, p y₀ o * h o := by
  have key := Fintype.prod_sum (fun (y : α) (o : β) ↦ p y o * (if y = y₀ then h o else 1))
  have e1 : ∀ σ : α → β, ∏ y, (p y (σ y) * (if y = y₀ then h (σ y) else 1)) =
      (∏ y, p y (σ y)) * h (σ y₀) := by
    intro σ
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  have e2 : ∀ y, ∑ o, p y o * (if y = y₀ then h o else 1) =
      if y = y₀ then ∑ o, p y₀ o * h o else 1 := by
    intro y
    by_cases hy : y = y₀
    · subst hy; simp
    · simp [hy, hp y]
  simp only [e1, e2] at key
  rw [← key]
  simp

open Classical in
theorem sampling_identity {ι : Type u} [Fintype ι] (J : Finset ℤ) (x : ι → ℤ)
    (hx : ∀ a, x a ∈ J) (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hsite : ∀ y ∈ J, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y), w a ≤ 1) :
    ∃ (W : (↥J → Option ι) → ℝ) (F : (↥J → Option ι) → Finset ι),
      (∀ σ, 0 ≤ W σ) ∧ ∑ σ, W σ = 1 ∧
      (∀ σ, ∀ a ∈ F σ, ∀ a' ∈ F σ, x a = x a' → a = a') ∧
      ∀ c : ι → ℝ, ∑ σ, W σ * ∑ a ∈ F σ, c a = ∑ a, w a * c a := by
  let p : ↥J → Option ι → ℝ := fun y o ↦ match o with
    | none => 1 - ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y.1), w a
    | some a => if x a = y.1 then w a else 0
  have hp : ∀ y, ∑ o, p y o = 1 := by
    intro y
    rw [Fintype.sum_option]
    simp only [p]
    rw [← Finset.sum_filter]
    ring
  have hp0 : ∀ y o, 0 ≤ p y o := by
    intro y o
    cases o with
    | none => simp only [p]; linarith [hsite y.1 y.2]
    | some a => simp only [p]; split_ifs <;> simp [hw a]
  let s : ι → ↥J := fun a ↦ ⟨x a, hx a⟩
  refine ⟨fun σ ↦ ∏ y, p y (σ y), fun σ ↦ Finset.univ.filter (fun a ↦ σ (s a) = some a),
    fun σ ↦ Finset.prod_nonneg (fun y _ ↦ hp0 _ _), ?_, ?_, ?_⟩
  · rw [← Fintype.prod_sum (fun y o ↦ p y o)]
    simp [hp]
  · intro σ a ha a' ha' hxx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
    have : s a = s a' := Subtype.ext hxx
    rw [this] at ha
    exact Option.some.inj (ha.symm.trans ha')
  · intro c
    have : ∀ σ : ↥J → Option ι, (∏ y, p y (σ y)) * ∑ a ∈ Finset.univ.filter
        (fun a ↦ σ (s a) = some a), c a =
        ∑ a, c a * ((∏ y, p y (σ y)) * (if σ (s a) = some a then 1 else 0)) := by
      intro σ
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hm := marginal p hp (s a) (fun o ↦ if o = some a then 1 else 0)
    beta_reduce at hm
    rw [← Finset.mul_sum]
    have hm2 : c a * ∑ σ : ↥J → Option ι, (∏ y, p y (σ y)) * (if σ (s a) = some a then 1 else 0)
        = c a * ∑ o, p (s a) o * (if o = some a then 1 else 0) := by convert congrArg (c a * ·) hm
    refine hm2.trans ?_
    rw [Fintype.sum_option]
    simp [p, s, mul_comm]

end TwoEnds

open Classical in
theorem twoends_sampling {ι : Type u} [Fintype ι] (J : Finset ℤ) (x : ι → ℤ) (hx : ∀ a, x a ∈ J)
    (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hsite : ∀ y ∈ J, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = y), w a ≤ 1)
    (err : ι → ℝ) (herr0 : ∀ a, 0 ≤ err a) {K a₀ θ : ℝ} (hK : 0 ≤ K) (herrK : ∀ a, err a ≤ K)
    (ha₀ : 0 ≤ a₀) (hθ : 0 ≤ θ)
    (htest : ∀ F : Finset ι, (∀ a ∈ F, ∀ a' ∈ F, x a = x a' → a = a') →
      θ * J.card ≤ F.card → ∑ a ∈ F, err a ≤ a₀ * F.card) :
    ∑ a, w a * err a ≤ a₀ * ∑ a, w a + K * θ * J.card := by
  have _ := herr0
  obtain ⟨W, F, hW0, hW1, hFd, hE⟩ := TwoEnds.sampling_identity J x hx w hw hsite
  have h1 := hE err
  have h2 := hE (fun _ ↦ 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  have pt : ∀ σ, ∑ a ∈ F σ, err a ≤ a₀ * (F σ).card + K * θ * J.card := by
    intro σ
    by_cases h : θ * J.card ≤ (F σ).card
    · have := htest (F σ) (hFd σ) h
      nlinarith [mul_nonneg hK hθ, (Nat.cast_nonneg J.card : (0:ℝ) ≤ J.card)]
    · replace h := not_le.1 h
      have h3 : ∑ a ∈ F σ, err a ≤ K * (F σ).card := by
        calc ∑ a ∈ F σ, err a ≤ ∑ a ∈ F σ, K := Finset.sum_le_sum fun a _ ↦ herrK a
          _ = K * (F σ).card := by simp [mul_comm]
      have h4 : 0 ≤ a₀ * (F σ).card := mul_nonneg ha₀ (Nat.cast_nonneg _)
      nlinarith
  have : ∑ σ, W σ * ∑ a ∈ F σ, err a ≤ ∑ σ, W σ * (a₀ * (F σ).card + K * θ * J.card) :=
    Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (pt σ) (hW0 σ)
  have e : ∑ σ, W σ * (a₀ * (F σ).card + K * θ * J.card) =
      a₀ * ∑ σ, W σ * (F σ).card + K * θ * J.card * ∑ σ, W σ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have h5 : ∑ σ, W σ * (F σ).card = ∑ a, w a := by
    have := h2
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  rw [← h1]
  rw [e, h5, hW1] at this
  linarith

end MultilinearJumps

end
