module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! # The pruning process
Pruning of edge collections by removing directions of small mass (Section 8, proof of
Theorem 8.1): one exhaustive pruning stage, and the iteration over stages interleaved with
removals. -/

@[expose] public section

namespace MultilinearJumps

namespace PruningProcess

open Classical in
theorem span_mono {Ed : Type*} {Vx : Type*} {H : Type*} [AddCommGroup H] [Module ℝ H]
    (meets : Ed → Finset Vx) (dir : Ed → Vx → Submodule ℝ H) {Q₁ Q : Finset Ed}
    (h : Q₁ ⊆ Q) (x : Vx) :
    (⨆ e ∈ Q₁.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) ≤
      ⨆ e ∈ Q.filter (fun e ↦ x ∈ meets e), dir e x :=
  biSup_mono fun e he ↦ by
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨h he.1, he.2⟩

open Classical in
private theorem exists_pruned_aux {Ed : Type*} {Vx : Type*} [Fintype Vx] [DecidableEq Ed]
    {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (wt : Ed → ℝ) (meets : Ed → Finset Vx) (dir : Ed → Vx → Submodule ℝ H)
    (r : Vx → ℝ) (hr : ∀ x, 0 ≤ r x) {γ : ℝ} (hγ : 0 ≤ γ) (Q₀ : Finset Ed) :
    ∃ Q ⊆ Q₀,
      (∀ x : Vx, ∀ W : Submodule ℝ H, W < (⨆ e ∈ Q.filter (fun e ↦ x ∈ meets e), dir e x) →
        γ * r x ≤ ∑ e ∈ Q.filter (fun e ↦ x ∈ meets e ∧ ¬ dir e x ≤ W), wt e) ∧
      ∑ e ∈ Q₀ \ Q, wt e ≤
        γ * ∑ x, r x *
          ((Module.finrank ℝ (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) : ℝ) -
            Module.finrank ℝ (⨆ e ∈ Q.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H)) := by
  induction Q₀ using Finset.strongInduction with
  | H Q₀ ih =>
    by_cases hex : ∀ x : Vx, ∀ W : Submodule ℝ H,
        W < (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x) →
        γ * r x ≤ ∑ e ∈ Q₀.filter (fun e ↦ x ∈ meets e ∧ ¬ dir e x ≤ W), wt e
    · exact ⟨Q₀, subset_rfl, hex, by simp⟩
    · push Not at hex
      obtain ⟨x, W, hW, hlt⟩ := hex
      set Q₁ : Finset Ed := Q₀.filter (fun e ↦ ¬ (x ∈ meets e ∧ ¬ dir e x ≤ W)) with hQ₁
      have hsdiff : Q₀ \ Q₁ = Q₀.filter (fun e ↦ x ∈ meets e ∧ ¬ dir e x ≤ W) := by
        ext e
        simp only [hQ₁, Finset.mem_sdiff, Finset.mem_filter]
        tauto
      have hQ₁sub : Q₁ ⊆ Q₀ := Finset.filter_subset _ _
      have hspan : (⨆ e ∈ Q₁.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) ≤ W := by
        refine iSup₂_le fun e he ↦ ?_
        simp only [hQ₁, Finset.mem_filter] at he
        by_contra hne
        exact he.1.2 ⟨he.2, hne⟩
      have hss : Q₁ ⊂ Q₀ := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨hQ₁sub, fun heq ↦ ?_⟩
        have : (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) ≤ W := by
          rw [← heq]; exact hspan
        exact hW.not_ge this
      obtain ⟨Q, hQsub, hexh, hloss⟩ := ih Q₁ hss
      refine ⟨Q, hQsub.trans hQ₁sub, hexh, ?_⟩
      have hdrop : Module.finrank ℝ
          (⨆ e ∈ Q₁.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) + 1 ≤
          Module.finrank ℝ (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_lt hspan hW)
      have hmono : ∀ y : Vx, Module.finrank ℝ
          (⨆ e ∈ Q₁.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H) ≤
          Module.finrank ℝ (⨆ e ∈ Q₀.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H) :=
        fun y ↦ Submodule.finrank_mono (span_mono meets dir hQ₁sub y)
      have hdropR : (1 : ℝ) ≤ (Module.finrank ℝ
          (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) : ℝ) -
          Module.finrank ℝ
          (⨆ e ∈ Q₁.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) := by
        have : ((Module.finrank ℝ
          (⨆ e ∈ Q₁.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) + 1 : ℕ) : ℝ) ≤
          Module.finrank ℝ (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) :=
          Nat.cast_le.2 hdrop
        push_cast at this
        linarith
      have key : r x ≤ ∑ y, r y *
          ((Module.finrank ℝ (⨆ e ∈ Q₀.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H) : ℝ) -
            Module.finrank ℝ (⨆ e ∈ Q₁.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H)) := by
        calc r x = r x * 1 := (mul_one _).symm
          _ ≤ r x * ((Module.finrank ℝ
                (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) : ℝ) -
                Module.finrank ℝ
                (⨆ e ∈ Q₁.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H)) :=
              mul_le_mul_of_nonneg_left hdropR (hr x)
          _ ≤ _ := Finset.single_le_sum (f := fun y ↦ r y *
                ((Module.finrank ℝ
                  (⨆ e ∈ Q₀.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H) : ℝ) -
                Module.finrank ℝ
                  (⨆ e ∈ Q₁.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H)))
                (fun y _ ↦ mul_nonneg (hr y) (sub_nonneg.2 (Nat.cast_le.2 (hmono y))))
                (Finset.mem_univ x)
      have hsplit : ∑ y, r y *
          ((Module.finrank ℝ (⨆ e ∈ Q₀.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H) : ℝ) -
            Module.finrank ℝ (⨆ e ∈ Q.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H)) =
          ∑ y, r y *
          ((Module.finrank ℝ (⨆ e ∈ Q₀.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H) : ℝ) -
            Module.finrank ℝ (⨆ e ∈ Q₁.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H)) +
          ∑ y, r y *
          ((Module.finrank ℝ (⨆ e ∈ Q₁.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H) : ℝ) -
            Module.finrank ℝ (⨆ e ∈ Q.filter (fun e ↦ y ∈ meets e), dir e y : Submodule ℝ H)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      have h1 := Finset.sum_sdiff hQsub (f := wt)
      have h2 := Finset.sum_sdiff hQ₁sub (f := wt)
      have h3 := Finset.sum_sdiff (hQsub.trans hQ₁sub) (f := wt)
      rw [hsdiff] at h2
      have hlt' := mul_le_mul_of_nonneg_left key hγ
      rw [hsplit, mul_add]
      nlinarith [hlt, hloss, h1, h2, h3, hlt']

end PruningProcess

universe u v w

open Classical in
theorem exists_pruned {Ed : Type u} {Vx : Type v} [Fintype Vx] [DecidableEq Ed]
    {H : Type w} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (wt : Ed → ℝ) (hwt : ∀ e, 0 ≤ wt e) (meets : Ed → Finset Vx) (dir : Ed → Vx → Submodule ℝ H)
    (r : Vx → ℝ) (hr : ∀ x, 0 ≤ r x) {γ : ℝ} (hγ : 0 ≤ γ) (Q₀ : Finset Ed) :
    ∃ Q ⊆ Q₀,
      (∀ x : Vx, ∀ W : Submodule ℝ H, W < (⨆ e ∈ Q.filter (fun e ↦ x ∈ meets e), dir e x) →
        γ * r x ≤ ∑ e ∈ Q.filter (fun e ↦ x ∈ meets e ∧ ¬ dir e x ≤ W), wt e) ∧
      ∑ e ∈ Q₀ \ Q, wt e ≤
        γ * ∑ x, r x *
          ((Module.finrank ℝ (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) : ℝ) -
            Module.finrank ℝ (⨆ e ∈ Q.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H)) := by
  have _ := hwt
  exact PruningProcess.exists_pruned_aux wt meets dir r hr hγ Q₀

open Classical in
theorem exists_pruning_stages {Ed : Type u} {Vx : Type v} [Fintype Vx] [DecidableEq Ed]
    {H : Type w} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (wt : Ed → ℝ) (hwt : ∀ e, 0 ≤ wt e) (meets : Ed → Finset Vx) (dir : Ed → Vx → Submodule ℝ H)
    (r : Vx → ℝ) (hr : ∀ x, 0 ≤ r x) {γ : ℝ} (hγ : 0 ≤ γ) {d : ℕ}
    (E : Vx → Submodule ℝ H) (hE : ∀ x, Module.finrank ℝ (E x) ≤ d) (hdir : ∀ e x, dir e x ≤ E x)
    (Q₀ : Finset Ed) (J : ℕ) (removed : ℕ → Finset Ed) :
    ∃ Q : ℕ → Finset Ed, Q 0 ⊆ Q₀ ∧ (∀ j < J, Q (j + 1) ⊆ Q j \ removed j) ∧
      (∀ j ≤ J, ∀ x : Vx, ∀ W : Submodule ℝ H,
        W < (⨆ e ∈ (Q j).filter (fun e ↦ x ∈ meets e), dir e x) →
        γ * r x ≤ ∑ e ∈ (Q j).filter (fun e ↦ x ∈ meets e ∧ ¬ dir e x ≤ W), wt e) ∧
      ∑ e ∈ Q₀ \ Q 0, wt e + ∑ j ∈ Finset.range J, ∑ e ∈ (Q j \ removed j) \ Q (j + 1), wt e ≤
        γ * d * ∑ x, r x := by
  let stage : Finset Ed → Finset Ed := fun Q ↦
    Classical.choose (exists_pruned wt hwt meets dir r hr hγ Q)
  have hst := fun Q ↦ Classical.choose_spec (exists_pruned wt hwt meets dir r hr hγ Q)
  let Q : ℕ → Finset Ed := fun n ↦
    Nat.rec (stage Q₀) (fun j Qj ↦ stage (Qj \ removed j)) n
  have hQ0 : Q 0 = stage Q₀ := rfl
  have hQs : ∀ j, Q (j + 1) = stage (Q j \ removed j) := fun j ↦ rfl
  let A : Finset Ed → ℝ := fun P ↦ ∑ x, r x *
    (Module.finrank ℝ (⨆ e ∈ P.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) : ℝ)
  have hform : ∀ Pa Pb : Finset Ed, ∑ x, r x *
      ((Module.finrank ℝ (⨆ e ∈ Pa.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) : ℝ) -
        Module.finrank ℝ (⨆ e ∈ Pb.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H)) =
      A Pa - A Pb := by
    intro Pa Pb
    simp only [A, mul_sub, Finset.sum_sub_distrib]
  have hAmono : ∀ Pa Pb : Finset Ed, Pb ⊆ Pa → A Pb ≤ A Pa := by
    intro Pa Pb h
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hr x)
    exact Nat.cast_le.2 (Submodule.finrank_mono (PruningProcess.span_mono meets dir h x))
  have hAnn : ∀ P, 0 ≤ A P := fun P ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hr x) (Nat.cast_nonneg _)
  have hAd : A Q₀ ≤ d * ∑ x, r x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have h1 : Module.finrank ℝ
        (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) ≤ d :=
      (Submodule.finrank_mono (iSup₂_le fun e _ ↦ hdir e x)).trans (hE x)
    have h2 : (Module.finrank ℝ
        (⨆ e ∈ Q₀.filter (fun e ↦ x ∈ meets e), dir e x : Submodule ℝ H) : ℝ) ≤ d :=
      Nat.cast_le.2 h1
    calc r x * _ ≤ r x * d := mul_le_mul_of_nonneg_left h2 (hr x)
      _ = d * r x := mul_comm _ _
  have hsub : ∀ j, Q (j + 1) ⊆ Q j \ removed j := fun j ↦ by
    rw [hQs]; exact (hst _).1
  refine ⟨Q, ?_, fun j _ ↦ hsub j, ?_, ?_⟩
  · rw [hQ0]; exact (hst _).1
  · intro j _
    cases j with
    | zero => rw [hQ0]; exact (hst _).2.1
    | succ j => rw [hQs]; exact (hst _).2.1
  · have h0 : ∑ e ∈ Q₀ \ Q 0, wt e ≤ γ * (A Q₀ - A (Q 0)) := by
      have := (hst Q₀).2.2
      rw [hform] at this
      exact this
    have hj : ∀ j, ∑ e ∈ (Q j \ removed j) \ Q (j + 1), wt e ≤
        γ * (A (Q j) - A (Q (j + 1))) := by
      intro j
      have h := (hst (Q j \ removed j)).2.2
      rw [hform] at h
      have h' : A (Q j \ removed j) ≤ A (Q j) := hAmono _ _ Finset.sdiff_subset
      have : γ * (A (Q j \ removed j) - A (Q (j + 1))) ≤ γ * (A (Q j) - A (Q (j + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ
      rw [hQs] at this ⊢
      exact h.trans this
    have hsum : ∑ j ∈ Finset.range J, ∑ e ∈ (Q j \ removed j) \ Q (j + 1), wt e ≤
        γ * (A (Q 0) - A (Q J)) := by
      calc _ ≤ ∑ j ∈ Finset.range J, γ * (A (Q j) - A (Q (j + 1))) :=
            Finset.sum_le_sum fun j _ ↦ hj j
        _ = γ * (A (Q 0) - A (Q J)) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub']
    have h3 : γ * (A Q₀ - A (Q 0) + (A (Q 0) - A (Q J))) ≤ γ * A Q₀ :=
      mul_le_mul_of_nonneg_left (by linarith [hAnn (Q J)]) hγ
    have h4 : γ * A Q₀ ≤ γ * (d * ∑ x, r x) := mul_le_mul_of_nonneg_left hAd hγ
    nlinarith [h0, hsum, h3, h4]

end MultilinearJumps

end
