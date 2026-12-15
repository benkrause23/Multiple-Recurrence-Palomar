module

public import MultipleRecurrence.Analysis.LevelSpanningTrial
public import MultipleRecurrence.Analysis.TrialEscape
public import MultipleRecurrence.Analysis.TrialMarginal
public import MultipleRecurrence.Analysis.ProductPushforward
public import MultipleRecurrence.Analysis.BatchFailure

/-! # The failure probability of one batch in the level space (descent of Theorem 8.1)

In the level space `(Is → ZMod q × ZMod q) × (It → TrialRand)` the event that the `R` trial
vectors of batch `k₀` at a parent do not span the parent's site span has weight at most `1/4`
(source lines 817–821, 826–829): `trial_marginal` reduces to the batch space, the read-off map is
pushed forward to `trialLaw`, and `batch_failure_le` with the escape bound of `trial_escape`
applies. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Progression.Level

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d : ℕ}
variable {q : ℕ} [Fact q.Prime] {R : Type} [Fintype R] [DecidableEq R]

theorem filter_sum_congr {T : Type*} (a b : Fintype T) (P : T → Prop)
    (da db : DecidablePred P) (f : T → ℝ) :
    @Finset.sum T ℝ _ (@Finset.filter T P da (@Finset.univ T a)) f =
      @Finset.sum T ℝ _ (@Finset.filter T P db (@Finset.univ T b)) f := by
  cases Subsingleton.elim a b
  cases Subsingleton.elim da db
  rfl

open Classical in
/-- Pushing the read-off map forward along a batch of trials. -/
theorem batch_push (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (π : R → ℝ) (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d))
    (Q : Finset (R × ZMod q × ZMod q)) {D : ℝ} (dm : (a : Fin m) → Ω a)
    (i : Fin m) (y : ZMod q) (u : Ω i) {Rt : ℕ} (n : Fin Rt → ZMod q) (c : ℝ)
    (P : (Fin Rt → TrialRand Ω R d) → Prop) :
    ∑ ζ : Fin Rt → Fin m → TrialRand Ω R d, (if P (fun w ↦ asmT i u (ζ w)) then
      c * ∏ w, ∏ a, coordK dm b h π T L Q D i y u a (n w) (ζ w a) else 0) =
    ∑ ξs : Fin Rt → TrialRand Ω R d, (if P ξs then
      c * ∏ w, trialLaw b h π T L Q D i y u (n w) (ξs w) else 0) := by
  have hpf := sum_prod_pushforward (Comp := Fin Rt) (Ξ := Fin m → TrialRand Ω R d)
    (Y := fun _ : Fin Rt ↦ TrialRand Ω R d)
    (fun w s ↦ ∏ a, coordK dm b h π T L Q D i y u a (n w) (s a))
    (fun _ s ↦ asmT i u s) (fun ξs ↦ if P ξs then c else 0)
  simp only [sum_fiber] at hpf
  have e1 : ∀ ζ : Fin Rt → Fin m → TrialRand Ω R d,
      (if P (fun w ↦ asmT i u (ζ w)) then
        c * ∏ w, ∏ a, coordK dm b h π T L Q D i y u a (n w) (ζ w a) else 0) =
      (∏ w, ∏ a, coordK dm b h π T L Q D i y u a (n w) (ζ w a)) *
        (if P (fun w ↦ asmT i u (ζ w)) then c else 0) := by
    intro ζ
    split_ifs <;> simp [mul_comm]
  have e2 : ∀ ξs : Fin Rt → TrialRand Ω R d,
      (if P ξs then c * ∏ w, trialLaw b h π T L Q D i y u (n w) (ξs w) else 0) =
      (∏ w, trialLaw b h π T L Q D i y u (n w) (ξs w)) * (if P ξs then c else 0) := by
    intro ξs
    split_ifs <;> simp [mul_comm]
  simp only [e1, e2]
  convert hpf using 2 <;> exact Finset.ext (fun _ ↦ by simp)

open Classical in
/-- The weight of the failure event of one batch, as a sum over the batch space. -/
theorem batch_space_weight (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (π : R → ℝ) (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d))
    (Q : Finset (R × ZMod q × ZMod q)) {D : ℝ} (dm : (a : Fin m) → Ω a)
    (i : Fin m) (y : ZMod q) (u : Ω i)
    {Rt : ℕ} {Is : Type} [Fintype Is] [DecidableEq Is] {It : Type} [Fintype It]
    (κ : It → (Is → ZMod q × ZMod q) → TrialRand Ω R d → ℝ) (k₀ : Is)
    (e : Fin Rt → Fin m → It) (he : ∀ w, Function.Injective (e w))
    (hdisj : Pairwise fun w w' ↦ ∀ c c', e w c ≠ e w' c') (c0 : ZMod q)
    (hκ : ∀ w a (ω : Is → ZMod q × ZMod q), κ (e w a) ω =
      coordK dm b h π T L Q D i y u a
        (c0 + (ω k₀).1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * (ω k₀).2))
    (hκ1 : ∀ j ω, ∑ s, κ j ω s = 1) :
    ∑ ωξ ∈ Finset.univ.filter (fun ωξ : (Is → ZMod q × ZMod q) × (It → TrialRand Ω R d) ↦
        Submodule.span ℝ (Set.range fun w : Fin Rt ↦ trialVec b T L Q i y u
          (c0 + (ωξ.1 k₀).1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * (ωξ.1 k₀).2)
          (asmT i u (fun a ↦ ωξ.2 (e w a)))) ≠ siteSpan b T L Q i y u),
      (∏ _j : Is, ((q : ℝ)⁻¹) ^ 2) * ∏ j, κ j ωξ.1 (ωξ.2 j) =
    ∑ ω ∈ Finset.univ.filter (fun ω : (ZMod q × ZMod q) × (Fin Rt → TrialRand Ω R d) ↦
        Submodule.span ℝ (Set.range fun w : Fin Rt ↦ trialVec b T L Q i y u
          (c0 + ω.1.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2) (ω.2 w)) ≠
          siteSpan b T L Q i y u),
      ((q : ℝ)⁻¹) ^ 2 * ∏ w₀ : Fin Rt,
        trialLaw b h π T L Q D i y u
          (c0 + ω.1.1 + (((w₀ : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2) (ω.2 w₀) := by
  have hq : (q : ℝ) ≠ 0 := by
    have := (Fact.out : q.Prime).pos
    exact_mod_cast this.ne'
  have hp1 : ∑ _x : ZMod q × ZMod q, ((q : ℝ)⁻¹) ^ 2 = 1 := by
    simp [ZMod.card]
    field_simp
  have hmarg := trial_marginal (Is := Is) (It := It) (X := ZMod q × ZMod q)
    (Ξ := TrialRand Ω R d) (Comp := Fin m) (Nn := ZMod q) (fun _ ↦ ((q : ℝ)⁻¹) ^ 2) hp1 κ hκ1 k₀
    e he hdisj (fun w x ↦ c0 + x.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * x.2)
    (fun a n s ↦ coordK dm b h π T L Q D i y u a n s) hκ
    (fun xζ ↦ Submodule.span ℝ (Set.range fun w : Fin Rt ↦ trialVec b T L Q i y u
          (c0 + xζ.1.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * xζ.1.2) (asmT i u (xζ.2 w))) ≠
          siteSpan b T L Q i y u)
  dsimp only at hmarg
  refine Eq.trans ?_ (hmarg.trans ?_)
  · exact filter_sum_congr _ _ _ _ _ _
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => ?_
  convert batch_push (D := D) b h π T L Q dm i y u
    (fun w ↦ c0 + x + (((w : ℕ) + 1 : ℕ) : ZMod q) * x1)
    ((q : ℝ)⁻¹ ^ 2) (fun ξs ↦ Submodule.span ℝ (Set.range fun w : Fin Rt ↦ trialVec b T L Q i y u
      (c0 + x + (((w : ℕ) + 1 : ℕ) : ZMod q) * x1) (ξs w)) ≠ siteSpan b T L Q i y u) using 2 <;>
    first | exact Finset.ext (fun _ ↦ by simp) | congr!

theorem siteSpan_le_blockE (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q)) (i : Fin m) (y : ZMod q)
    (u : Ω i) : siteSpan b T L Q i y u ≤ blockE i u :=
  iSup₂_le fun en _ ↦ dir_le_vblock L en (Sum.inr ⟨i, (y, u)⟩)

open Classical in
/-- The failure event of one batch has weight at most `1/4`. -/
theorem batch_failure_bound (b : Fin m → ℤ) (hd : 1 ≤ d) (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1) (π : R → ℝ)
    (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d))
    {D : ℝ} (hD : 0 < D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    {γ : ℝ} (hγ : 0 < γ) (Q : Finset (R × ZMod q × ZMod q))
    (i : Fin m) (y : ZMod q) (u : Ω i) (hr : siteSpan b T L Q i y u ≠ ⊥ → 0 < h i u y)
    (hpruned : ∀ W : Submodule ℝ (Amb Ω d), W < siteSpan b T L Q i y u →
      γ * ((q : ℝ)⁻¹ * h i u y) ≤
        ∑ en ∈ Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en ∧
          ¬ dir L en (Sum.inr ⟨i, (y, u)⟩) ≤ W), edgeMass b h π T en)
    {Rt : ℕ} (hRtq : Rt < q) (hRt : 100 * (d : ℝ) ^ 2 / (γ / (d * D)) ^ 2 ≤ Rt)
    (c0 : ZMod q) :
    ∑ ω ∈ Finset.univ.filter (fun ω : (ZMod q × ZMod q) × (Fin Rt → TrialRand Ω R d) ↦
        Submodule.span ℝ (Set.range fun w : Fin Rt ↦ trialVec b T L Q i y u
          (c0 + ω.1.1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2) (ω.2 w)) ≠
          siteSpan b T L Q i y u),
      ((q : ℝ)⁻¹) ^ 2 * ∏ w₀ : Fin Rt,
        trialLaw b h π T L Q D i y u
          (c0 + ω.1.1 + (((w₀ : ℕ) + 1 : ℕ) : ZMod q) * ω.1.2) (ω.2 w₀) ≤ 1 / 4 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ'pos : 0 < γ / (d * D) := by positivity
  have hRt0 : 1 ≤ Rt := by
    have h1 : (0 : ℝ) < 100 * (d : ℝ) ^ 2 / (γ / (d * D)) ^ 2 := by positivity
    have h2 : (0 : ℝ) < Rt := lt_of_lt_of_le h1 hRt
    exact_mod_cast h2
  have hκ0 : ∀ n s, 0 ≤ trialLaw b h π T L Q D i y u n s := fun n s ↦
    (trialLaw_law b h hh0 hh1 π hπ0 T L Q hD.le hπD i y u n).1 s
  have hκ1 : ∀ n, ∑ s, trialLaw b h π T L Q D i y u n s = 1 := fun n ↦
    (trialLaw_law b h hh0 hh1 π hπ0 T L Q hD.le hπD i y u n).2
  have hesc : ∀ W' : Submodule ℝ (Amb Ω d), W' ≤ siteSpan b T L Q i y u →
      W' ≠ siteSpan b T L Q i y u → γ / (d * D) ≤ ∑ n : ZMod q, ∑ s : TrialRand Ω R d,
        (q : ℝ)⁻¹ * trialLaw b h π T L Q D i y u n s *
          (if trialVec b T L Q i y u n s ∈ W' then 0 else 1) := by
    intro W' h1 h2
    have hbot : siteSpan b T L Q i y u ≠ ⊥ := by
      intro hb
      apply h2
      rw [hb] at h1 ⊢
      exact le_bot_iff.1 h1
    exact trial_escape b hd h hh0 hh1 π hπ0 T L Q hD hπD hγ.le i y u (hr hbot) hpruned W' h1 h2
  have hmain := batch_failure_le hRtq hRt0 c0 (fun n s ↦ trialLaw b h π T L Q D i y u n s) hκ0
    hκ1 (siteSpan b T L Q i y u) (fun n s ↦ trialVec b T L Q i y u n s)
    (fun n s ↦ trialVec_mem_siteSpan b T L Q i y u n s) hκ'pos hesc
  refine hmain.trans ?_
  have hF : (Module.finrank ℝ (siteSpan b T L Q i y u) : ℝ) ≤ d := by
    have := Submodule.finrank_mono (siteSpan_le_blockE b T L Q i y u)
    rw [finrank_blockE] at this
    exact_mod_cast this
  have hF0 : (0 : ℝ) ≤ Module.finrank ℝ (siteSpan b T L Q i y u) := Nat.cast_nonneg _
  have hk2 : 0 < (γ / (d * D)) ^ 2 := by positivity
  have hRt1 : 100 * (d : ℝ) ^ 2 ≤ Rt * (γ / (d * D)) ^ 2 := by
    rwa [div_le_iff₀ hk2] at hRt
  have hRtpos : (0 : ℝ) < Rt := by exact_mod_cast hRt0
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul hF hF hF0 (by linarith)]

end MultilinearJumps.Progression.Level

end
