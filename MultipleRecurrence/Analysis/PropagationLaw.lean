module

public import MultipleRecurrence.Analysis.PropagationLawInterval
public import MultipleRecurrence.Analysis.PruningStagePos
public import MultipleRecurrence.Analysis.PruningStage
public import MultipleRecurrence.Analysis.EdgeMasses
public import MultipleRecurrence.Analysis.RetainedRanks
public import MultipleRecurrence.Analysis.ProgressionLemmas
public import Mathlib.Tactic

/-! # Theorem 8.1: assembly from the parameter choice and the descent outcome

The conditional form of the propagation theorem: the pruning stage, the per-interval shared spaces
and the retained-rank count are assembled (source lines 771–830). -/

@[expose] public section

namespace MultilinearJumps
namespace Propagation

open MultilinearJumps.Descent MultilinearJumps.Progression MultilinearJumps.Propagation

theorem rank_ge {R : Type} {q : ℕ} (K : R → ℕ) (ends : ℕ → ℕ) (Jn : ℕ) (he0 : ends 0 = 0)
    (Q : ℕ → Finset (R × ZMod q × ZMod q))
    (hQs : ∀ j < Jn, ∀ en ∈ Q (j + 1),
      en ∈ Q j ∧ ¬ (ends j ≤ K en.1 ∧ K en.1 < ends (j + 1))) :
    ∀ j ≤ Jn, ∀ en ∈ Q j, ends j ≤ K en.1 := by
  intro j
  induction j with
  | zero => intro _ en _; rw [he0]; exact Nat.zero_le _
  | succ j ih =>
    intro hj en hen
    obtain ⟨h1, h2⟩ := hQs j (by omega) en hen
    have := ih (by omega) en h1
    by_contra hcon
    exact h2 ⟨this, by omega⟩

set_option linter.unusedFintypeInType false in
open Classical in
theorem items_wt_le {R : Type} [Fintype R] {q : ℕ} [NeZero q] (K : R → ℕ) (ends : ℕ → ℕ)
    (hmono : StrictMono ends) (f : R × ZMod q × ZMod q → ℝ) (hf0 : ∀ en, 0 ≤ f en)
    (π : R → ℝ) (hE : ∀ e, ∑ x : ZMod q, ∑ n : ZMod q, f (e, x, n) = π e)
    (items : Finset (Σ _ : ℕ, R × ZMod q × ZMod q))
    (hr : ∀ it ∈ items, ends it.1 ≤ K it.2.1 ∧ K it.2.1 < ends (it.1 + 1)) (e : R) :
    ∑ it ∈ items.filter (fun it ↦ it.2.1 = e), f it.2 ≤ π e := by
  have hinj : Set.InjOn (fun it : (Σ _ : ℕ, R × ZMod q × ZMod q) ↦ it.2)
      ↑(items.filter (fun it ↦ it.2.1 = e)) := by
    rintro ⟨j, en⟩ hit ⟨j', en'⟩ hit' heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hit hit'
    simp only at heq
    subst heq
    have h1 := hr _ hit.1
    have h2 := hr _ hit'.1
    have := Progression.Stage.idx_unique ends hmono h1 h2
    simp only at this
    subst this
    rfl
  rw [← Finset.sum_image hinj]
  calc ∑ en ∈ (items.filter (fun it ↦ it.2.1 = e)).image (fun it ↦ it.2), f en
      ≤ ∑ en ∈ (Finset.univ : Finset (ZMod q × ZMod q)).image (fun xn ↦ (e, xn)), f en := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun en _ _ ↦ hf0 en)
        intro en hen
        obtain ⟨it, hit, rfl⟩ := Finset.mem_image.1 hen
        have := (Finset.mem_filter.1 hit).2
        exact Finset.mem_image.2 ⟨it.2.2, Finset.mem_univ _, by rw [← this]⟩
    _ = ∑ xn : ZMod q × ZMod q, f (e, xn) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact (Prod.mk.inj hab).2
    _ = π e := by rw [Fintype.sum_prod_type]; exact hE e

set_option linter.unusedFintypeInType false in
theorem L_le_of_labels {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)]
    {d q : ℕ} {R : Type} (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d))
    (hL : ∀ e, ∀ v ∈ L e, ∀ i u, u ≠ T e i → v i u = 0)
    (Q : Finset (R × ZMod q × ZMod q)) (en : R × ZMod q × ZMod q) (hen : en ∈ Q)
    (U : Submodule ℝ (Amb Ω d)) (hU : ∀ k, labelSpan b T L Q k (T en.1 k) ≤ U) :
    L en.1 ≤ U := by
  intro v hv
  rw [eq_sum_proj (T en.1) v (hL en.1 v hv)]
  refine Submodule.sum_mem _ fun k _ ↦ hU k ?_
  classical
  unfold labelSpan
  refine (Submodule.mem_iSup_of_mem en (Submodule.mem_iSup_of_mem ?_ ?_))
  · exact Finset.mem_filter.2 ⟨hen, (mem_meets_inl b T en k _).2 rfl⟩
  · exact ⟨v, hv, rfl⟩

end Propagation

open MultilinearJumps.Descent MultilinearJumps.Progression MultilinearJumps.Propagation

set_option linter.unusedVariables false in
open Classical in
theorem propagation_of_outcomes (m : ℕ) (hm : 2 ≤ m) (b : Fin m → ℤ)
    (hb : Function.Injective b) (Csep : ℝ) (hCsep : 1 ≤ Csep)
    (hpar : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (p : ℝ) (d : ℕ) (B D δ : ℝ) (N : ℕ),
        2 ≤ p → 1 ≤ d → 1 ≤ B → 1 ≤ D → 0 < δ → δ < 1 → (N : ℝ) ≤ m * Real.exp p →
        ∃ (A t Lv J Rt r P₁ G₀ : ℕ),
          1 ≤ A ∧ 100 * m * d * B / δ ≤ A ∧
          (A : ℝ) ≤ (2 + p + d + B + D + δ⁻¹) ^ C₀ ∧
          4 * (N : ℝ) * d ^ 2 / (2 ^ t * (δ / (100 * m * d) *
            (δ * Real.exp (-p) / (100 * m * D)) / (d * D)) ^ 2) < 1 ∧
          1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + t)⌉₊ ≤ Lv ∧
          100 * (d : ℝ) ^ 2 / (δ / (100 * m * d) / (d * D)) ^ 2 ≤ Rt ∧
          (Rt : ℝ) < (2 + p + d + B + D + δ⁻¹) ^ C₀ ∧
          (∀ a i, ((|b a - b i| : ℤ) : ℝ) < (2 + p + d + B + D + δ⁻¹) ^ C₀) ∧
          ((m * (valSet b Rt Lv).card ^ t *
            (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1)) : ℕ) : ℝ) * (1 / 4) ^ J < 1 ∧
          d * m * ((1 + t * (valSet b Rt Lv).card) ^ (2 * (m - 1)) *
            (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1))) ≤ r ∧
          m * (d * d * m * ((m + 1) ^ Lv *
            (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1)))) ≤ P₁ ∧
          1 ≤ G₀ ∧ (2 + p + d + ((r + (r + 1) * P₁ : ℕ) : ℝ)) ^ Csep ≤ G₀ ∧
          2 * ((A : ℝ) + 1) * (((r + 2) * G₀ : ℕ) : ℝ) * B ≤
            δ * (2 + p + d + B + D + δ⁻¹) ^ C₀)
    (hdesc : ∀ {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d t : ℕ}
      {q : ℕ} [Fact q.Prime] {R : Type} [Fintype R] [DecidableEq R]
      (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q)
      (hd : 1 ≤ d) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y)
      (hh1 : ∀ i y, ∑ u, h i u y = 1) (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
      (L : R → Submodule ℝ (Amb Ω d)) (hL : ∀ e, ∀ v ∈ L e, ∀ a w, w ≠ T e a → v a w = 0)
      {D : ℝ} (hD : 0 < D)
      (hπD : ∀ τ : (i : Fin m) → Ω i,
        ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
          D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
      {γ : ℝ} (hγ : 0 < γ) (Q : Finset (R × ZMod q × ZMod q))
      (hQpos : ∀ en ∈ Q, 0 < edgeMass b h π T en)
      (hpruned : ∀ (i : Fin m) (y : ZMod q) (u : Ω i) (W : Submodule ℝ (Amb Ω d)),
        W < siteSpan b T L Q i y u →
        γ * ((q : ℝ)⁻¹ * h i u y) ≤
          ∑ en ∈ Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en ∧
            ¬ dir L en (Sum.inr ⟨i, (y, u)⟩) ≤ W), edgeMass b h π T en)
      {Lv J Rt : ℕ} (hLv : 1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + t)⌉₊ ≤ Lv)
      (hRtq : Rt < q) (hRt : 100 * (d : ℝ) ^ 2 / (γ / (d * D)) ^ 2 ≤ Rt)
      (hJ : ((m * (valSet b Rt Lv).card ^ t *
        (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1)) : ℕ) : ℝ) * (1 / 4) ^ J < 1)
      (Y : ZMod q) (Z : Fin t → ZMod q) (mk0 : (Fin t → Fin 2) → (a : Fin m) → Ω a),
      ∃ (Zaux : Fin (Lv * J * 2) → ZMod q) (mark : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a)
        (trials : FormalVec t (Lv * J * 2) → Fin m →
          Finset (R × Finset (FormalVec t (Lv * J * 2) × Fin m))),
        (∀ c₀ a, mark (start c₀) a = mk0 c₀ a) ∧
        (∀ c i, (trials c i).card ≤ d) ∧
        (∀ c i, ∀ a ∈ trials c i, ∃ en ∈ Q, en.1 = a.1) ∧
        (∀ c₀ i₀ p i c, IsDesc b Lv J Rt c₀ i₀ p i c → ¬ IsTerminal (m := m) c →
          ∀ a ∈ trials c i, ∀ ch ∈ a.2, IsDesc b Lv J Rt c₀ i₀ (p ++ [ch.2]) ch.2 ch.1) ∧
        (∀ c₀ i₀ p i c, IsDesc b Lv J Rt c₀ i₀ p i c → ¬ IsTerminal (m := m) c →
          siteSpan b T L Q i (site q c Y Z Zaux) (mark c i) ≤
            ⨆ a ∈ trials c i, (L a.1 ⊔ ⨆ ch ∈ a.2,
              siteSpan b T L Q ch.2 (site q ch.1 Y Z Zaux) (mark ch.1 ch.2)))) :
    ∃ C : ℝ, ∀ (p : ℝ) (d : ℕ) (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
      (q : ℕ) [Fact q.Prime]
      (h : (i : Fin m) → Ω i → ZMod q → ℝ)
      (R : Type) [Fintype R] (π : R → ℝ) (T : R → (i : Fin m) → Ω i) (K : R → ℕ)
      (L : R → Submodule ℝ ((i : Fin m) → Ω i → Fin d → ℝ))
      (B D hη δ : ℝ) (μ : (i : Fin m) → Ω i → ℝ) (η : ℕ → ℝ),
      2 ≤ p → 1 ≤ d → (∀ i, (Fintype.card (Ω i) : ℝ) ≤ Real.exp p) →
      (∀ i u y, 0 ≤ h i u y) → (∀ i y, ∑ u, h i u y = 1) →
      (∀ e, 0 ≤ π e) → ∑ e, π e ≤ 1 →
      (∀ e, ∀ v ∈ L e, ∀ i u, u ≠ T e i → v i u = 0) →
      1 ≤ B → 1 ≤ D →
      (∀ i u, 0 ≤ μ i u) → (∀ i, ∑ u, μ i u = 1) →
      (∀ k, 0 ≤ η k) → (∀ s : Finset ℕ, ∑ k ∈ s, η k ≤ 1) → (∀ k, η k ≤ hη) →
      -- (prop:bounds), first inequality: π(T) ≤ D ν(T)
      (∀ τ : (i : Fin m) → Ω i,
        ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
          D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n)) →
      -- (prop:bounds), second inequality: π(K = k, u_i = u) ≤ B η(k) μ_i(u)
      (∀ (k : ℕ) (i : Fin m) (u : Ω i),
        ∑ e ∈ Finset.univ.filter (fun e ↦ K e = k ∧ T e i = u), π e ≤ B * η k * μ i u) →
      -- (prop:sep), with g(M) = (2 + p + d + M)^Csep
      (∀ (e : R) (M : ℕ) (es : Fin M → R),
        (2 + p + d + M) ^ Csep ≤ K e →
        (∀ j, (K e : ℝ) + (2 + p + d + M) ^ Csep ≤ K (es j)) →
        ¬ (L e ≤ ⨆ j, L (es j))) →
      0 < δ → δ < 1 →
      hη ≤ (2 + p + d + B + D + δ⁻¹) ^ (-C) →
      (2 + p + d + B + D + δ⁻¹) ^ C ≤ q →
      ∑ e, π e < δ := by
  obtain ⟨C₀, hC₀, hpar'⟩ := hpar
  refine ⟨C₀ + 1, ?_⟩
  intro p d Ω _ _ q _ h R _ π T K L B D hη δ μ η hp hd hcard hh0 hh1 hπ0 hπ1 hL hB hD hμ0 hμ1
    hη0 hη1 hηh hb1 hb2 hsep hδ0 hδ1 hηU hUq
  by_contra hcon
  have hδπ : δ ≤ ∑ e, π e := not_lt.1 hcon
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set U : ℝ := 2 + p + d + B + D + δ⁻¹ with hUdef
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hU1 : 1 < U := by
    have : 0 < δ⁻¹ := inv_pos.2 hδ0
    simp only [hUdef]; linarith
  have hU0 : 0 < U := by linarith
  -- parameters
  have hN : ((∑ i, Fintype.card (Ω i) : ℕ) : ℝ) ≤ m * Real.exp p := by
    push_cast
    calc ∑ i, (Fintype.card (Ω i) : ℝ) ≤ ∑ _i : Fin m, Real.exp p :=
          Finset.sum_le_sum fun i _ ↦ hcard i
      _ = m * Real.exp p := by simp
  obtain ⟨A, t, Lv, J, Rt, r, P₁, G₀, hA1, hAδ, hAU, ht, hLv, hRt, hRtU, hbU, hJ, hr, hP₁, hG₀,
    hGsep, hfinal⟩ := hpar' p d B D δ _ hp hd hB hD hδ0 hδ1 hN
  have hUC0C : U ^ C₀ ≤ U ^ (C₀ + 1) :=
    Real.rpow_le_rpow_of_exponent_le hU1.le (by linarith)
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA1
  have hηA : ∀ k, η k ≤ 1 / A := by
    intro k
    refine (hηh k).trans (hηU.trans ?_)
    rw [Real.rpow_neg hU0.le, one_div]
    exact inv_anti₀ hAR (hAU.trans hUC0C)
  have hRtq : Rt < q := by
    have := hRtU.trans_le (hUC0C.trans hUq)
    exact_mod_cast this
  have hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q := by
    intro a i hai
    refine ⟨fun e ↦ hai (hb e), ?_⟩
    have := (hbU a i).trans_le (hUC0C.trans hUq)
    exact_mod_cast this
  have hdpos : (0 : ℝ) < d := by linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hγ : 0 < δ / (100 * m * d) := by positivity
  have hτ : 0 < δ * Real.exp (-p) / (100 * m * D) := by
    have : 0 < D := by linarith
    positivity
  -- pruning
  obtain ⟨Jn, ends, Q, hJn, he0, hKe, hmono, hmass, hQs, hQpos, hinv, hret⟩ :=
    Progression.pruning_stage_pos b (by omega) hd h hh0 hh1 π hπ0 T K L (by linarith)
      (by linarith) μ hμ0 hμ1 η hη0 hη1 hcard hb1 hb2 hδ0 hδπ A hA1 hAδ hηA
      (Finset.univ.sup K) (fun e ↦ Finset.le_sup (f := K) (Finset.mem_univ e))
  have hQs' : ∀ j < Jn, ∀ en ∈ Q (j + 1),
      en ∈ Q j ∧ ¬ (ends j ≤ K en.1 ∧ K en.1 < ends (j + 1)) := by
    intro j hj en hen
    have := Finset.mem_sdiff.1 (hQs j hj hen)
    exact ⟨this.1, fun hc ↦ this.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)⟩
  have hrank := rank_ge K ends Jn he0 Q hQs'
  -- the data of one interval
  have hint : ∀ j : ℕ, ∃ (S : Submodule ℝ (Amb Ω d)) (A : (i : Fin m) → Ω i → Finset R),
      Module.finrank ℝ S ≤ r ∧
      ∀ i u, (A i u).card ≤ d * d * m * ((m + 1) ^ Lv *
          (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1))) ∧
        (j < Jn → (∀ x ∈ A i u, ends (j + 1) ≤ K x) ∧
          (δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i u y →
            labelSpan b T L (Q (j + 1)) i u ≤ S ⊔ ⨆ x ∈ A i u, L x)) := by
    intro j
    by_cases hj : j < Jn
    · have hj1 : j + 1 ≤ Jn := hj
      obtain ⟨S, A, hS, hA⟩ := interval_space hm b hb hd h hh0 hh1 π hπ0 T L (D := D)
        (by linarith) hb1 hγ hτ (Q (j + 1))
        (fun i u W hW ↦ by
          have := hinv (j + 1) hj1 (Sum.inl ⟨i, u⟩) W hW
          convert this using 2; rfl)
        ht hLv
        (fun Y Z mk0 ↦ hdesc hbq hd h hh0 hh1 π hπ0 T L (fun e v hv a w ↦ hL e v hv a w)
          (by linarith) hb1 hγ (Q (j + 1)) (hQpos (j + 1) hj1)
          (fun i y u W hW ↦ by
            have := hinv (j + 1) hj1 (Sum.inr ⟨i, (y, u)⟩) W hW
            convert this using 2; rfl)
          hLv hRtq hRt hJ Y Z mk0)
      refine ⟨S, A, (hS.trans hr), fun i u ↦ ⟨(hA i u).1, fun _ ↦ ⟨fun x hx ↦ ?_, (hA i u).2.2⟩⟩⟩
      obtain ⟨en, hen, rfl⟩ := (hA i u).2.1 x hx
      exact hrank (j + 1) hj1 en hen
    · exact ⟨⊥, fun _ _ ↦ ∅, by simp, fun i u ↦ ⟨by simp, fun h' ↦ absurd h' hj⟩⟩
  choose Sj Aj hSr hA using hint
  -- the items
  obtain ⟨items, hitems⟩ : ∃ items : Finset (Σ _ : ℕ, R × ZMod q × ZMod q),
      items = (Finset.range Jn).sigma (fun j ↦ (Q j).filter (fun en ↦
        ends j ≤ K en.1 ∧ K en.1 < ends (j + 1) ∧
        (∀ i, labelSpan b T L (Q j) i (T en.1 i) = labelSpan b T L (Q (j + 1)) i (T en.1 i)) ∧
        (∀ i, δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i (T en.1 i) y))) :=
    ⟨_, rfl⟩
  have hmem : ∀ it ∈ items, it.1 < Jn ∧ it.2 ∈ Q it.1 ∧
      (ends it.1 ≤ K it.2.1 ∧ K it.2.1 < ends (it.1 + 1) ∧
        (∀ i, labelSpan b T L (Q it.1) i (T it.2.1 i) =
          labelSpan b T L (Q (it.1 + 1)) i (T it.2.1 i)) ∧
        (∀ i, δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i (T it.2.1 i) y)) := by
    intro it hit
    rw [hitems, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hit
    exact ⟨hit.1, hit.2.1, hit.2.2⟩
  have hf0 : ∀ en, 0 ≤ edgeMass b h π T en := Stage.edgeMass_nonneg b h hh0 π hπ0 T
  have hE : ∀ e, ∑ x : ZMod q, ∑ n : ZMod q, edgeMass b h π T (e, x, n) = π e :=
    (MultilinearJumps.edge_mass_properties b Ω q h hh0 hh1 R π hπ0 T (by linarith) hb1).1
  have : FiniteDimensional ℝ (Amb Ω d) := inferInstance
  have hBh : 0 ≤ B := by linarith
  have key := retained_mass_le (V := Amb Ω d) K L π items (fun it ↦ it.2.1)
    (fun it ↦ edgeMass b h π T it.2) (fun it _ ↦ hf0 _)
    (fun e ↦ items_wt_le K ends hmono (edgeMass b h π T) hf0 π hE items
      (fun it hit ↦ ⟨(hmem it hit).2.2.1, (hmem it hit).2.2.2.1⟩) e)
    ends (fun it ↦ it.1)
    (fun it hit ↦ ⟨(hmem it hit).1, (hmem it hit).2.2.1, (hmem it hit).2.2.2.1⟩)
    Sj (fun _ ↦ inferInstance) (r := r) (fun j ↦ hSr j)
    (fun it ↦ Finset.univ.biUnion fun k : Fin m ↦ Aj it.1 k (T it.2.1 k)) (P₁ := P₁)
    (fun it _ ↦ by
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun k _ ↦ (hA it.1 k _ ).1).trans ?_
      simpa using hP₁)
    (fun it hit x hx ↦ by
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx
      exact ((hA it.1 k _).2 (hmem it hit).1).1 x hk)
    (fun it hit ↦ by
      refine L_le_of_labels b T L hL (Q it.1) it.2 (hmem it hit).2.1 _ fun k ↦ ?_
      have hlab := (hmem it hit).2.2.2.2.2 k
      have h1 := ((hA it.1 k (T it.2.1 k)).2 (hmem it hit).1).2 hlab
      rw [(hmem it hit).2.2.2.2.1 k]
      refine h1.trans (sup_le_sup_left (iSup₂_le fun x hx ↦ ?_) _)
      exact le_iSup₂_of_le x (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hx⟩) le_rfl)
    (fun x M es hM hGx hGes ↦ by
      have hbase : (2 + p + d + (M : ℝ)) ^ Csep ≤ G₀ := by
        refine le_trans ?_ hGsep
        refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        have : (M : ℝ) ≤ ((r + (r + 1) * P₁ : ℕ) : ℝ) := by exact_mod_cast hM
        linarith
      refine hsep x M es (hbase.trans (by exact_mod_cast hGx)) fun j ↦ ?_
      have := hGes j
      have h2 : ((K x + G₀ : ℕ) : ℝ) ≤ K (es j) := by exact_mod_cast this
      push_cast at h2
      linarith)
    hG₀ (Bh := B * hη)
    (fun k ↦ by
      have hi : (⟨0, by omega⟩ : Fin m) = ⟨0, by omega⟩ := rfl
      set i₀ : Fin m := ⟨0, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun e ↦ K e = k))
        (t := Finset.univ) (g := fun e ↦ T e i₀) (f := π) (fun _ _ ↦ Finset.mem_univ _)]
      calc _ ≤ ∑ u : Ω i₀, B * η k * μ i₀ u := by
            refine Finset.sum_le_sum fun u _ ↦ le_trans (le_of_eq ?_) (hb2 k i₀ u)
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        _ = B * η k := by rw [← Finset.mul_sum, hμ1, mul_one]
        _ ≤ B * hη := mul_le_mul_of_nonneg_left (hηh k) hBh)
  -- the contradiction
  have hsum : ∑ it ∈ items, edgeMass b h π T it.2 =
      ∑ j ∈ Finset.range Jn, ∑ en ∈ (Q j).filter (fun en ↦
        ends j ≤ K en.1 ∧ K en.1 < ends (j + 1) ∧
        (∀ i, labelSpan b T L (Q j) i (T en.1 i) = labelSpan b T L (Q (j + 1)) i (T en.1 i)) ∧
        (∀ i, δ * Real.exp (-p) / (100 * m * D) ≤ (q : ℝ)⁻¹ * ∑ y, h i (T en.1 i) y)),
          edgeMass b h π T en := by
    rw [hitems]
    exact Finset.sum_sigma (σ := fun _ : ℕ ↦ R × ZMod q × ZMod q) _ _
      (fun it ↦ edgeMass b h π T it.2)
  have hlow := hret
  rw [← hsum] at hlow
  have key' : ∑ it ∈ items, edgeMass b h π T it.2 ≤
      (Jn : ℝ) * (((r + 2) * G₀ : ℕ) : ℝ) * (B * hη) := key
  have hJnR : (Jn : ℝ) ≤ A + 1 := by exact_mod_cast hJn
  set Gr : ℝ := (((r + 2) * G₀ : ℕ) : ℝ) with hGr
  have hGr0 : 0 ≤ Gr := by positivity
  have h1 : (Jn : ℝ) * Gr * (B * hη) ≤ ((A : ℝ) + 1) * Gr * (B * U ^ (-(C₀ + 1))) := by
    have hη0' : 0 ≤ hη := (hη0 0).trans (hηh 0)
    have hη' : hη ≤ U ^ (-(C₀ + 1)) := hηU
    calc (Jn : ℝ) * Gr * (B * hη) ≤ ((A : ℝ) + 1) * Gr * (B * hη) := by gcongr
      _ ≤ _ := by gcongr
  have h2 : ((A : ℝ) + 1) * Gr * (B * U ^ (-(C₀ + 1))) ≤ δ / (2 * U) := by
    have h3 : U ^ C₀ * U ^ (-(C₀ + 1)) = U⁻¹ := by
      rw [← Real.rpow_add hU0]
      have : C₀ + -(C₀ + 1) = -1 := by ring
      rw [this, Real.rpow_neg_one]
    have hpos : 0 < U ^ (-(C₀ + 1)) := Real.rpow_pos_of_pos hU0 _
    calc ((A : ℝ) + 1) * Gr * (B * U ^ (-(C₀ + 1)))
        = (2 * ((A : ℝ) + 1) * Gr * B) * U ^ (-(C₀ + 1)) / 2 := by ring
      _ ≤ (δ * U ^ C₀) * U ^ (-(C₀ + 1)) / 2 := by gcongr
      _ = δ / (2 * U) := by
        rw [mul_assoc, h3]
        field_simp
  have h4 : δ / (2 * U) < δ / 2 := by
    apply div_lt_div_of_pos_left hδ0 (by norm_num) (by linarith)
  linarith [hlow, key', h1, h2, h4]

end MultilinearJumps

end
