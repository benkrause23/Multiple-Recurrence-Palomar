module

public import MultipleRecurrence.Analysis.TrialModel
public import MultipleRecurrence.Analysis.ProgressionLemmas
public import MultipleRecurrence.Analysis.EdgeMasses
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # The trial model is a probability model and its vectors lie where they should

The acceptance law and the trial law are probability laws (this uses the fibre bound of
`edge_mass_properties`), the returned vector lies in the site span `V(i, y, u)`, and when nonzero it
is the `i`-th projection of a vector of `L_e` for an accepted edge of `Q`, whose other projections
lie in the children's site spans (source lines 796–798, 826–829). -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Progression

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d : ℕ}
variable {q : ℕ} [NeZero q] {R : Type} [Fintype R] [DecidableEq R]

namespace TrialFacts

theorem edgeMass_nonneg (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (hh0 : ∀ i u y, 0 ≤ h i u y) (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    (en : R × ZMod q × ZMod q) : 0 ≤ edgeMass b h π T en := by
  unfold edgeMass
  have hp : ∀ (z : ZMod q) (τ : (i : Fin m) → Ω i) (n : ZMod q),
      0 ≤ (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (z + (b i : ZMod q) * n) := fun z τ n =>
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hh0 _ _ _)
  exact div_nonneg (mul_nonneg (hπ0 _) (hp _ _ _))
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun n _ => hp _ _ _)

theorem accSome_nonneg (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (hh0 : ∀ i u y, 0 ≤ h i u y) (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q)) {D : ℝ} (hD : 0 ≤ D)
    (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (τ : (a : Fin m) → Ω a) (e : R) (k : Fin d) :
    0 ≤ accSome b h π T L Q D i y u n τ e k := by
  unfold accSome
  split_ifs
  · refine div_nonneg (div_nonneg (edgeMass_nonneg b h hh0 π hπ0 T _) (mul_nonneg hD
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun a _ => hh0 _ _ _)))) (Nat.cast_nonneg _)
  · exact le_rfl

/-- The inner sum over basis indices is at most the (unsplit) mass of the edge. -/
theorem sum_k_accSome_le (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (hh0 : ∀ i u y, 0 ≤ h i u y) (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q)) {D : ℝ} (hD : 0 ≤ D)
    (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (τ : (a : Fin m) → Ω a) (e : R) :
    ∑ k, accSome b h π T L Q D i y u n τ e k ≤
      if T e = withSlot τ i u then
        edgeMass b h π T (e, y - (b i : ZMod q) * n, n) /
          (D * ((q : ℝ)⁻¹ ^ 2 *
            ∏ a, h a (withSlot τ i u a) (y - (b i : ZMod q) * n + (b a : ZMod q) * n))) else 0 := by
  classical
  set c := edgeMass b h π T (e, y - (b i : ZMod q) * n, n) /
          (D * ((q : ℝ)⁻¹ ^ 2 *
            ∏ a, h a (withSlot τ i u a) (y - (b i : ZMod q) * n + (b a : ZMod q) * n))) with hc
  have hc0 : 0 ≤ c := div_nonneg (edgeMass_nonneg b h hh0 π hπ0 T _) (mul_nonneg hD
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun a _ => hh0 _ _ _)))
  by_cases hT : T e = withSlot τ i u
  · simp only [hT, ↓reduceIte]
    by_cases hQ : (e, y - (b i : ZMod q) * n, n) ∈ Q
    · set f := Module.finrank ℝ (dir L (e, y - (b i : ZMod q) * n, n) (Sum.inr ⟨i, (y, u)⟩))
        with hf
      have : ∀ k : Fin d, accSome b h π T L Q D i y u n τ e k =
          if k.val < f then c / f else 0 := by
        intro k
        unfold accSome
        simp only [hQ, hT, true_and]
        rfl
      simp only [this]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos f with h0 | hpos
      · have : (Finset.univ.filter fun k : Fin d => k.val < f) = ∅ := by
          ext k; simp [h0]
        simp [this, hc0]
      · have hcard : ((Finset.univ.filter fun k : Fin d => k.val < f).card : ℝ) ≤ f := by
          have : (Finset.univ.filter fun k : Fin d => k.val < f).card ≤ f := by
            calc _ ≤ (Finset.univ.filter fun k : Fin d => k.val < f).card := le_rfl
              _ ≤ (Finset.range f).card := by
                refine Finset.card_le_card_of_injOn (fun k => k.val) ?_ ?_
                · intro k hk
                  simpa using hk
                · intro a _ b' _ hab
                  exact Fin.ext hab
              _ = f := Finset.card_range f
          exact_mod_cast this
        have hfpos : (0 : ℝ) < f := by exact_mod_cast hpos
        calc _ ≤ (f : ℝ) * (c / f) := by
              exact mul_le_mul_of_nonneg_right hcard (div_nonneg hc0 hfpos.le)
          _ = c := by field_simp
    · have : ∀ k : Fin d, accSome b h π T L Q D i y u n τ e k = 0 := by
        intro k
        unfold accSome
        simp [hQ]
      simp [this, hc0]
  · simp only [hT, ↓reduceIte]
    have : ∀ k : Fin d, accSome b h π T L Q D i y u n τ e k = 0 := by
      intro k
      unfold accSome
      simp [hT]
    simp [this]

end TrialFacts

open TrialFacts in
theorem accLaw_law (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y)
    (hh1 : ∀ i y, ∑ u, h i u y = 1) (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q)) {D : ℝ} (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (τ : (a : Fin m) → Ω a) :
    (∀ o, 0 ≤ accLaw b h π T L Q D i y u n τ o) ∧ ∑ o, accLaw b h π T L Q D i y u n τ o = 1 := by
  have hsum : ∑ e, ∑ k, accSome b h π T L Q D i y u n τ e k ≤ 1 := by
    set x := y - (b i : ZMod q) * n with hx
    set A := (q : ℝ)⁻¹ ^ 2 *
        ∏ a, h a (withSlot τ i u a) (x + (b a : ZMod q) * n) with hA
    have hA0 : 0 ≤ A := mul_nonneg (by positivity) (Finset.prod_nonneg fun a _ => hh0 _ _ _)
    calc _ ≤ ∑ e, (if T e = withSlot τ i u then edgeMass b h π T (e, x, n) / (D * A) else 0) :=
          Finset.sum_le_sum fun e _ =>
            sum_k_accSome_le b h hh0 π hπ0 T L Q hD i y u n τ e
      _ = (∑ e ∈ Finset.univ.filter (fun e ↦ T e = withSlot τ i u), edgeMass b h π T (e, x, n))
            / (D * A) := by
          rw [Finset.sum_filter, Finset.sum_div]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
      _ ≤ 1 := by
          by_cases hDA : D * A = 0
          · rw [hDA, div_zero]; exact zero_le_one
          · have hpos : 0 < D * A := lt_of_le_of_ne (mul_nonneg hD hA0) (Ne.symm hDA)
            rw [div_le_one hpos]
            have := (edge_mass_properties b Ω q h hh0 hh1 R π hπ0 T hD hπD).2.1 x n
              (withSlot τ i u)
            exact this
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨e, k⟩)
    · simp only [accLaw]; linarith
    · exact accSome_nonneg b h hh0 π hπ0 T L Q hD i y u n τ e k
  · rw [Fintype.sum_option]
    simp only [accLaw]
    rw [Fintype.sum_prod_type]
    ring

open TrialFacts in
theorem trialLaw_law (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (hh0 : ∀ i u y, 0 ≤ h i u y)
    (hh1 : ∀ i y, ∑ u, h i u y = 1) (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q)) {D : ℝ} (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) :
    (∀ ξ, 0 ≤ trialLaw b h π T L Q D i y u n ξ) ∧
      ∑ ξ, trialLaw b h π T L Q D i y u n ξ = 1 := by
  have hacc := accLaw_law b h hh0 hh1 π hπ0 T L Q hD hπD i y u n
  refine ⟨?_, ?_⟩
  · intro ξ
    unfold trialLaw
    refine mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
      (Finset.prod_nonneg fun a _ => hh0 _ _ _)) (Finset.prod_nonneg fun τ _ => (hacc τ).1 _)
  · unfold trialLaw
    rw [Fintype.sum_prod_type]
    have h2 : ∑ ξ2 : ((a : Fin m) → Ω a) → Option (R × Fin d),
        ∏ τ, accLaw b h π T L Q D i y u n τ (ξ2 τ) = 1 := by
      rw [← Fintype.prod_sum (fun τ o => accLaw b h π T L Q D i y u n τ o)]
      exact Finset.prod_eq_one fun τ _ => (hacc τ).2
    have h1 : ∑ ξ1 : (a : Fin m) → Ω a, (if ξ1 i = u then (1 : ℝ) else 0) *
        ∏ a ∈ Finset.univ.erase i, h a (ξ1 a) (y + ((b a - b i : ℤ) : ZMod q) * n) = 1 := by
      let g : (a : Fin m) → Ω a → ℝ := fun a w =>
        if hai : a = i then (if (hai ▸ w : Ω i) = u then 1 else 0)
        else h a w (y + ((b a - b i : ℤ) : ZMod q) * n)
      have hg : ∀ ξ1 : (a : Fin m) → Ω a, (if ξ1 i = u then (1 : ℝ) else 0) *
          ∏ a ∈ Finset.univ.erase i, h a (ξ1 a) (y + ((b a - b i : ℤ) : ZMod q) * n) =
          ∏ a, g a (ξ1 a) := by
        intro ξ1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp [g]
        · refine Finset.prod_congr rfl fun a ha => ?_
          have hai : a ≠ i := Finset.ne_of_mem_erase ha
          simp [g, hai]
      simp only [hg]
      rw [← Fintype.prod_sum g]
      refine Finset.prod_eq_one fun a _ => ?_
      by_cases hai : a = i
      · subst hai
        simp [g]
      · simp only [g, hai, dite_false]
        exact hh1 a _
    calc _ = ∑ ξ1 : (a : Fin m) → Ω a, ((if ξ1 i = u then (1 : ℝ) else 0) *
          ∏ a ∈ Finset.univ.erase i, h a (ξ1 a) (y + ((b a - b i : ℤ) : ZMod q) * n)) * 1 := by
          refine Finset.sum_congr rfl fun ξ1 _ => ?_
          rw [← h2, Finset.mul_sum]
      _ = 1 := by simp only [mul_one]; exact h1

namespace TrialFacts

theorem dirBasis_mem (L : R → Submodule ℝ (Amb Ω d)) (en : R × ZMod q × ZMod q) (i : Fin m)
    (y : ZMod q) (u : Ω i) (k : Fin d) :
    dirBasis L en i y u k ∈ dir L en (Sum.inr ⟨i, (y, u)⟩) := by
  unfold dirBasis
  split_ifs with hk
  · exact Submodule.coe_mem _
  · exact Submodule.zero_mem _

end TrialFacts

open TrialFacts in
theorem trialVec_mem_siteSpan (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q)) (i : Fin m) (y : ZMod q)
    (u : Ω i) (n : ZMod q) (ξ : TrialRand Ω R d) :
    trialVec b T L Q i y u n ξ ∈ siteSpan b T L Q i y u := by
  classical
  unfold trialVec
  rcases hξ : ξ.2 (withSlot ξ.1 i u) with _ | ⟨e, k⟩
  · exact Submodule.zero_mem _
  · simp only
    split_ifs with hv
    · obtain ⟨hQ, hT⟩ := hv
      have hmeet : (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈
          meets b T (e, y - (b i : ZMod q) * n, n) := by
        rw [mem_meets_inr]
        refine ⟨?_, by simp⟩
        rw [hT]
        simp [withSlot]
      have hen : (e, y - (b i : ZMod q) * n, n) ∈ Q.filter
          (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en) :=
        Finset.mem_filter.2 ⟨hQ, hmeet⟩
      exact (le_iSup₂ (f := fun (en : R × ZMod q × ZMod q) (_ : en ∈ Q.filter
          (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en)) =>
          dir L en (Sum.inr ⟨i, (y, u)⟩)) _ hen) (dirBasis_mem L _ i y u k)
    · exact Submodule.zero_mem _

open TrialFacts in
theorem trialVec_mem_children (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (hL : ∀ e, ∀ v ∈ L e, ∀ a w, w ≠ T e a → v a w = 0)
    (Q : Finset (R × ZMod q × ZMod q)) (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q)
    (ξ : TrialRand Ω R d) :
    trialVec b T L Q i y u n ξ = 0 ∨
      ∃ e : R, (e, y - (b i : ZMod q) * n, n) ∈ Q ∧ T e = withSlot ξ.1 i u ∧
        trialVec b T L Q i y u n ξ ∈ L e ⊔ ⨆ (a : Fin m) (_ : a ≠ i),
          siteSpan b T L Q a (y + ((b a - b i : ℤ) : ZMod q) * n) (ξ.1 a) := by
  classical
  unfold trialVec
  rcases hξ : ξ.2 (withSlot ξ.1 i u) with _ | ⟨e, k⟩
  · left; rfl
  · simp only
    by_cases hv : (e, y - (b i : ZMod q) * n, n) ∈ Q ∧ T e = withSlot ξ.1 i u
    · right
      simp only [hv, and_self, ↓reduceIte]
      obtain ⟨hQ, hT⟩ := hv
      refine ⟨e, hQ, hT, ?_⟩
      have hmem := dirBasis_mem L (e, y - (b i : ZMod q) * n, n) i y u k
      simp only [dir] at hmem
      obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 hmem
      have hTi : T e i = u := by rw [hT]; simp [withSlot]
      have hsum := eq_sum_proj (T e) w (hL e w hw)
      have hsplit : w = proj i u w + ∑ a ∈ Finset.univ.erase i, proj a (T e a) w := by
        conv_lhs => rw [hsum]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hTi]
      have hv' : dirBasis L (e, y - (b i : ZMod q) * n, n) i y u k =
          w - ∑ a ∈ Finset.univ.erase i, proj a (T e a) w := by
        rw [← hwv]
        exact eq_sub_of_add_eq hsplit.symm
      rw [hv']
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hw) (Submodule.mem_sup_right ?_)
      refine Submodule.sum_mem _ fun a ha => ?_
      have hai : a ≠ i := Finset.ne_of_mem_erase ha
      have hTa : T e a = ξ.1 a := by rw [hT]; simp [withSlot, Function.update_of_ne hai]
      have hmeet : (Sum.inr ⟨a, (y + ((b a - b i : ℤ) : ZMod q) * n, ξ.1 a)⟩ : Vertex Ω q) ∈
          meets b T (e, y - (b i : ZMod q) * n, n) := by
        rw [mem_meets_inr]
        refine ⟨hTa, ?_⟩
        push_cast
        ring
      have hen : (e, y - (b i : ZMod q) * n, n) ∈ Q.filter
          (fun en ↦ (Sum.inr ⟨a, (y + ((b a - b i : ℤ) : ZMod q) * n, ξ.1 a)⟩ : Vertex Ω q) ∈
            meets b T en) := Finset.mem_filter.2 ⟨hQ, hmeet⟩
      have hd : proj a (T e a) w ∈ dir L (e, y - (b i : ZMod q) * n, n)
          (Sum.inr ⟨a, (y + ((b a - b i : ℤ) : ZMod q) * n, ξ.1 a)⟩) := by
        simp only [dir]
        rw [← hTa]
        exact Submodule.mem_map_of_mem hw
      have hsite : proj a (T e a) w ∈ siteSpan b T L Q a
          (y + ((b a - b i : ℤ) : ZMod q) * n) (ξ.1 a) :=
        (le_iSup₂ (f := fun (en : R × ZMod q × ZMod q) (_ : en ∈ Q.filter
          (fun en ↦ (Sum.inr ⟨a, (y + ((b a - b i : ℤ) : ZMod q) * n, ξ.1 a)⟩ : Vertex Ω q) ∈
            meets b T en)) =>
          dir L en (Sum.inr ⟨a, (y + ((b a - b i : ℤ) : ZMod q) * n, ξ.1 a)⟩)) _ hen) hd
      exact (le_iSup₂ (f := fun (a : Fin m) (_ : a ≠ i) =>
        siteSpan b T L Q a (y + ((b a - b i : ℤ) : ZMod q) * n) (ξ.1 a)) a hai) hsite
    · left
      simp only [hv, ↓reduceIte]

end MultilinearJumps.Progression

end
