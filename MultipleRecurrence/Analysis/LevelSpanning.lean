module

public import MultipleRecurrence.Analysis.LevelSpanningSpace

/-! # One level of the descent: spanning trials at every parent (Theorem 8.1)

For the parents at level `ℓ`, some choice of the level's fresh pairs, of the marks of the children
and of the trials gives every parent at most `d` trials, each carrying an edge of `Q` and children
of the form `y(c) + (b_a - b_i) n_v`, whose site spans cover the parent's site span (source lines
808–822, 826–829). -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Progression.Level

open MultilinearJumps.Descent

/-- Greedy choice of at most `d` spanning members (as in `Starts.exists_small_sup`). -/
private theorem exists_small_sup {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : ι → Submodule ℝ V) (C : Finset ι) :
    ∃ st ⊆ C, st.card ≤ Module.finrank ℝ (⨆ c ∈ C, S c : Submodule ℝ V) ∧
      (⨆ c ∈ st, S c : Submodule ℝ V) = ⨆ c ∈ C, S c := by
  induction C using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, rfl⟩
  | insert a C haC ih =>
    obtain ⟨st, hst, hcard, heq⟩ := ih
    by_cases hle : S a ≤ ⨆ c ∈ C, S c
    · refine ⟨st, hst.trans (Finset.subset_insert _ _), ?_, ?_⟩
      · refine hcard.trans (Submodule.finrank_mono ?_)
        exact iSup₂_le fun c hc => le_iSup₂_of_le c (Finset.mem_insert_of_mem hc) le_rfl
      · rw [heq, Finset.iSup_insert, sup_eq_right.2 hle]
    · refine ⟨insert a st, Finset.insert_subset_insert _ hst, ?_, ?_⟩
      · have hlt : (⨆ c ∈ C, S c : Submodule ℝ V) < ⨆ c ∈ insert a C, S c := by
          refine lt_of_le_of_ne ?_ ?_
          · exact iSup₂_le fun c hc => le_iSup₂_of_le c (Finset.mem_insert_of_mem hc) le_rfl
          · intro h
            apply hle
            rw [h]
            exact le_iSup₂_of_le a (Finset.mem_insert_self _ _) le_rfl
        have := Submodule.finrank_lt_finrank_of_lt hlt
        exact (Finset.card_insert_le _ _).trans (by omega)
      · rw [Finset.iSup_insert, Finset.iSup_insert, heq]

/-- At most `d` records among those attached to the trials already span. -/
theorem extract_small {ι Rec : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (vec : ι → V) (W : Submodule ℝ V) (d : ℕ)
    (hW : Module.finrank ℝ W ≤ d) (hspan : Submodule.span ℝ (Set.range vec) = W)
    (U : Rec → Submodule ℝ V) (Valid : Rec → Prop)
    (hrec : ∀ w, ∃ S : Finset Rec, S.card ≤ 1 ∧ (∀ a ∈ S, Valid a) ∧ vec w ∈ ⨆ a ∈ S, U a) :
    ∃ tr : Finset Rec, tr.card ≤ d ∧ (∀ a ∈ tr, Valid a) ∧ W ≤ ⨆ a ∈ tr, U a := by
  classical
  choose S hS1 hSV hSm using hrec
  obtain ⟨st, -, hcard, heq⟩ := exists_small_sup (fun w : ι ↦ Submodule.span ℝ {vec w})
    (Finset.univ : Finset ι)
  have hsup : (⨆ w ∈ (Finset.univ : Finset ι), Submodule.span ℝ {vec w} : Submodule ℝ V) = W := by
    rw [← hspan, Submodule.span_range_eq_iSup]
    simp
  rw [hsup] at hcard heq
  refine ⟨st.biUnion S, ?_, ?_, ?_⟩
  · refine (Finset.card_biUnion_le_card_mul st S 1 (fun w _ ↦ hS1 w)).trans ?_
    simpa using hcard.trans hW
  · intro a ha
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.1 ha
    exact hSV w a hw
  · rw [← heq]
    refine iSup₂_le fun w hw => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    refine (iSup₂_le fun a ha => ?_ : (⨆ a ∈ S w, U a) ≤ ⨆ a ∈ st.biUnion S, U a) (hSm w)
    exact le_iSup₂_of_le a (Finset.mem_biUnion.2 ⟨w, hw, ha⟩) le_rfl

section Parent

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d t : ℕ}
variable {q : ℕ} [Fact q.Prime] {R : Type} [Fintype R] [DecidableEq R]
variable {Lv J : ℕ}

open Classical in
/-- At a parent with a spanning batch, at most `d` of its trials cover its site span. -/
theorem parent_spec (b : Fin m → ℤ) (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d))
    (hL : ∀ e, ∀ v ∈ L e, ∀ a w, w ≠ T e a → v a w = 0) (Q : Finset (R × ZMod q × ZMod q))
    (ℓ : Fin Lv) (par : Finset (FormalVec t (Lv * J * 2) × Fin m)) (Rt : ℕ) (Y : ZMod q)
    (Z : Fin t → ZMod q) (Zold : Fin (Lv * J * 2) → ZMod q)
    (mk : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a) (ω : Fin J → ZMod q × ZMod q)
    (ξ : Ix b ℓ par Rt → TrialRand Ω R d)
    (mkc : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a)
    (hmkc : ∀ c a (hc : (c, a) ∈ childSet b ℓ par Rt),
      mkc c a = (ξ (Sum.inl ⟨(c, a), hc⟩)).1 a)
    (hpar : ∀ p ∈ par, ((∀ l, (((p.1.prim l).den : ℕ) : ZMod q) ≠ 0) ∧
      ∀ l, (((p.1.aux l).den : ℕ) : ZMod q) ≠ 0) ∧ FreshAt p.1 ℓ)
    (P : {p // p ∈ par}) (k : Fin J) (hk : ¬ Fev b T L Q mk Y Z Zold ℓ par Rt P k ω ξ) :
    ∃ trp : Finset (R × Finset (FormalVec t (Lv * J * 2) × Fin m)), trp.card ≤ d ∧
      (∀ a ∈ trp, (∃ en ∈ Q, en.1 = a.1) ∧ ∀ ch ∈ a.2, ch.2 ≠ P.1.2 ∧
        ∃ (k : Fin J) (w : Fin Rt),
          ch.1 = child b P.1.1 P.1.2 ch.2 (auxIdx ℓ k 0) (auxIdx ℓ k 1) (w + 1)) ∧
      siteSpan b T L Q P.1.2 (site q P.1.1 Y Z Zold) (mk P.1.1 P.1.2) ≤
        ⨆ a ∈ trp, (L a.1 ⊔ ⨆ ch ∈ a.2,
          siteSpan b T L Q ch.2 (site q ch.1 Y Z (updateLevel Zold ℓ ω)) (mkc ch.1 ch.2)) := by
  set i := P.1.2 with hi
  set y := site q P.1.1 Y Z Zold with hy
  set u := mk P.1.1 P.1.2 with hu
  set nn : Fin Rt → ZMod q := fun w ↦
    npar q b P.1.1 P.1.2 Z Zold + (ω k).1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * (ω k).2 with hnn
  set vec : Fin Rt → Amb Ω d := fun w ↦ trialVec b T L Q i y u (nn w)
    (asmT i u (fun a ↦ ξ (eX b ℓ par Rt P k w a))) with hvec
  have hspan : Submodule.span ℝ (Set.range vec) = siteSpan b T L Q i y u := by
    unfold Fev at hk
    exact not_not.1 hk
  have hW : Module.finrank ℝ (siteSpan b T L Q i y u) ≤ d := by
    have := Submodule.finrank_mono (siteSpan_le_blockE b T L Q i y u)
    rwa [finrank_blockE] at this
  refine extract_small vec _ d hW hspan _ _ ?_
  intro w
  rcases trialVec_mem_children b T L hL Q i y u (nn w)
    (asmT i u (fun a ↦ ξ (eX b ℓ par Rt P k w a))) with h0 | ⟨e, heQ, _, hmem⟩
  · refine ⟨∅, by simp, by simp, ?_⟩
    change vec w = 0 at h0
    rw [h0]
    exact Submodule.zero_mem _
  · refine ⟨{(e, Finset.image (fun a ↦ (cv b ℓ P.1 a k w, a)) (Finset.univ.erase i))},
      by simp, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton] at ha
      subst ha
      refine ⟨⟨(e, y - (b i : ZMod q) * nn w, nn w), heQ, rfl⟩, ?_⟩
      intro ch hch
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hch
      exact ⟨Finset.ne_of_mem_erase ha', k, w, rfl⟩
    · simp only [Finset.mem_singleton, iSup_iSup_eq_left]
      refine (sup_le_sup_left ?_ (L e)) hmem
      refine iSup₂_le fun a ha => ?_
      refine le_iSup₂_of_le (cv b ℓ P.1 a k w, a) (Finset.mem_image.2
        ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩, rfl⟩) (le_of_eq ?_)
      have hsite := site_child_level q b hbq ℓ P.1.1 (hpar P.1 P.2).2 (hpar P.1 P.2).1 i a ha k w
        Y Z Zold ω
      have hmk := hmkc (cv b ℓ P.1 a k w) a (cv_mem_childSet b ℓ par Rt P.1 P.2 a k w)
      have hmk2 : (asmT i u (fun a ↦ ξ (eX b ℓ par Rt P k w a))).1 a =
          mkc (cv b ℓ P.1 a k w) a := by
        rw [hmk]
        have ha' : a ≠ P.1.2 := ha
        simp [asmT, withSlot, Function.update_of_ne ha, eX, ha']
      simp only
      rw [hmk2]
      congr 1
      exact hsite.symm

end Parent

end MultilinearJumps.Progression.Level

namespace MultilinearJumps.Progression

open MultilinearJumps.Descent

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d t : ℕ}
variable {q : ℕ} [Fact q.Prime] {R : Type} [Fintype R] [DecidableEq R]

open Classical in
/-- One level of the descent (source lines 808–822, 826–829): some choice of the level's fresh
pairs, of the children's marks and of the trials gives every parent at most `d` trials whose
records (an edge of `Q` and the children) cover its site span. -/
theorem exists_level_spanning (b : Fin m → ℤ) (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q)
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
    {Lv J Rt : ℕ} (hRtq : Rt < q) (hRt : 100 * (d : ℝ) ^ 2 / (γ / (d * D)) ^ 2 ≤ Rt)
    (ℓ : ℕ) (hℓ : ℓ < Lv) (Y : ZMod q) (Z : Fin t → ZMod q) (Zold : Fin (Lv * J * 2) → ZMod q)
    (par : Finset (FormalVec t (Lv * J * 2) × Fin m))
    (hpar : ∀ p ∈ par, ((∀ l, (((p.1.prim l).den : ℕ) : ZMod q) ≠ 0) ∧
      ∀ l, (((p.1.aux l).den : ℕ) : ZMod q) ≠ 0) ∧ ∀ k e, p.1.aux (auxIdx ⟨ℓ, hℓ⟩ k e) = 0)
    (mk : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a)
    (hJ : (par.card : ℝ) * (1 / 4) ^ J < 1) :
    ∃ (Zℓ : Fin J → ZMod q × ZMod q) (mkc : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a)
      (tr : FormalVec t (Lv * J * 2) → Fin m →
        Finset (R × Finset (FormalVec t (Lv * J * 2) × Fin m))),
      ∀ p ∈ par,
        (tr p.1 p.2).card ≤ d ∧
        (∀ a ∈ tr p.1 p.2, (∃ en ∈ Q, en.1 = a.1) ∧ ∀ ch ∈ a.2, ch.2 ≠ p.2 ∧
          ∃ (k : Fin J) (w : Fin Rt),
            ch.1 = child b p.1 p.2 ch.2 (auxIdx ⟨ℓ, hℓ⟩ k 0) (auxIdx ⟨ℓ, hℓ⟩ k 1) (w + 1)) ∧
        siteSpan b T L Q p.2 (site q p.1 Y Z Zold) (mk p.1 p.2) ≤
          ⨆ a ∈ tr p.1 p.2, (L a.1 ⊔ ⨆ ch ∈ a.2,
            siteSpan b T L Q ch.2
              (site q ch.1 Y Z (updateLevel Zold ⟨ℓ, hℓ⟩ Zℓ))
              (mkc ch.1 ch.2)) := by
  have hne : ∀ a : Fin m, Nonempty (Ω a) := fun a ↦ by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := hh1 a 0
    simp [Finset.univ_eq_empty] at this
  obtain ⟨dm⟩ : Nonempty ((a : Fin m) → Ω a) := ⟨fun a ↦ Classical.choice (hne a)⟩
  have hpar' : ∀ p ∈ par, ((∀ l, (((p.1.prim l).den : ℕ) : ZMod q) ≠ 0) ∧
      ∀ l, (((p.1.aux l).den : ℕ) : ZMod q) ≠ 0) ∧ FreshAt p.1 (⟨ℓ, hℓ⟩ : Fin Lv) := hpar
  obtain ⟨ω, ξ, hspan⟩ := Level.exists_level_choice b h π T L Q mk Y Z Zold ⟨ℓ, hℓ⟩ par Rt hd
    hbq hh0 hh1 hπ0 hD hπD hγ hQpos hpruned hRtq hRt hpar' hJ
  obtain ⟨mkc, hmkc⟩ : ∃ mkc : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a,
      ∀ c a (hc : (c, a) ∈ Level.childSet b (⟨ℓ, hℓ⟩ : Fin Lv) par Rt),
        mkc c a = (ξ (Sum.inl ⟨(c, a), hc⟩)).1 a :=
    ⟨fun c a ↦ if hc : (c, a) ∈ Level.childSet b (⟨ℓ, hℓ⟩ : Fin Lv) par Rt then
      (ξ (Sum.inl ⟨(c, a), hc⟩)).1 a else dm a, fun c a hc ↦ by simp [hc]⟩
  have hP : ∀ P : {p // p ∈ par}, ∃ trp : Finset (R × Finset (FormalVec t (Lv * J * 2) × Fin m)),
      trp.card ≤ d ∧
      (∀ a ∈ trp, (∃ en ∈ Q, en.1 = a.1) ∧ ∀ ch ∈ a.2, ch.2 ≠ P.1.2 ∧
        ∃ (k : Fin J) (w : Fin Rt),
          ch.1 = child b P.1.1 P.1.2 ch.2 (auxIdx (⟨ℓ, hℓ⟩ : Fin Lv) k 0)
            (auxIdx (⟨ℓ, hℓ⟩ : Fin Lv) k 1) (w + 1)) ∧
      siteSpan b T L Q P.1.2 (site q P.1.1 Y Z Zold) (mk P.1.1 P.1.2) ≤
        ⨆ a ∈ trp, (L a.1 ⊔ ⨆ ch ∈ a.2,
          siteSpan b T L Q ch.2 (site q ch.1 Y Z (updateLevel Zold (⟨ℓ, hℓ⟩ : Fin Lv) ω))
            (mkc ch.1 ch.2)) := by
    intro P
    obtain ⟨k, hk⟩ := hspan P
    exact Level.parent_spec b hbq T L hL Q ⟨ℓ, hℓ⟩ par Rt Y Z Zold mk ω ξ mkc hmkc hpar' P k hk
  choose trP hPP using hP
  refine ⟨ω, mkc, fun c i ↦ if hc : (c, i) ∈ par then trP ⟨(c, i), hc⟩ else ∅, ?_⟩
  intro p hp
  have hp' : (p.1, p.2) ∈ par := hp
  simp only [hp', ↓reduceDIte]
  exact hPP ⟨p, hp⟩

end MultilinearJumps.Progression

end
