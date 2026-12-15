module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import MultipleRecurrence.Analysis.FormalDescent
public import MultipleRecurrence.Analysis.DescentTree
public import MultipleRecurrence.Analysis.ProgressionSetting
public import MultipleRecurrence.Analysis.ProgressionLemmas
public import MultipleRecurrence.Analysis.DescentSpan
public import MultipleRecurrence.Analysis.DescentTermination
public import MultipleRecurrence.Analysis.DescentCardinality

/-! # The shared space of a successful outcome (Theorem 8.1)

From an abstract successful outcome of the descent (marks, site spans, chosen trials, starts),
we produce the space `S` spanned by the marked blocks of the terminal descendants and the lists
`A(i, u)` of accepted records with `W(i, u) ≤ S ⊔ ∑ L x` (source lines 825–831). -/

@[expose] public section

namespace MultilinearJumps.Progression

open MultilinearJumps.Descent

namespace Shared

theorem finrank_iSup_finset_le {H ι : Type*} [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ H] (f : ι → Submodule ℝ H) (n : ℕ) (s : Finset ι)
    (hf : ∀ i ∈ s, Module.finrank ℝ (f i) ≤ n) :
    Module.finrank ℝ (⨆ i ∈ s, f i : Submodule ℝ H) ≤ s.card * n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    have h1 := hf a (Finset.mem_insert_self _ _)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.succ_mul]
    omega

end Shared

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] {d t : ℕ}

set_option linter.unusedFintypeInType false in
open Classical in
theorem shared_space_of_outcome [∀ i, Fintype (Ω i)] (b : Fin m → ℤ) (hb : Function.Injective b)
    (hm : 2 ≤ m) {Lv J Rt : ℕ}
    (hLv : 1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + t)⌉₊ ≤ Lv) {Rec : Type}
    (Lrec : Rec → Submodule ℝ (Amb Ω d))
    (mark : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a)
    (V : FormalVec t (Lv * J * 2) → Fin m → Submodule ℝ (Amb Ω d))
    (hV : ∀ c a, V c a ≤ blockE a (mark c a))
    (trials : FormalVec t (Lv * J * 2) → Fin m →
      Finset (Rec × Finset (FormalVec t (Lv * J * 2) × Fin m)))
    (htcard : ∀ c i, (trials c i).card ≤ d)
    (htchild : ∀ c₀ i₀ p i c, IsDesc b Lv J Rt c₀ i₀ p i c → ¬ IsTerminal (m := m) c →
      ∀ a ∈ trials c i, ∀ ch ∈ a.2, IsDesc b Lv J Rt c₀ i₀ (p ++ [ch.2]) ch.2 ch.1)
    (hstep : ∀ c₀ i₀ p i c, IsDesc b Lv J Rt c₀ i₀ p i c → ¬ IsTerminal (m := m) c →
      V c i ≤ ⨆ a ∈ trials c i, (Lrec a.1 ⊔ ⨆ ch ∈ a.2, V ch.1 ch.2))
    (starts : (i : Fin m) → Ω i → Finset (Fin t → Fin 2)) (hscard : ∀ i u, (starts i u).card ≤ d)
    (W : (i : Fin m) → Ω i → Submodule ℝ (Amb Ω d))
    (hW : ∀ i u, W i u ≤ ⨆ c₀ ∈ starts i u, V (start c₀) i) :
    ∃ (S : Submodule ℝ (Amb Ω d)) (A : (i : Fin m) → Ω i → Finset Rec),
      Module.finrank ℝ S ≤ d * m * ((1 + t * (valSet b Rt Lv).card) ^ (2 * (m - 1)) *
        (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1))) ∧
      ∀ i u, (A i u).card ≤ d * d * m * ((m + 1) ^ Lv *
          (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1))) ∧
        (∀ x ∈ A i u, ∃ c i', ∃ a ∈ trials c i', a.1 = x) ∧
        W i u ≤ S ⊔ ⨆ x ∈ A i u, Lrec x := by
  obtain ⟨T, hTcard, hTmem⟩ := card_terminal_le (t := t) b hb hm Lv J Rt
  choose D hDcard hDmem using fun (c₀ : Fin t → Fin 2) (i₀ : Fin m) =>
    card_desc_le (t := t) b hb hm Lv J Rt c₀ i₀
  set S : Submodule ℝ (Amb Ω d) := ⨆ x ∈ T ×ˢ (Finset.univ : Finset (Fin m)),
    blockE x.2 (mark x.1 x.2) with hS
  -- the records at the descendants of a start
  let A : (i : Fin m) → Ω i → Finset Rec := fun i u =>
    (starts i u).biUnion fun c₀ => (D c₀ i).biUnion fun c =>
      (Finset.univ : Finset (Fin m)).biUnion fun i' => (trials c i').image Prod.fst
  refine ⟨S, A, ?_, fun i u => ⟨?_, ?_, ?_⟩⟩
  · refine (Shared.finrank_iSup_finset_le _ d _ ?_).trans ?_
    · intro x _
      rw [finrank_blockE]
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have := Nat.mul_le_mul_right (m * d) hTcard
      calc (T.card * m) * d = T.card * (m * d) := by ring
        _ ≤ _ := by nlinarith [this]
  · refine (Finset.card_biUnion_le_card_mul _ _ (m * d * ((m + 1) ^ Lv *
        (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1)))) ?_).trans ?_
    · intro c₀ _
      refine (Finset.card_biUnion_le_card_mul _ _ (m * d) ?_).trans ?_
      · intro c _
        refine (Finset.card_biUnion_le_card_mul _ _ d ?_).trans ?_
        · intro i' _
          exact Finset.card_image_le.trans (htcard c i')
        · rw [Finset.card_univ, Fintype.card_fin]
      · exact (Nat.mul_le_mul_right _ (hDcard c₀ i)).trans (le_of_eq (by ring))
    · calc (starts i u).card * (m * d * _) ≤ d * (m * d * _) :=
            Nat.mul_le_mul_right _ (hscard i u)
        _ = _ := by ring
  · intro x hx
    simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨_, _, _, _, i', a, ha, rfl⟩ := hx
    exact ⟨_, i', a, ha, rfl⟩
  · refine (hW i u).trans (iSup₂_le fun c₀ hc₀ => ?_)
    let Site := {x : List (Fin m) × Fin m × FormalVec t (Lv * J * 2) //
      IsDesc b Lv J Rt c₀ i x.1 x.2.1 x.2.2}
    let trials' : Site → Finset (Rec × Finset Site) := fun y =>
      if h : ¬ IsTerminal (m := m) y.1.2.2 then
        (trials y.1.2.2 y.1.2.1).attach.image (fun a => (a.1.1, a.1.2.attach.image fun ch =>
          (⟨(y.1.1 ++ [ch.1.2], ch.1.2, ch.1.1),
            htchild c₀ i _ _ _ y.2 h a.1 a.2 ch.1 ch.2⟩ : Site)))
      else ∅
    have hmem' : ∀ y : Site, ∀ a' ∈ trials' y, ¬ IsTerminal (m := m) y.1.2.2 ∧
        ∃ a ∈ trials y.1.2.2 y.1.2.1, a.1 = a'.1 ∧ ∀ c' ∈ a'.2, ∃ ch ∈ a.2,
          c'.1.2.2 = ch.1 ∧ c'.1.2.1 = ch.2 ∧ c'.1.1 = y.1.1 ++ [c'.1.2.1] := by
      intro y a' ha'
      by_cases h : ¬ IsTerminal (m := m) y.1.2.2
      · simp only [trials', h, not_false_eq_true, dite_true, Finset.mem_image,
          Finset.mem_attach, true_and] at ha'
        obtain ⟨a, rfl⟩ := ha'
        refine ⟨h, a.1, a.2, rfl, ?_⟩
        intro c' hc'
        simp only [Finset.mem_image, Finset.mem_attach, true_and] at hc'
        obtain ⟨ch, rfl⟩ := hc'
        exact ⟨ch.1, ch.2, rfl, rfl, rfl⟩
      · have h' := not_not.1 h
        simp [trials', h'] at ha'
    have key := span_le_of_descent (L := Lrec) (S := S)
      (fun y : Site => V y.1.2.2 y.1.2.1) (fun y : Site => IsTerminal (m := m) y.1.2.2) trials'
      (fun y hy => (hV _ _).trans (le_iSup₂_of_le (y.1.2.2, y.1.2.1)
        (Finset.mem_product.2 ⟨hTmem c₀ i _ _ _ y.2 hy, Finset.mem_univ _⟩) le_rfl))
      (by
        intro y hy
        refine (hstep c₀ i _ _ _ y.2 hy).trans ?_
        refine iSup₂_le fun a ha => ?_
        obtain ⟨a', ha', h1, h2⟩ : ∃ a' ∈ trials' y, a'.1 = a.1 ∧ ∀ ch ∈ a.2,
            ∃ c' ∈ a'.2, c'.1.2.2 = ch.1 ∧ c'.1.2.1 = ch.2 := by
          simp only [trials', hy, not_false_eq_true, dite_true]
          refine ⟨_, Finset.mem_image.2 ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl, ?_⟩
          intro ch hch
          exact ⟨_, Finset.mem_image.2 ⟨⟨ch, hch⟩, Finset.mem_attach _ _, rfl⟩, rfl, rfl⟩
        refine le_iSup₂_of_le a' ha' (sup_le_sup (by rw [h1]) (iSup₂_le fun ch hch => ?_))
        obtain ⟨c', hc', e1, e2⟩ := h2 ch hch
        exact le_iSup₂_of_le c' hc' (le_of_eq (by simp only [e1, e2])))
      (fun y => y.1.1.length) Lv
      (fun y hy => desc_terminal_of_level b hb hm y.2 (hLv.trans hy))
      (by
        intro y hy a ha c hc
        obtain ⟨_, a0, _, _, hc0⟩ := hmem' y a ha
        obtain ⟨ch, _, _, _, e⟩ := hc0 c hc
        simp [e])
      ⟨([], i, start c₀), IsDesc.start⟩
    refine key.trans (sup_le_sup_left (iSup₂_le fun x hx => ?_) _)
    obtain ⟨y, _, hy, a', ha', rfl⟩ := hx
    obtain ⟨_, a, ha, hax, _⟩ := hmem' y a' ha'
    rw [← hax]
    refine le_iSup₂_of_le a.1 ?_ le_rfl
    simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨c₀, hc₀, y.1.2.2, hDmem c₀ i _ _ _ y.2, y.1.2.1, a, ha, rfl⟩

end MultilinearJumps.Progression

end
