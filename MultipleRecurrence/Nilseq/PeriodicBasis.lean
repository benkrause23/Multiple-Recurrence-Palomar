module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import MultipleRecurrence.Nilseq.PiChar

/-!
# Periodic lattice: an adapted basis of `H₁`

A basis of `H₁ = 𝔥₁` adapted to the filtration `𝔥_j` (a nested greedy extension of the controlled
layer bases), with the coordinate heights of its vectors in the declared basis controlled by the
heights of the layer bases.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace W66B

namespace Chain
section
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem chain_basis : ∀ (n : ℕ) (T : ℕ → Set V) (U : ℕ → Submodule ℚ V),
    Antitone U → (∀ j, Submodule.span ℚ (T j) = U j) → U n = ⊥ →
    ∃ B : ℕ → Set V, (∀ j, Submodule.span ℚ (B j) = U j) ∧
      LinearIndepOn ℚ id (B 0) ∧
      (∀ j, B (j + 1) ⊆ B j) ∧ (∀ j, B j ⊆ ⋃ k, T k) := by
  intro n
  induction n with
  | zero =>
    intro T U hU hT hn
    have hbot : ∀ j, U j = ⊥ := fun j => le_bot_iff.mp (hn ▸ hU (Nat.zero_le j))
    exact ⟨fun _ => ∅, fun j => by simp [hbot j], linearIndepOn_empty ℚ id, fun _ => subset_rfl,
      fun _ => Set.empty_subset _⟩
  | succ n ih =>
    intro T U hU hT hn
    obtain ⟨B', hsp, hli, hanti, hT'⟩ := ih (fun j => T (j + 1)) (fun j => U (j + 1))
      (fun i j h => hU (Nat.succ_le_succ h)) (fun j => hT (j + 1)) hn
    obtain ⟨b, hbt, hBb, htb, hlib⟩ := exists_linearIndepOn_id_extension hli
      (Set.subset_union_left : B' 0 ⊆ B' 0 ∪ T 0)
    have hspb : Submodule.span ℚ b = U 0 := by
      apply le_antisymm
      · rw [← hT 0]
        refine Submodule.span_le.mpr ?_
        intro x hx
        rcases hbt hx with h | h
        · have : x ∈ Submodule.span ℚ (B' 0) := Submodule.subset_span h
          rw [hsp 0] at this
          rw [hT 0]; exact hU (Nat.zero_le 1) this
        · exact Submodule.subset_span h
      · rw [← hT 0]
        exact (Submodule.span_mono (Set.subset_union_right : T 0 ⊆ B' 0 ∪ T 0)).trans
          (Submodule.span_le.mpr htb)
    refine ⟨fun j => Nat.casesOn j b (fun k => B' k), ?_, hlib, ?_, ?_⟩
    · intro j; cases j with
      | zero => exact hspb
      | succ k => exact hsp k
    · intro j; cases j with
      | zero => exact hBb
      | succ k => exact hanti k
    · intro j; cases j with
      | zero =>
        intro x hx
        rcases hbt hx with h | h
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hT' 0 h)
          exact Set.mem_iUnion.mpr ⟨k + 1, hk⟩
        · exact Set.mem_iUnion.mpr ⟨0, h⟩
      | succ k =>
        intro x hx
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hT' k hx)
        exact Set.mem_iUnion.mpr ⟨m + 1, hm⟩
end
end Chain

namespace Chain
section
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem adapted_basis (n : ℕ) (T : ℕ → Set V) (U : ℕ → Submodule ℚ V)
    (hanti : Antitone U) (hT : ∀ j, Submodule.span ℚ (T j) = U j) (hn : U n = ⊥)
    (htop : U 0 = ⊤) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℚ V) (w : Fin d → ℕ),
      (∀ j, U j = Submodule.span ℚ (b '' {i | j ≤ w i})) ∧ ∀ i, b i ∈ ⋃ k, T k := by
  classical
  obtain ⟨B, hsp, hli, hB, hBT⟩ := chain_basis n T U hanti hT hn
  have hsub : ∀ j, B j ⊆ B 0 := by
    intro j
    induction j with
    | zero => exact subset_rfl
    | succ k ih => exact (hB k).trans ih
  have hanti' : ∀ {i j : ℕ}, i ≤ j → B j ⊆ B i := by
    intro i j hij
    induction hij with
    | refl => exact subset_rfl
    | step h ih => exact (hB _).trans ih
  have hli0 : LinearIndependent ℚ ((↑) : B 0 → V) := hli
  have : Finite (B 0) := hli0.finite
  let e : Fin (Nat.card (B 0)) ≃ B 0 := (Finite.equivFin (B 0)).symm
  have hv : LinearIndependent ℚ (fun i : Fin (Nat.card (B 0)) => (e i : V)) :=
    hli0.comp e e.injective
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : Fin (Nat.card (B 0)) => (e i : V))) := by
    have : Set.range (fun i : Fin (Nat.card (B 0)) => (e i : V)) = B 0 := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    rw [this, hsp 0, htop]
  let bs := Module.Basis.mk hv hspan
  have hbs : ∀ i, bs i = (e i : V) := fun i => Module.Basis.mk_apply hv hspan i
  let w : Fin (Nat.card (B 0)) → ℕ := fun i => Nat.findGreatest (fun j => (e i : V) ∈ B j) n
  have hBn : B n = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hx0 : x ∈ Submodule.span ℚ (B n) := Submodule.subset_span hx
    rw [hsp n, hn] at hx0
    have hx0' : x = 0 := by simpa using hx0
    have hxB : x ∈ B 0 := hsub n hx
    have := hli0.ne_zero ⟨x, hxB⟩
    exact this hx0'
  have key : ∀ i j, (e i : V) ∈ B j ↔ j ≤ w i := by
    intro i j
    constructor
    · intro hj
      have hjn : j ≤ n := by
        by_contra hjn
        have : B j ⊆ B n := hanti' (not_le.mp hjn).le
        rw [hBn] at this
        exact this hj
      exact Nat.le_findGreatest hjn hj
    · intro hj
      have hw : (e i : V) ∈ B (w i) :=
        Nat.findGreatest_spec (P := fun j => (e i : V) ∈ B j) (Nat.zero_le n) (e i).2
      exact hanti' hj hw
  refine ⟨Nat.card (B 0), bs, w, ?_, ?_⟩
  · intro j
    rw [← hsp j]
    congr 1
    ext x
    constructor
    · intro hx
      have hxe := congrArg Subtype.val (e.apply_symm_apply ⟨x, hsub j hx⟩)
      refine ⟨e.symm ⟨x, hsub j hx⟩, (key _ j).mp ?_, ?_⟩
      · rw [hxe]; exact hx
      · rw [hbs]; exact hxe
    · rintro ⟨i, hi, rfl⟩
      rw [hbs]; exact (key i j).mpr hi
  · intro i
    rw [hbs]; exact hBT 0 (e i).2
end
end Chain


section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem FH_layer_zero : (FH F W).layer 0 = ⊤ := by
  apply top_unique
  rw [← (FH F W).one_eq_top]
  exact (FH F W).antitone (Nat.zero_le 1)

theorem FH_layer_eq (j : ℕ) :
    (FH F W).layer j = (F.gradedRefiltrationLayer W j).comap (H1 F W).incl.toLinearMap := rfl

theorem H1_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ L) {B : ℕ}
    (he : ∀ j, ∃ e : Module.Basis (Fin (Module.finrank ℚ (F.gradedRefiltrationLayer W j))) ℚ
        (F.gradedRefiltrationLayer W j),
      ∀ i k, RationalHeightLE (b.repr (e i : L) k) B) :
    ∃ (d₁ : ℕ) (b' : Module.Basis (Fin d₁) ℚ (H1 F W)) (w' : Fin d₁ → ℕ),
      (∀ j, (FH F W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i})) ∧
      ∀ i k, RationalHeightLE (b.repr (b' i).1 k) B := by
  classical
  have : FiniteDimensional ℚ L := b.finiteDimensional_of_finite
  choose e he using he
  let lvl : ℕ → ℕ := fun j => max j 1
  have hmem : ∀ j i, ((e (lvl j) i : F.gradedRefiltrationLayer W (lvl j)) : L) ∈ H1 F W := by
    intro j i
    have h1 : F.gradedRefiltrationLayer W (lvl j) ≤ F.gradedRefiltrationLayer W 1 :=
      F.gradedRefiltrationLayer_antitone W (le_max_right _ _)
    exact h1 (e (lvl j) i).2
  let T : ℕ → Set (H1 F W) := fun j =>
    Set.range (fun i => (⟨(e (lvl j) i : L), hmem j i⟩ : H1 F W))
  let U : ℕ → Submodule ℚ (H1 F W) := fun j => (FH F W).layer (lvl j)
  have hU : Antitone U := fun i j hij => (FH F W).antitone (max_le_max hij le_rfl)
  have hspan : ∀ j, Submodule.span ℚ (T j) = U j := by
    intro j
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (e (lvl j) i).2
    · intro x hx
      have hxL : (x : L) ∈ F.gradedRefiltrationLayer W (lvl j) := hx
      have hrange : Submodule.span ℚ (Set.range (fun i => (e (lvl j) i : L))) =
          F.gradedRefiltrationLayer W (lvl j) := by
        have := (e (lvl j)).span_eq
        have h2 := congrArg (Submodule.map (F.gradedRefiltrationLayer W (lvl j)).subtype) this
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h2
        refine Eq.trans ?_ h2
        congr 1
        ext y; simp
      have hmap : Submodule.map (H1 F W).incl.toLinearMap (Submodule.span ℚ (T j)) =
          F.gradedRefiltrationLayer W (lvl j) := by
        rw [Submodule.map_span, ← hrange]
        congr 1
        ext y; simp [T]
      have : (H1 F W).incl.toLinearMap x ∈ Submodule.map (H1 F W).incl.toLinearMap
          (Submodule.span ℚ (T j)) := by rw [hmap]; exact hxL
      obtain ⟨y, hy, hyx⟩ := this
      have : y = x := Subtype.ext hyx
      rw [← this]; exact hy
  obtain ⟨d₁, b', w', hl, hT⟩ := Chain.adapted_basis (s + 2) T U hU hspan
    (by simp only [U, lvl]; rw [max_eq_left (by omega)]; exact (FH F W).terminal)
    (by simp only [U, lvl]; exact (FH F W).one_eq_top)
  refine ⟨d₁, b', w', ?_, ?_⟩
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have := hl 0
      simp only [U, lvl] at this
      rw [FH_layer_zero]
      rw [max_eq_right (by omega), (FH F W).one_eq_top] at this
      exact this
    · have := hl j
      simp only [U, lvl] at this
      rwa [max_eq_left hj] at this
  · intro i k
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hT i)
    obtain ⟨c, hc⟩ := hm
    rw [← hc]
    exact he _ c k

end
end W66B

end MultilinearJumps.Nilseq

end
