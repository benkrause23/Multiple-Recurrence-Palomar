module

public import Mathlib.Analysis.Complex.Basic
public import MultipleRecurrence.Tests.Defs
public import OAI.Combinatorics.Progressions.Nilpotent.NiltestAffineProjection
public import OAI.Combinatorics.Progressions.Nilpotent.NativeNilsequenceExpansion
public import OAI.Combinatorics.Progressions.Nilpotent.LocalMajorDenseSliceNiltest

/-! # Basic closure properties of the test families
Property N1, clauses 1-5 of the paper (monotonicity, bounds, degree zero, translates,
conjugates) and the relation of `Nils` to the library's `PositiveCyclicNiltest`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace TestsBasic

open RationalFilteredNilmanifold

/-- Constant niltests on the trivial nilmanifold have small complexity. -/
theorem const_complexity {σ : Type} (w : σ → ℕ) {c : ℂ} (hc : ‖c‖ ≤ 1) {p : ℝ} (hp : 2 ≤ p) :
    (Niltest.const (RationalTorus.trivialNilmanifold 0) w c).ComplexityLE p := by
  refine ⟨RationalTorus.trivialNilmanifold_geometry 0 (by linarith), ?_⟩
  change Real.log (2 + (‖c‖₊ : ℝ) + (0 : ℝ)) ≤ p
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + (‖c‖₊ : ℝ) + 0)
  have h2 : (‖c‖₊ : ℝ) = ‖c‖ := rfl
  linarith

theorem norm_le_one_of_unit {z : ℂ} (h : z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1) : ‖z‖ ≤ 1 := by
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h.1)
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.2.1]
  exact h.2.2

theorem eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simpa using h)

end TestsBasic

open TestsBasic RationalFilteredNilmanifold

theorem Nils.mono {s s' : ℕ} {p p' : ℝ} {F : ℤ → ℝ} (h : F ∈ Nils s p) (hs : s ≤ s')
    (hp : p ≤ p') : F ∈ Nils s' p' := by
  rcases h with ⟨D, hst, T, hT, hc, he⟩
  exact .of_test D (hst.trans hs) T hT (hc.mono hp) he

theorem NilC.mono {s s' : ℕ} {p p' : ℝ} {F : ℤ → ℂ} (h : F ∈ NilC s p) (hs : s ≤ s')
    (hp : p ≤ p') : F ∈ NilC s' p' := by
  rcases h with ⟨D, hst, T, hT, hc, he⟩
  exact .of_test D (hst.trans hs) T hT (hc.mono hp) he

theorem Nils.mem_Icc {s : ℕ} {p : ℝ} {F : ℤ → ℝ} (h : F ∈ Nils s p) (n : ℤ) :
    0 ≤ F n ∧ F n ≤ 1 := by
  rcases h with ⟨D, hst, T, hT, hc, he⟩
  rw [he]
  exact (hT _).2

theorem NilC.norm_le_one {s : ℕ} {p : ℝ} {F : ℤ → ℂ} (h : F ∈ NilC s p) (n : ℤ) :
    ‖F n‖ ≤ 1 := by
  rcases h with ⟨D, hst, T, hT, hc, he⟩
  rw [he]
  exact hT _

theorem Nils.ofReal_mem_NilC {s : ℕ} {p : ℝ} {F : ℤ → ℝ} (h : F ∈ Nils s p) :
    (fun n => (F n : ℂ)) ∈ NilC s p := by
  rcases h with ⟨D, hst, T, hT, hc, he⟩
  refine .of_test D hst T (fun z => norm_le_one_of_unit (hT z)) hc ?_
  intro n
  rw [he]
  exact (eq_ofReal_re (hT _).1).symm

theorem Nils_zero_iff {p : ℝ} (hp : 2 ≤ p) {F : ℤ → ℝ} :
    F ∈ Nils 0 p ↔ ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ F = fun _ => c := by
  constructor
  · rintro ⟨D, hst, T, hT, hc, he⟩
    obtain rfl : _ = 0 := Nat.le_zero.mp hst
    refine ⟨(T.observable (QuotientGroup.mk 1)).re, (hT _).2.1, (hT _).2.2, ?_⟩
    funext n
    rw [he, Niltest.eval_step_zero]
  · rintro ⟨c, h0, h1, rfl⟩
    refine .of_test (RationalTorus.trivialNilmanifold 0) le_rfl
      (Niltest.const (RationalTorus.trivialNilmanifold 0) _ (c : ℂ)) ?_ ?_ (fun n => rfl)
    · intro z
      exact ⟨by simp [Niltest.const], by simpa [Niltest.const] using h0,
        by simpa [Niltest.const] using h1⟩
    · refine const_complexity _ ?_ hp
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1

theorem NilC_zero_iff {p : ℝ} (hp : 2 ≤ p) {F : ℤ → ℂ} :
    F ∈ NilC 0 p ↔ ∃ c : ℂ, ‖c‖ ≤ 1 ∧ F = fun _ => c := by
  constructor
  · rintro ⟨D, hst, T, hT, hc, he⟩
    obtain rfl : _ = 0 := Nat.le_zero.mp hst
    refine ⟨T.observable (QuotientGroup.mk 1), hT _, ?_⟩
    funext n
    rw [he, Niltest.eval_step_zero]
  · rintro ⟨c, h1, rfl⟩
    exact .of_test (RationalTorus.trivialNilmanifold 0) le_rfl
      (Niltest.const (RationalTorus.trivialNilmanifold 0) _ c) (fun z => h1)
      (const_complexity _ h1 hp) (fun n => rfl)

theorem Nils.translate {s : ℕ} {p : ℝ} {F : ℤ → ℝ} (h : F ∈ Nils s p) (k : ℤ) :
    (fun n => F (n + k)) ∈ Nils s p := by
  rcases h with ⟨D, hst, T, hT, hc, he⟩
  refine .of_test D hst (T.translate (fun _ => one_pos) (fun _ => k)) hT hc ?_
  intro n
  rw [he, Niltest.eval_translate]
  rfl

theorem NilC.translate {s : ℕ} {p : ℝ} {F : ℤ → ℂ} (h : F ∈ NilC s p) (k : ℤ) :
    (fun n => F (n + k)) ∈ NilC s p := by
  rcases h with ⟨D, hst, T, hT, hc, he⟩
  refine .of_test D hst (T.translate (fun _ => one_pos) (fun _ => k)) hT hc ?_
  intro n
  rw [he, Niltest.eval_translate]
  rfl

theorem NilC.conj {s : ℕ} {p : ℝ} {F : ℤ → ℂ} (h : F ∈ NilC s p) :
    (fun n => star (F n)) ∈ NilC s p := by
  rcases h with ⟨D, hst, T, hT, hc, he⟩
  refine .of_test D hst T.conjugate (fun z => ?_) ((Niltest.conjugate_complexityLE T p).2 hc) ?_
  · exact (norm_star _).le.trans (hT z)
  · intro n
    rw [he, Niltest.eval_conjugate]

theorem positiveCyclicNiltest_iff {d N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℝ} :
    PositiveCyclicNiltest.{0} d N p f ↔ ∃ F ∈ Nils d p, ∀ x : ZMod N, f x = F (x.val : ℤ) := by
  constructor
  · rintro ⟨D, hst, T, hT, hc, he⟩
    exact ⟨fun n => (T.eval (fun _ => n)).re, .of_test D hst T hT hc (fun n => rfl), he⟩
  · rintro ⟨F, ⟨D, hst, T, hT, hc, he⟩, hf⟩
    exact .of_test D hst T hT hc (fun x => by rw [hf, he]; rfl)

end MultilinearJumps

end
