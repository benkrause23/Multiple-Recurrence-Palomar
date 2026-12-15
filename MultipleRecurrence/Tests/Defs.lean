module

public import OAI.Combinatorics.Progressions.Nilpotent.NiltestComplement

/-!
# The test families `Nils_s(p)` and `NilC_s(p)`

Graph nodes `def:tests` (paper `sources/Multilinear_Jumps_Standalone.tex`, lines 196–203) and
`NS/def:nilsequences` (supplement `sources/Nilsequence_Properties.tex`, lines 80–97).

The paper takes for its test families "the classes of [AP, Definition A.1], with the stated
bounds on the defining functions" (line 200). The supplement fixes the conventions: a test of
degree at most `s` and logarithmic complexity at most `q` is `n ↦ F(a(n)Γ)` for a polynomial
orbit `a` adapted to a rational filtration of step at most `s` on a nilmanifold `G/Γ` of
complexity at most `q`, with `F` Lipschitz; `Nils_s(q)` consists of the one-variable tests with
`0 ≤ F ≤ 1`, and a complex test has `|F| ≤ 1`.

We build these classes from the vendored library of [AP] (`vendor/openai-math`), whose niltests
`OAI.Erdos3.RationalFilteredNilmanifold.Niltest` with `ComplexityLE` are exactly
[AP, Definition A.1] (definition audit `docs/ap-port/definition-audit.md`). The definitions mirror
the library's own class of positive cyclic tests, `OAI.Erdos3.PositiveCyclicNiltest`, on `ℤ`
instead of `ℤ/Nℤ`:

* one variable with weight `1` (ordinary degree), evaluated at `fun _ => n`;
* the step `s'` of the filtration is at most the degree index `s` (the indices are upper bounds,
  paper lines 196–198);
* `0 ≤ F ≤ 1` (resp. `|F| ≤ 1`) holds for the defining function on the whole nilmanifold, as in
  "`F : G/Γ → [0,1]`";
* the Lie algebra carrier lives in `Type`, as in every use of the library's classes.

The value of a positive test is the real part of the niltest's complex value; its imaginary part
vanishes because the defining function is real.
-/

@[expose] public section

namespace MultilinearJumps

open OAI.Erdos3
open scoped TensorProduct

/-- `PositiveTest s p F`: `F : ℤ → ℝ` is a positive test of degree at most `s` and logarithmic
complexity at most `p`, i.e. `F n = F₀(a(n)Γ)` for a one-variable niltest of [AP, Definition A.1]
of complexity at most `p` on a rational filtered nilmanifold of step at most `s`, whose defining
function `F₀` takes values in `[0,1]`. -/
inductive PositiveTest (s : ℕ) (p : ℝ) (F : ℤ → ℝ) : Prop where
  | of_test {L : Type} [LieRing L] [LieAlgebra ℚ L] {step dim : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L step dim) (hstep : step ≤ s)
      (T : D.Niltest (fun _ : Unit => 1)) (hpositive : T.UnitIntervalValued)
      (hcomplexity : T.ComplexityLE p)
      (heval : ∀ n : ℤ, F n = (T.eval (fun _ => n)).re) :
      PositiveTest s p F

/-- `ComplexTest s p F`: `F : ℤ → ℂ` is a complex test of degree at most `s` and logarithmic
complexity at most `p`, i.e. `F n = F₀(a(n)Γ)` for a one-variable niltest of [AP, Definition A.1]
of complexity at most `p` on a rational filtered nilmanifold of step at most `s`, whose defining
function `F₀` has modulus at most `1`. -/
inductive ComplexTest (s : ℕ) (p : ℝ) (F : ℤ → ℂ) : Prop where
  | of_test {L : Type} [LieRing L] [LieAlgebra ℚ L] {step dim : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L step dim) (hstep : step ≤ s)
      (T : D.Niltest (fun _ : Unit => 1)) (hbound : ∀ z, ‖T.observable z‖ ≤ 1)
      (hcomplexity : T.ComplexityLE p)
      (heval : ∀ n : ℤ, F n = T.eval (fun _ => n)) :
      ComplexTest s p F

/-- The family `Nils_s(p)` of positive tests (paper line 197). -/
def Nils (s : ℕ) (p : ℝ) : Set (ℤ → ℝ) := {F | PositiveTest s p F}

/-- The family `NilC_s(p)` of complex tests (paper line 198). -/
def NilC (s : ℕ) (p : ℝ) : Set (ℤ → ℂ) := {F | ComplexTest s p F}

end MultilinearJumps

end
