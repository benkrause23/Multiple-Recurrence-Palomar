-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Real.Basic

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
@[expose] public section

namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

noncomputable def normalizedRealPolynomialChart (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) : U ⊕ B → MvPolynomial (U ⊕ B) ℝ :=
  Sum.elim (fun i => C ((H i)⁻¹) * X (Sum.inl i))
    (fun j => X (Sum.inr j) - rename Sum.inl (A j))

@[simp] theorem normalizedRealPolynomialChart_inl (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (i : U) :
    normalizedRealPolynomialChart H A (Sum.inl i) = C ((H i)⁻¹) * X (Sum.inl i) :=
  rfl

@[simp] theorem normalizedRealPolynomialChart_inr (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (j : B) :
    normalizedRealPolynomialChart H A (Sum.inr j) =
      X (Sum.inr j) - rename Sum.inl (A j) :=
  rfl

@[simp] theorem normalizedRealPolynomialChart_eval (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (u : U → ℝ) (b : B → ℝ) (j : U ⊕ B) :
    eval (Sum.elim u b) (normalizedRealPolynomialChart H A j) =
      Sum.elim (fun i => u i / H i) (fun i => b i - eval u (A i)) j := by
  cases j <;>
    simp [normalizedRealPolynomialChart, eval_rename, Function.comp_def,
      div_eq_mul_inv, mul_comm]

theorem normalizedRealPolynomialChart_eval_comp (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (u : U → ℝ) (b : B → ℝ) :
    eval (Sum.elim u b) ∘ normalizedRealPolynomialChart H A =
      Sum.elim (fun i => u i / H i) (fun i => b i - eval u (A i)) := by
  funext j
  exact normalizedRealPolynomialChart_eval H A u b j

theorem eval_normalizedRealPolynomialChart_substitution (H : U → ℝ)
    (A : B → MvPolynomial U ℝ) (u : U → ℝ) (b : B → ℝ)
    (p : MvPolynomial (U ⊕ B) ℝ) :
    eval (Sum.elim u b) (eval₂Hom C (normalizedRealPolynomialChart H A) p) =
      eval (Sum.elim (fun i => u i / H i) (fun i => b i - eval u (A i))) p := by
  rw [coe_eval₂Hom, ← eval_assoc, normalizedRealPolynomialChart_eval_comp]

end Erdos3

end

end OAI
