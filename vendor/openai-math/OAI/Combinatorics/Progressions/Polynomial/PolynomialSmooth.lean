-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Operations

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
public import Mathlib.Topology.WithTopology
@[expose] public section

namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped ContDiff

theorem contDiff_mvPolynomial_aeval {σ R E : Type*} [CommSemiring R] [Algebra R ℝ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    (P : MvPolynomial σ R) (f : σ → E → ℝ)
    (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x => aeval (fun i => f i x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using (contDiff_const (c := algebraMap R ℝ a))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul, aeval_X] using hP.mul (hf i)

theorem contDiff_mvPolynomial {σ R : Type*} [Fintype σ] [CommSemiring R] [Algebra R ℝ]
    (P : MvPolynomial σ R) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x : σ → ℝ => aeval x P) :=
  contDiff_mvPolynomial_aeval (E := σ → ℝ) (n := n) P
    (fun i (x : σ → ℝ) => x i) (fun i => contDiff_apply ℝ (fun _ : σ => ℝ) i)

end Erdos3

end

end OAI
