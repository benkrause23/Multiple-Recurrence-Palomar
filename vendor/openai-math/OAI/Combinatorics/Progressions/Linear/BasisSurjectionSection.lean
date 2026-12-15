-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.LinearAlgebra.Basis.Defs

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.Except
public import Batteries.Data.UInt
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Control.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
@[expose] public section

namespace OAI

section

namespace Erdos3

open Module

variable {R E F I : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
    [AddCommMonoid F] [Module R F]

noncomputable def basisSurjectionSection (q : E →ₗ[R] F) (hq : Function.Surjective q)
    (b : Basis I R F) : F →ₗ[R] E :=
  b.constr R (fun i => (hq (b i)).choose)

theorem basisSurjectionSection_rightInverse (q : E →ₗ[R] F) (hq : Function.Surjective q)
    (b : Basis I R F) (x : F) : q (basisSurjectionSection q hq b x) = x := by
  have he : q.comp (basisSurjectionSection q hq b) = LinearMap.id := by
    apply b.ext
    intro i
    change q (b.constr R (fun j => (hq (b j)).choose) (b i)) = b i
    rw [b.constr_basis]
    exact (hq (b i)).choose_spec
  exact LinearMap.congr_fun he x

end Erdos3

end

end OAI
