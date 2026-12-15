-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.LinearAlgebra.Span.Basic

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Control.Nondet.Basic
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Control.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
@[expose] public section

namespace OAI

section

namespace Erdos3

theorem submodule_comap_iSup_of_le_range {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {I : Sort*} (f : M →ₗ[R] N) (hf : Function.Injective f)
    (P : I → Submodule R N) (hP : ∀ i, P i ≤ LinearMap.range f) :
    (⨆ i, P i).comap f = ⨆ i, (P i).comap f := by
  apply Submodule.map_injective_of_injective hf
  rw [Submodule.map_comap_eq_of_le (iSup_le hP), Submodule.map_iSup]
  exact iSup_congr (fun i => (Submodule.map_comap_eq_of_le (hP i)).symm)

end Erdos3

end

end OAI
