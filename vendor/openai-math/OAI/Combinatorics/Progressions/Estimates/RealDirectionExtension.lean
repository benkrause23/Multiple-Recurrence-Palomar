-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi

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
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Control.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.Enum
public import Mathlib.Data.String.Defs
@[expose] public section

namespace OAI

section

namespace Erdos3

variable {σ E : Type*} [Fintype σ] [AddCommGroup E] [Module ℚ E] [Module ℝ E]

noncomputable def realDirectionExtension (f : (σ → ℚ) →ₗ[ℚ] E) : (σ → ℝ) →ₗ[ℝ] E := by
  classical
  exact ∑ i, (LinearMap.proj i).smulRight (f (Pi.single i 1))

open scoped Classical in
theorem realDirectionExtension_apply (f : (σ → ℚ) →ₗ[ℚ] E) (h : σ → ℝ) :
    realDirectionExtension f h = ∑ i, h i • f (Pi.single i 1) := by
  classical
  simp only [realDirectionExtension, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]

theorem realDirectionExtension_rat (f : (σ → ℚ) →ₗ[ℚ] E) (h : σ → ℚ) :
    realDirectionExtension f (fun i => (h i : ℝ)) = f h := by
  classical
  rw [realDirectionExtension_apply]
  have he : h = ∑ i, h i • Pi.single i (1 : ℚ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact ratCast_smul_eq ℝ ℚ (h i) _

end Erdos3

end

end OAI
