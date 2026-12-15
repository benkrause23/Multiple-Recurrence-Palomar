-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib

-- Module-system port: the public imports below restore the modules this file saw before the port.
public import Batteries.Data.MLList.Heartbeats
public import Batteries.Recycling.MonadSatisfying.Lean
@[expose] public section

namespace OAI

section

namespace Erdos3.FreimanModel

def roundedGraphModuli {I : Type*} (N M : ℕ) : Option I → ℕ
  | none => N
  | some _ => M

def roundedGraphCoordinateEquiv {I : Type*} (N M : ℕ) :
    (ZMod N × (I → ZMod M)) ≃+ (∀ i : Option I, ZMod (roundedGraphModuli N M i)) where
  toFun x i := match i with
    | none => x.1
    | some j => x.2 j
  invFun x := (x none, fun i => x (some i))
  left_inv x := rfl
  right_inv x := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl

theorem roundedGraphModuli_neZero {I : Type*} (N M : ℕ) [NeZero N] [NeZero M] :
    ∀ i : Option I, NeZero (roundedGraphModuli N M i) := by
  intro i
  cases i <;> dsimp [roundedGraphModuli] <;> infer_instance

end Erdos3.FreimanModel

end

end OAI
