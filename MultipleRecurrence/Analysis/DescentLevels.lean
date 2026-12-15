module

public import MultipleRecurrence.Analysis.FormalDescent

/-! # Updating the auxiliary shifts level by level

`decodeAux` inverts `auxIdx`; `updateLevel Zold ℓ Zℓ` replaces the auxiliary shifts of level `ℓ`
(the fresh pairs `Z'`, `Z''` of its `J` batches) by `Zℓ` and keeps the others (source lines
808–816: "At each of L levels introduce J fresh independent pairs"). -/

@[expose] public section

namespace MultilinearJumps.Descent

/-- The level, batch and component (`0` for `Z'`, `1` for `Z''`) of an auxiliary index. -/
def decodeAux {L J : ℕ} (z : Fin (L * J * 2)) : Fin L × Fin J × Fin 2 :=
  ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).1,
    (finProdFinEquiv.symm (finProdFinEquiv.symm z).1).2, (finProdFinEquiv.symm z).2)

/-- The auxiliary shifts with those of level `ℓ` replaced by the fresh pairs `Zℓ`. -/
def updateLevel {q L J : ℕ} (Zold : Fin (L * J * 2) → ZMod q) (ℓ : Fin L)
    (Zℓ : Fin J → ZMod q × ZMod q) : Fin (L * J * 2) → ZMod q := fun z ↦
  if (decodeAux z).1 = ℓ then
    (if (decodeAux z).2.2 = 0 then (Zℓ (decodeAux z).2.1).1 else (Zℓ (decodeAux z).2.1).2)
  else Zold z

end MultilinearJumps.Descent

end
