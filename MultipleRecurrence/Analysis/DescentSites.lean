module

public import MultipleRecurrence.Analysis.DescentTree

/-! # The parent-dependent part of the common difference in the descent

`npar q b c i Z Zaux` is `-∑_{a' ≠ i} ∑_{ℓ ∈ D_{a'}} c_ℓ Z_ℓ / (b_{a'} - b_i)` evaluated modulo `q`
(primary and auxiliary groups; source lines 815–816), so that the child in slot `a` sits at
`y(c) + (b_a - b_i) n_v` with `n_v = npar + Z' + v Z''`. -/

@[expose] public section

namespace MultilinearJumps.Descent

variable {t A m : ℕ}

/-- The parent-dependent part of the common difference,
`-∑_{a' ≠ i} ∑_{ℓ ∈ D_{a'}} c_ℓ Z_ℓ / (b_{a'} - b_i)` (primary and auxiliary groups), evaluated
modulo
`q`. -/
noncomputable def npar (q : ℕ) [Fact q.Prime] (b : Fin m → ℤ) (c : FormalVec t A) (i : Fin m)
    (Z : Fin t → ZMod q) (Zaux : Fin A → ZMod q) : ZMod q :=
  -((∑ l, match primOwner c i l with
      | none => 0
      | some a' => (c.prim l : ZMod q) * Z l / ((b a' - b i : ℤ) : ZMod q)) +
    ∑ l, match auxOwner c i l with
      | none => 0
      | some a' => (c.aux l : ZMod q) * Zaux l / ((b a' - b i : ℤ) : ZMod q))

end MultilinearJumps.Descent

end
