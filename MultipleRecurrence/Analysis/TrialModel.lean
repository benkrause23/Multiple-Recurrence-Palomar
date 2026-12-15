module

public import MultipleRecurrence.Analysis.ProgressionSites

/-! # The trial model at a parent marked site (descent of Theorem 8.1)

One sampling trial at a parent marked site `(i, y, u)` given the common difference `n` (source lines
796–798, 815–821): marks for
the other slots drawn from `h_{a,·}(y + (b_a - b_i) n)` (the children's sites), one acceptance draw
for every tuple (accept the edge
`(e, y - b_i n, n)` of `Q` with probability `π̃/(D𝔞)` and a uniform basis index of its direction),
and the returned vector. -/

@[expose] public section

namespace MultilinearJumps.Progression

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d : ℕ}
variable {q : ℕ} [NeZero q] {R : Type} [Fintype R] [DecidableEq R]

/-- The tuple `τ` with slot `i` set to `u`. -/
def withSlot (τ : (a : Fin m) → Ω a) (i : Fin m) (u : Ω i) : (a : Fin m) → Ω a :=
  Function.update τ i u

/-- A fixed basis of the direction of the edge `en` at the marked site `(i, y, u)`, as a function on
`Fin d`
(junk-free: indices beyond the dimension give `0`). -/
noncomputable def dirBasis (L : R → Submodule ℝ (Amb Ω d)) (en : R × ZMod q × ZMod q) (i : Fin m)
    (y : ZMod q) (u : Ω i) (k : Fin d) : Amb Ω d :=
  if h : k.val < Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩)) then
    ((Module.finBasis ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩))) ⟨k.val, h⟩ : Amb Ω d)
  else 0

/-- The probability that the acceptance draw for the tuple `τ` at the parent `(i, y, u)` with common
difference `n` returns the edge `(e, y - b_i n, n)` and basis index `k`. -/
noncomputable def accSome (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q))
    (D : ℝ) (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (τ : (a : Fin m) → Ω a) (e : R)
    (k : Fin d) : ℝ :=
  open Classical in
  if (e, y - (b i : ZMod q) * n, n) ∈ Q ∧ T e = withSlot τ i u ∧
      k.val < Module.finrank ℝ (dir L (e, y - (b i : ZMod q) * n, n) (Sum.inr ⟨i, (y, u)⟩)) then
    edgeMass b h π T (e, y - (b i : ZMod q) * n, n) /
      (D * ((q : ℝ)⁻¹ ^ 2 *
        ∏ a, h a (withSlot τ i u a) (y - (b i : ZMod q) * n + (b a : ZMod q) * n))) /
      Module.finrank ℝ (dir L (e, y - (b i : ZMod q) * n, n) (Sum.inr ⟨i, (y, u)⟩))
  else 0

/-- The acceptance law for the tuple `τ`: `some (e, k)` with probability `accSome`, `none` (reject)
otherwise. -/
noncomputable def accLaw (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q))
    (D : ℝ) (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (τ : (a : Fin m) → Ω a) :
    Option (R × Fin d) → ℝ
  | none => 1 - ∑ e, ∑ k, accSome b h π T L Q D i y u n τ e k
  | some (e, k) => accSome b h π T L Q D i y u n τ e k

/-- The randomness of one trial: a mark for each slot other than `i` (the marks of the trial's
children),
and one acceptance draw for every tuple. -/
abbrev TrialRand (Ω : Fin m → Type) (R : Type) (d : ℕ) : Type :=
  ((a : Fin m) → Ω a) × (((a : Fin m) → Ω a) → Option (R × Fin d))

/-- The law of one trial at the parent `(i, y, u)` given the common difference `n`: independent
marks
`h_{a,·}(y + (b_a - b_i) n)` for `a ≠ i` (slot `i` carries the parent's mark `u`), and independent
acceptance
draws `accLaw` for every tuple. -/
noncomputable def trialLaw (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q))
    (D : ℝ) (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (ξ : TrialRand Ω R d) : ℝ :=
  (if ξ.1 i = u then 1 else 0) *
    (∏ a ∈ Finset.univ.erase i, h a (ξ.1 a) (y + ((b a - b i : ℤ) : ZMod q) * n)) *
  ∏ τ, accLaw b h π T L Q D i y u n τ (ξ.2 τ)

/-- The vector returned by a trial: the accepted edge's basis vector for the observed tuple of
marks, if
the accepted edge is valid (in `Q`, with that tuple, index within the dimension), else `0`. -/
noncomputable def trialVec (b : Fin m → ℤ) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d))
    (Q : Finset (R × ZMod q × ZMod q)) (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q)
    (ξ : TrialRand Ω R d) : Amb Ω d :=
  open Classical in
  match ξ.2 (withSlot ξ.1 i u) with
  | none => 0
  | some (e, k) =>
    if (e, y - (b i : ZMod q) * n, n) ∈ Q ∧ T e = withSlot ξ.1 i u then
      dirBasis L (e, y - (b i : ZMod q) * n, n) i y u k
    else 0

end MultilinearJumps.Progression

end
