module

public import MultipleRecurrence.Nilseq.ClosureVisible

/-!
# Normal representative `τ_U`: the degree filtration of the polynomial-map Lie algebra

The adapted polynomial maps form a nilpotent Lie algebra `AlgL F` (the BCH group `AMap F` is its
group).  The coefficients of total degree `≤ j` that vanish form a Lie ideal `vanishIdeal F j`, with
`⁅I_a, I_b⁆ ⊆ I_{a+b+1}`.  Consequently the BCH product of two maps `g, h` with `⁅g, h⁆ ∈ I_k`
is the sum in all coefficients of degree `≤ k`, and the quotient groups `AMap F / I_j` carry the
bookkeeping of the degree recursion: `step_agree` is one step of the recursion defining `τ_U`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace TauAux

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- coefficients of a bracket of vector polynomials -/
theorem coefficients_lie (x y : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) (γ : MultiIndex) :
    coefficients ⁅x, y⁆ γ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal γ,
      ⁅coefficients x q.1, coefficients y q.2⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul p v =>
    induction y using TensorProduct.inductionOn with
    | tmul q w =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      simp only [coefficients_tmul, MvPolynomial.coeff_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_lie, lie_smul, smul_smul]
    | add y y' hy hy' =>
      rw [ClosureAux.vlie_add, map_add, Finsupp.add_apply, hy, hy']
      simp [lie_add, Finset.sum_add_distrib]
  | add x x' hx hx' =>
    rw [ClosureAux.vadd_lie, map_add, Finsupp.add_apply, hx, hx']
    simp [add_lie, Finset.sum_add_distrib]

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} (F : NilpotentLieFiltration L s)

/-- the Lie algebra of adapted polynomial maps -/
abbrev AlgL : Type _ := ↥(F.realification.adaptedLieSubalgebra (fun _ : Var => 1))

theorem deg_add (a b : MultiIndex) : deg (a + b) = deg a + deg b := by
  unfold deg; exact map_add _ _ _

theorem deg_eq_zero_iff (a : MultiIndex) : deg a = 0 ↔ a = 0 := by
  rw [ClosureAux.deg_eq_sum]
  simp [Finsupp.ext_iff, Fin.forall_fin_succ]

theorem deg_zero : deg (0 : MultiIndex) = 0 := (deg_eq_zero_iff 0).mpr rfl

theorem le_deg_left (a b : MultiIndex) : deg a ≤ deg (a + b) := by
  rw [deg_add]; omega

/-- ideal of polynomial maps whose coefficients of total degree `≤ j` vanish -/
def vanishIdeal (j : ℕ) : LieIdeal ℚ (AlgL F) where
  carrier := {x | ∀ β, deg β ≤ j → coefficients (x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) β = 0}
  add_mem' := by
    intro x y hx hy β hβ
    simp [hx β hβ, hy β hβ]
  zero_mem' := by intro β _; simp
  smul_mem' := by
    intro c x hx β hβ
    simp [hx β hβ]
  lie_mem := by
    intro x y hy β hβ
    change coefficients ⁅(x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)), (y : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L))⁆ β = 0
    rw [coefficients_lie]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have : deg q.2 ≤ j := by
      have := le_deg_left q.2 q.1
      rw [add_comm, hq'] at this
      omega
    rw [hy q.2 this, lie_zero]

theorem mem_vanishIdeal {j : ℕ} {x : AlgL F} :
    x ∈ vanishIdeal F j ↔ ∀ β, deg β ≤ j → coefficients (x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) β = 0 :=
  Iff.rfl

theorem bracket_mem_vanishIdeal {a b : ℕ} {x y : AlgL F} (hx : x ∈ vanishIdeal F a)
    (hy : y ∈ vanishIdeal F b) : ⁅x, y⁆ ∈ vanishIdeal F (a + b + 1) := by
  intro β hβ
  change coefficients ⁅(x : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)), (y : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L))⁆ β = 0
  rw [coefficients_lie]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  have hd : deg q.1 + deg q.2 = deg β := by rw [← deg_add, hq']
  by_cases h1 : deg q.1 ≤ a
  · rw [hx q.1 h1, zero_lie]
  · have h2 : deg q.2 ≤ b := by omega
    rw [hy q.2 h2, lie_zero]


theorem lieBCH_sub_add_mem {M : Type*} [LieRing M] [LieAlgebra ℚ M] {n : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ M M n = ⊥) (I : LieIdeal ℚ M) {x y : M}
    (h : ⁅x, y⁆ ∈ I) : lieBCH n x y - (x + y) ∈ I := by
  apply (lieQuotientMap_eq_zero I _).mp
  rw [map_sub, map_lieBCH, map_add]
  have h0 : ⁅lieQuotientMap I x, lieQuotientMap I y⁆ = 0 := by
    rw [← LieHom.map_lie]; exact (lieQuotientMap_eq_zero I _).mpr h
  rw [lieBCH_eq_add_of_lie_eq_zero (lie_quotient_lowerCentralSeries_eq_bot hnil I) h0, sub_self]

/-- the logarithm of an adapted map, as an element of the Lie algebra -/
theorem mul_coord (g h : AMap F) :
    (g * h).coord = lieBCH s g.coord h.coord := rfl

theorem coefficients_mul_add {k : ℕ} {g h : AMap F} (hgh : ⁅g.coord, h.coord⁆ ∈ vanishIdeal F k)
    (β : MultiIndex) (hβ : deg β ≤ k) :
    coefficients (g * h).log β = coefficients g.log β + coefficients h.log β := by
  have := lieBCH_sub_add_mem (F.realification.adaptedPolynomialFiltration (fun _ : Var => 1)).lowerCentralSeries_eq_bot
    (vanishIdeal F k) hgh β hβ
  have e : (g * h).log = ((lieBCH s g.coord h.coord : AlgL F) : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) := rfl
  rw [e]
  have e2 : ((lieBCH s g.coord h.coord - (g.coord + h.coord) : AlgL F) : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) =
      ((lieBCH s g.coord h.coord : AlgL F) : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) - (g.log + h.log) := rfl
  rw [e2, map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply] at this
  exact sub_eq_zero.mp this


variable {F}

/-- all coefficients of total degree `≤ j` vanish -/
def Vanish (j : ℕ) (g : AMap F) : Prop :=
  ∀ β, deg β ≤ j → coefficients g.log β = 0

theorem vanish_iff_mem {j : ℕ} {g : AMap F} : Vanish j g ↔ g.coord ∈ vanishIdeal F j := Iff.rfl

theorem Vanish.mono {j k : ℕ} {g : AMap F} (h : Vanish j g) (hkj : k ≤ j) : Vanish k g :=
  fun β hβ => h β (hβ.trans hkj)

theorem vanish_one (j : ℕ) : Vanish j (1 : AMap F) := by
  intro β _
  change coefficients (0 : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] L)) β = 0
  simp

theorem bracket_mem_of_vanish {a b : ℕ} {g h : AMap F} (hg : Vanish a g) (hh : Vanish b h)
    {k : ℕ} (hk : k ≤ a + b + 1) : ⁅g.coord, h.coord⁆ ∈ vanishIdeal F k := by
  intro β hβ
  exact bracket_mem_vanishIdeal F hg hh β (hβ.trans hk)

theorem coefficients_mul_add' {k a b : ℕ} {g h : AMap F} (hg : Vanish a g) (hh : Vanish b h)
    (hk : k ≤ a + b + 1) (β : MultiIndex) (hβ : deg β ≤ k) :
    coefficients (g * h).log β = coefficients g.log β + coefficients h.log β :=
  coefficients_mul_add F (bracket_mem_of_vanish hg hh hk) β hβ

theorem vanish_mul {a : ℕ} {g h : AMap F} (hg : Vanish a g) (hh : Vanish a h) :
    Vanish a (g * h) := by
  intro β hβ
  rw [coefficients_mul_add' (a := a) (b := a) hg hh (by omega) β hβ, hg β hβ, hh β hβ, add_zero]

/-- the quotient map of the group of adapted maps modulo the vanishing ideal -/
noncomputable abbrev piHom (j : ℕ) : AMap F →*
    NilpotentLieBCHGroup (AlgL F ⧸ vanishIdeal F j) s
      (lie_quotient_lowerCentralSeries_eq_bot
        (F.realification.adaptedPolynomialFiltration (fun _ : Var => 1)).lowerCentralSeries_eq_bot
        (vanishIdeal F j)) :=
  NilpotentLieBCHGroup.quotientHom (vanishIdeal F j)

theorem piHom_eq_one_iff {j : ℕ} {g : AMap F} : piHom j g = 1 ↔ Vanish j g := by
  rw [vanish_iff_mem, ← lieQuotientMap_eq_zero]
  constructor
  · intro h; exact congrArg NilpotentLieBCHGroup.coord h
  · intro h; exact NilpotentLieBCHGroup.ext h

theorem piHom_eq_iff {j : ℕ} {g g' : AMap F} : piHom j g = piHom j g' ↔ AMap.AgreeUpTo j g g' := by
  constructor
  · intro h
    have h2 : (piHom j g).coord = (piHom j g').coord := congrArg NilpotentLieBCHGroup.coord h
    simp only [NilpotentLieBCHGroup.quotientHom_coord] at h2
    have h3 : lieQuotientMap (vanishIdeal F j) (g.coord - g'.coord) = 0 := by
      rw [map_sub, h2, sub_self]
    have h4 := (lieQuotientMap_eq_zero _ _).mp h3
    intro β hβ
    have := h4 β hβ
    change coefficients (g.log - g'.log) β = 0 at this
    rw [map_sub, Finsupp.sub_apply] at this
    exact sub_eq_zero.mp this
  · intro h
    apply NilpotentLieBCHGroup.ext
    simp only [NilpotentLieBCHGroup.quotientHom_coord]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (lieQuotientMap_eq_zero _ _).mpr
    intro β hβ
    change coefficients (g.log - g'.log) β = 0
    rw [map_sub, Finsupp.sub_apply, h β hβ, sub_self]

theorem commute_piHom {j : ℕ} {g h : AMap F} (hgh : ⁅g.coord, h.coord⁆ ∈ vanishIdeal F j) :
    Commute (piHom j g) (piHom j h) := by
  apply NilpotentLieBCHGroup.commute_of_lie_eq_zero
  simp only [NilpotentLieBCHGroup.quotientHom_coord]
  rw [← LieHom.map_lie]
  exact (lieQuotientMap_eq_zero _ _).mpr hgh


theorem agree_vanish_inv_mul {j : ℕ} {g g' : AMap F} (h : AMap.AgreeUpTo j g g') :
    Vanish j (g⁻¹ * g') := by
  rw [← piHom_eq_one_iff, map_mul, map_inv, inv_mul_eq_one]
  exact piHom_eq_iff.mpr h

theorem group_assemble {Q : Type*} [Group Q] {e d su sd e' d' G Δ E : Q} (h1 : e' = e * su)
    (h2 : d' = d * sd) (hcom : Commute su d) (hΔ : Δ = su * sd) (hG : G = e * d)
    (hE : G * Δ = E) : e' * d' = E := by
  rw [← hE, hΔ, hG, h1, h2]
  calc e * su * (d * sd) = e * (su * d) * sd := by simp only [mul_assoc]
    _ = e * (d * su) * sd := by rw [hcom.eq]
    _ = e * d * (su * sd) := by simp only [mul_assoc]

theorem pi_delta {j : ℕ} {G E su sd : AMap F} (hG0 : Vanish 0 G)
    (hG : AMap.AgreeUpTo j G E) (hu : Vanish j su) (hv : Vanish j sd)
    (hc : ∀ β, deg β = j + 1 → coefficients su.log β + coefficients sd.log β =
        coefficients E.log β - coefficients G.log β) :
    piHom (F := F) (j + 1) (G⁻¹ * E) = piHom (F := F) (j + 1) (su * sd) := by
  have hΔv : Vanish j (G⁻¹ * E) := agree_vanish_inv_mul hG
  have hE : G * (G⁻¹ * E) = E := mul_inv_cancel_left G E
  have hEco : ∀ β, deg β ≤ j + 1 →
      coefficients E.log β = coefficients G.log β + coefficients (G⁻¹ * E).log β := by
    intro β hβ
    rw [← coefficients_mul_add' (k := j + 1) hG0 hΔv (by omega) β hβ, hE]
  have hsusd : ∀ β, deg β ≤ j + 1 →
      coefficients (su * sd).log β = coefficients su.log β + coefficients sd.log β :=
    fun β hβ => coefficients_mul_add' (k := j + 1) hu hv (by omega) β hβ
  rw [piHom_eq_iff]
  intro β hβ
  rw [hsusd β hβ]
  rcases Nat.lt_or_ge j (deg β) with h1 | h1
  · have h2 : deg β = j + 1 := by omega
    rw [hc β h2, hEco β hβ]
    abel
  · rw [hΔv β h1, hu β h1, hv β h1, add_zero]

theorem pi_add_mul {j : ℕ} {e su e' : AMap F} (he : Vanish 0 e) (hu : Vanish j su)
    (he' : ∀ β, deg β ≤ j + 1 → coefficients e'.log β = coefficients e.log β + coefficients su.log β) :
    piHom (F := F) (j + 1) e' = piHom (F := F) (j + 1) e * piHom (F := F) (j + 1) su := by
  rw [← map_mul]
  rw [piHom_eq_iff]
  intro β hβ
  rw [he' β hβ, coefficients_mul_add' (k := j + 1) he hu (by omega) β hβ]

theorem pi_add_mul' {j : ℕ} {d sd d' : AMap F} (hd : Vanish 0 d) (hv : Vanish j sd)
    (hd' : ∀ β, deg β ≤ j + 1 → coefficients d'.log β = coefficients d.log β + coefficients sd.log β) :
    piHom (F := F) (j + 1) d' = piHom (F := F) (j + 1) d * piHom (F := F) (j + 1) sd :=
  pi_add_mul hd hv hd'

/-- one step of the degree recursion: correcting the degree `j+1` coefficients. -/
theorem step_agree {j : ℕ} {e d su sd e' d' E : AMap F}
    (he : Vanish 0 e) (hd : Vanish 0 d) (hu : Vanish j su) (hv : Vanish j sd)
    (hG : AMap.AgreeUpTo j (e * d) E)
    (hc : ∀ β, deg β = j + 1 → coefficients su.log β + coefficients sd.log β =
        coefficients E.log β - coefficients (e * d).log β)
    (he' : ∀ β, deg β ≤ j + 1 → coefficients e'.log β = coefficients e.log β + coefficients su.log β)
    (hd' : ∀ β, deg β ≤ j + 1 → coefficients d'.log β = coefficients d.log β + coefficients sd.log β) :
    AMap.AgreeUpTo (j + 1) (e' * d') E := by
  have hcom : Commute (piHom (F := F) (j + 1) su) (piHom (F := F) (j + 1) d) :=
    commute_piHom (bracket_mem_of_vanish hu hd (by omega))
  have key : piHom (F := F) (j + 1) (e' * d') = piHom (F := F) (j + 1) E := by
    rw [map_mul]
    exact group_assemble (pi_add_mul he hu he') (pi_add_mul' hd hv hd') hcom
      ((pi_delta (vanish_mul he hd) hG hu hv hc).trans (map_mul _ _ _)) (map_mul _ _ _)
      (by rw [← map_mul, mul_inv_cancel_left])
  exact piHom_eq_iff.mp key

end

theorem coefficients_log_ext {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
    {g g' : AMap F} (h : ∀ α, coefficients g.log α = coefficients g'.log α) : g = g' := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  exact coefficients.injective (Finsupp.ext h)

theorem eq_of_agree {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}
    {g g' : AMap F} (h : AMap.AgreeUpTo s g g') : g = g' := by
  apply coefficients_log_ext
  intro α
  by_cases hα : deg α ≤ s
  · exact h α hα
  · rw [ClosureAux.coefficients_log_eq_zero g α (not_le.mp hα),
      ClosureAux.coefficients_log_eq_zero g' α (not_le.mp hα)]

end TauAux

end MultilinearJumps.Nilseq

end
