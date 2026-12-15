module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Equalizer
public import MultipleRecurrence.Nilseq.TauQuant
public import MultipleRecurrence.Nilseq.Quot
public import OAI.Combinatorics.Progressions.Nilpotent.BCHConjugationLinear

/-!
# Property N4 layer: characterizations of `Π` and `pullbackPi`

The ten statements: `PiRel_unique`, `PiRel_exists`, `PiMap_rel`, `PiMap_coefficient`,
`PiMap_normalized`, `inExp_pullbackPi`, `PiMap_mul`, `PiMap_surjective`, `PiMap_dil`,
`PiMap_timeFree`.

Base change `ℚ → ℝ` is exact (`ℝ` is flat over `ℚ`), which gives injectivity of `inclR` and the
compatibility of `Submodule.baseChange` with `map`, `comap` and `⊓`.  On `exp V` the coefficients of
`log g` lift uniquely to `ℝ ⊗ H₁` (via a `ℚ`-linear retraction `retrR` of `H₁ ↪ L`), so that
`PiRel g ḡ` says `log ḡ = ρ_red (preimage of log g)`; multiplicativity follows from naturality of
`lieBCH` with respect to the Lie maps `ρ_inc, ρ_red` on polynomial Lie algebras.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W62C
section BC
variable {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

theorem baseChange_ker (g : M →ₗ[ℚ] N) :
    (LinearMap.ker g).baseChange ℝ = LinearMap.ker (g.baseChange ℝ) :=
  (Module.Flat.ker_lTensor_eq (R := ℚ) ℝ ℝ g).symm

theorem baseChange_eq_ker_mkQ (P : Submodule ℚ N) :
    P.baseChange ℝ = LinearMap.ker (P.mkQ.baseChange ℝ) := by
  rw [← baseChange_ker, Submodule.ker_mkQ]

theorem baseChange_comap (f : M →ₗ[ℚ] N) (P : Submodule ℚ N) :
    (P.comap f).baseChange ℝ = (P.baseChange ℝ).comap (f.baseChange ℝ) := by
  have h1 : P.comap f = LinearMap.ker (P.mkQ ∘ₗ f) := by
    ext x; simp [Submodule.mem_comap]
  rw [h1, baseChange_ker, baseChange_eq_ker_mkQ, LinearMap.baseChange_comp]
  ext x
  simp

theorem baseChange_map (f : M →ₗ[ℚ] N) (P : Submodule ℚ M) :
    (P.map f).baseChange ℝ = (P.baseChange ℝ).map (f.baseChange ℝ) := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] x, ⟨x, hx, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, by simp⟩

theorem baseChange_inf_le (p q : Submodule ℚ M) :
    p.baseChange ℝ ⊓ q.baseChange ℝ ≤ (p ⊓ q).baseChange ℝ := by
  rintro x ⟨hp, hq⟩
  have hpq : p ⊓ q = (q.comap p.subtype).map p.subtype := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx', rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
  rw [hpq, baseChange_map, baseChange_comap]
  obtain ⟨y, rfl⟩ := hp
  exact ⟨y, hq, rfl⟩

end BC


section PiChar
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem inclR_injective : Function.Injective (inclR F W) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (R := ℚ) (M := ℝ)
    (H1 F W).incl.toLinearMap Subtype.val_injective
  exact h

theorem redR_zero : redR F W 0 = 0 := map_zero _

/-- the preimage layer in `ℝ ⊗ H₁` -/
noncomputable def layerR (j : ℕ) : Submodule ℝ (ℝ ⊗[ℚ] H1 F W) := ((FH F W).layer j).baseChange ℝ

theorem Vsub_U_eq {α : MultiIndex} (hα : α ≠ 0) :
    (Vsub F W).U α = ((FH F W).layer (deg α)).map (H1 F W).incl.toLinearMap := by
  have hd : 1 ≤ deg α := by
    rcases Nat.eq_zero_or_pos (deg α) with h | h
    · exact absurd (TauAux.deg_eq_zero_iff α |>.mp h) hα
    · exact h
  change (if α = 0 then ⊥ else F.gradedRefiltrationLayer W (deg α)) = _
  simp only [hα, ite_false]
  ext x
  constructor
  · intro hx
    have hx1 : x ∈ F.gradedRefiltrationLayer W 1 :=
      F.gradedRefiltrationLayer_antitone W hd hx
    exact ⟨⟨x, hx1⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy


/-- the real span of the `α`-component of `exp V` lifts to `ℝ ⊗ H₁` -/
theorem exists_preimage {α : MultiIndex} {c : ℝ ⊗[ℚ] L} (hc : c ∈ (Vsub F W).real α) :
    ∃ x ∈ layerR F W (deg α), inclR F W x = c := by
  by_cases hα : α = 0
  · subst hα
    have : (Vsub F W).U 0 = ⊥ := (Vsub F W).zero_eq
    have hc' : c ∈ (⊥ : Submodule ℚ L).baseChange ℝ := by
      have := hc; unfold MGSub.real at this; rwa [(Vsub F W).zero_eq] at this
    rw [Submodule.baseChange_bot, Submodule.mem_bot] at hc'
    exact ⟨0, Submodule.zero_mem _, by rw [hc']; exact map_zero _⟩
  · have hc' := hc
    unfold MGSub.real at hc'
    rw [Vsub_U_eq F W hα, baseChange_map] at hc'
    obtain ⟨x, hx, hxc⟩ := hc'
    exact ⟨x, hx, hxc⟩

theorem inclR_layerR_le {j : ℕ} {x : ℝ ⊗[ℚ] H1 F W} (hx : x ∈ layerR F W j) :
    inclR F W x ∈ (F.realLayer j).toSubmodule := by
  have h1 : inclR F W x ∈ (((FH F W).layer j).map (H1 F W).incl.toLinearMap).baseChange ℝ := by
    rw [baseChange_map]; exact ⟨x, hx, rfl⟩
  refine Submodule.baseChange_mono ℝ ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  exact F.gradedRefiltrationLayer_le W j hy

theorem redR_layerR_mem {j : ℕ} {x : ℝ ⊗[ℚ] H1 F W} (hx : x ∈ layerR F W j) :
    redR F W x ∈ ((FHq F W).realLayer j).toSubmodule := by
  have h1 : redR F W x ∈ (((FH F W).layer j).map (redQ F W)).baseChange ℝ := by
    rw [baseChange_map]; exact ⟨x, hx, rfl⟩
  exact h1

theorem exists_lift_quot {j : ℕ} {c : ℝ ⊗[ℚ] Hq F W} (hc : c ∈ ((FHq F W).realLayer j).toSubmodule) :
    ∃ x ∈ layerR F W j, redR F W x = c := by
  have h1 : c ∈ (((FH F W).layer j).map (redQ F W)).baseChange ℝ := hc
  rw [baseChange_map] at h1
  exact h1


theorem AMap_ext_log {G : Type*} [LieRing G] [LieAlgebra ℚ G] {n : ℕ} {E : NilpotentLieFiltration G n}
    {g h : AMap E} (hgh : ∀ α, coefficients g.log α = coefficients h.log α) : g = h := by
  have : g.log = h.log := coefficients.injective (Finsupp.ext hgh)
  exact NilpotentLieBCHGroup.ext (Subtype.ext this)

theorem PiRel_unique' {g : AMap F} {gb gb' : AMap (FHq F W)} (h : PiRel F W g gb)
    (h' : PiRel F W g gb') : gb = gb' := by
  apply AMap_ext_log
  intro α
  obtain ⟨x, hx1, hx2⟩ := h α
  obtain ⟨x', hx1', hx2'⟩ := h' α
  have : x = x' := inclR_injective F W (hx1.trans hx1'.symm)
  rw [hx2, hx2', this]

/-- a `ℚ`-linear retraction of `H₁ ↪ L` -/
noncomputable def retrQ : L →ₗ[ℚ] H1 F W :=
  (LinearMap.exists_leftInverse_of_injective (H1 F W).incl.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).choose

theorem retrQ_incl (x : H1 F W) : retrQ F W ((H1 F W).incl.toLinearMap x) = x :=
  DFunLike.congr_fun (LinearMap.exists_leftInverse_of_injective (H1 F W).incl.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).choose_spec x

/-- the real retraction `ℝ ⊗ L → ℝ ⊗ H₁` -/
noncomputable def retrR : ℝ ⊗[ℚ] L →ₗ[ℝ] ℝ ⊗[ℚ] H1 F W := (retrQ F W).baseChange ℝ

theorem retrR_inclR (x : ℝ ⊗[ℚ] H1 F W) : retrR F W (inclR F W x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    simpa [retrR, inclR] using congrArg (fun z => a ⊗ₜ[ℚ] z) (retrQ_incl F W y)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem inclR_retrR {α : MultiIndex} {c : ℝ ⊗[ℚ] L} (hc : c ∈ (Vsub F W).real α) :
    inclR F W (retrR F W c) = c := by
  obtain ⟨x, -, rfl⟩ := exists_preimage F W hc
  rw [retrR_inclR]

theorem retrR_mem_layerR {α : MultiIndex} {c : ℝ ⊗[ℚ] L} (hc : c ∈ (Vsub F W).real α) :
    retrR F W c ∈ layerR F W (deg α) := by
  obtain ⟨x, hx, rfl⟩ := exists_preimage F W hc
  rw [retrR_inclR]; exact hx

theorem piRel_iff {g : AMap F} (hg : g.InExp (Vsub F W)) {gb : AMap (FHq F W)} :
    PiRel F W g gb ↔ ∀ α, coefficients gb.log α = redR F W (retrR F W (coefficients g.log α)) := by
  constructor
  · intro h α
    obtain ⟨x, hx1, hx2⟩ := h α
    rw [hx2, ← hx1, retrR_inclR]
  · intro h α
    exact ⟨retrR F W (coefficients g.log α), inclR_retrR F W (hg α), h α⟩


theorem PiRel_exists' (g : AMap F) (hg : g.InExp (Vsub F W)) : ∃ gb, PiRel F W g gb := by
  let f : ℝ ⊗[ℚ] L →ₗ[ℚ] ℝ ⊗[ℚ] Hq F W := ((redR F W).comp (retrR F W)).restrictScalars ℚ
  have hP : VectorPolynomial.map f g.log ∈
      (FHq F W).realification.adaptedLieSubalgebra (fun _ : Var => 1) := by
    refine (mem_adapted_iff (F := FHq F W) _).mpr ?_
    intro α
    rw [coefficients_map]
    exact redR_layerR_mem F W (retrR_mem_layerR F W (hg α))
  refine ⟨⟨⟨VectorPolynomial.map f g.log, hP⟩⟩, ?_⟩
  rw [piRel_iff F W hg]
  intro α
  exact coefficients_map f g.log α


theorem inExp_of_dil (A : Var → ℝ) {g : AMap F} {U : MGSub F} (hg : g.InExp U) : (g.dil A).InExp U := by
  intro α
  change coefficients (dilPoly A g.log) α ∈ U.real α
  rw [coefficients_dilPoly]
  exact Submodule.smul_mem _ _ (hg α)

theorem inExp_of_timeFree {g : AMap F} {U : MGSub F} (hg : g.InExp U) : g.timeFree.InExp U := by
  intro α
  change coefficients (timeFreePoly g.log) α ∈ U.real α
  rw [coefficients_timeFreePoly]
  split_ifs
  · exact hg α
  · exact Submodule.zero_mem _


section Lie
variable {V M : Type*} [LieRing V] [LieAlgebra ℚ V] [LieRing M] [LieAlgebra ℚ M]

noncomputable def mapLie (φ : V →ₗ⁅ℚ⁆ M) : VectorPolynomial Var ℚ V →ₗ⁅ℚ⁆ VectorPolynomial Var ℚ M where
  toLinearMap := VectorPolynomial.map φ.toLinearMap
  map_lie' {p q} := by
    change VectorPolynomial.map φ.toLinearMap ⁅p, q⁆ =
      ⁅VectorPolynomial.map φ.toLinearMap p, VectorPolynomial.map φ.toLinearMap q⁆
    induction p using TensorProduct.inductionOn with
    | tmul a v =>
      induction q using TensorProduct.inductionOn with
      | tmul b w =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul]
        change (a * b) ⊗ₜ[ℚ] φ ⁅v, w⁆ = _
        rw [φ.map_lie]; rfl
      | add p q hp hq => rw [LieRing.lie_add, map_add, hp, hq, map_add, LieRing.lie_add]
    | add p q hp hq => rw [LieRing.add_lie, map_add, hp, hq, map_add, LieRing.add_lie]

theorem mapLie_apply (φ : V →ₗ⁅ℚ⁆ M) (p : VectorPolynomial Var ℚ V) :
    mapLie φ p = VectorPolynomial.map φ.toLinearMap p := rfl
end Lie

section LieQ
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

noncomputable def rhoInc : (ℝ ⊗[ℚ] H1 F W) →ₗ⁅ℚ⁆ (ℝ ⊗[ℚ] L) where
  toLinearMap := (inclR F W).restrictScalars ℚ
  map_lie' {x y} := (realificationLieHom (H1 F W).incl).map_lie x y

noncomputable def rhoRed : (ℝ ⊗[ℚ] H1 F W) →ₗ⁅ℚ⁆ (ℝ ⊗[ℚ] Hq F W) where
  toLinearMap := (redR F W).restrictScalars ℚ
  map_lie' {x y} := (realificationLieHom (lieQuotientMap ((FH F W).layerIdeal (s + 1)))).map_lie x y

theorem log_mul {G : Type*} [LieRing G] [LieAlgebra ℚ G] {n : ℕ} {E : NilpotentLieFiltration G n}
    (g h : AMap E) : (g * h).log = lieBCH n g.log h.log :=
  map_lieBCH (E.realification.adaptedLieSubalgebra (fun _ : Var => 1)).incl n g.coord h.coord

theorem lift_exists (gbar : AMap (FHq F W)) (hn : gbar.Normalized) :
    ∃ g : AMap F, g.InExp (Vsub F W) ∧ PiRel F W g gbar := by
  have hlift : ∀ α, ∃ x, x ∈ layerR F W (deg α) ∧ redR F W x = coefficients gbar.log α := by
    intro α
    have h := (mem_adapted_iff (F := FHq F W) _).mp gbar.coord.property α
    exact exists_lift_quot F W h
  choose ℓ hℓ1 hℓ2 using hlift
  classical
  let Qc : MultiIndex →₀ ℝ ⊗[ℚ] H1 F W := Finsupp.onFinset (coefficients gbar.log).support
    (fun α => if coefficients gbar.log α = 0 then 0 else ℓ α) (by
      intro α hα
      rw [Finsupp.mem_support_iff]
      intro h
      apply hα
      simp [h])
  have hQc : ∀ α, Qc α = if coefficients gbar.log α = 0 then 0 else ℓ α := fun α => rfl
  have hQ1 : ∀ α, Qc α ∈ layerR F W (deg α) := by
    intro α; rw [hQc]; split_ifs
    · exact Submodule.zero_mem _
    · exact hℓ1 α
  have hQ2 : ∀ α, redR F W (Qc α) = coefficients gbar.log α := by
    intro α; rw [hQc]; split_ifs with h
    · rw [map_zero, h]
    · exact hℓ2 α
  have hQ0 : Qc 0 = 0 := by
    have hn' : coefficients gbar.log 0 = 0 := hn
    rw [hQc]; simp [hn']
  let Q : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] H1 F W) := coefficients.symm Qc
  have hQ : ∀ α, coefficients Q α = Qc α := fun α => by
    change coefficients (coefficients.symm Qc) α = _
    rw [LinearEquiv.apply_symm_apply]
  have hP : VectorPolynomial.map ((inclR F W).restrictScalars ℚ) Q ∈
      F.realification.adaptedLieSubalgebra (fun _ : Var => 1) := by
    refine (mem_adapted_iff (F := F) _).mpr ?_
    intro α
    rw [coefficients_map, hQ]
    exact inclR_layerR_le F W (hQ1 α)
  refine ⟨⟨⟨VectorPolynomial.map ((inclR F W).restrictScalars ℚ) Q, hP⟩⟩, ?_, ?_⟩
  · intro α
    change coefficients (VectorPolynomial.map ((inclR F W).restrictScalars ℚ) Q) α ∈ _
    rw [coefficients_map, hQ]
    by_cases hα : α = 0
    · subst hα; rw [hQ0, map_zero]; exact Submodule.zero_mem _
    · have h1 : inclR F W (Qc α) ∈ (((FH F W).layer (deg α)).map (H1 F W).incl.toLinearMap).baseChange ℝ := by
        rw [baseChange_map]; exact ⟨_, hQ1 α, rfl⟩
      rw [← Vsub_U_eq F W hα] at h1
      exact h1
  · intro α
    refine ⟨Qc α, ?_, (hQ2 α).symm⟩
    change _ = coefficients (VectorPolynomial.map ((inclR F W).restrictScalars ℚ) Q) α
    rw [coefficients_map, hQ]; rfl

end LieQ

end PiChar
end W62C

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

/-- `PiRel` determines `ḡ` (`inclR` is injective: `ℝ` is flat over `ℚ`). -/
theorem PiRel_unique {g : AMap F} {gb gb' : AMap (FHq F W)} (h : PiRel F W g gb) (h' : PiRel F W g gb') :
    gb = gb' := W62C.PiRel_unique' F W h h'

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

/-- existence on `exp V`: the coefficients of `log g` lie in `ℝ ⊗ 𝔥_{|α|} ⊆ ℝ ⊗ H₁`, and their reductions
lie in the layers of the projected filtration. -/
theorem PiRel_exists (g : AMap F) (hg : g.InExp (Vsub F W)) : ∃ gb, PiRel F W g gb :=
  W62C.PiRel_exists' F W g hg

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem PiMap_rel (g : AMap F) (hg : g.InExp (Vsub F W)) : PiRel F W g (PiMap F W g) := by
  have h := PiRel_exists F W g hg
  unfold PiMap
  split_ifs
  exact h.choose_spec

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

/-- the characterizing property of `Π`: on `exp V`, `Π(g)_α = (g_α mod 𝔥_s)`. -/
theorem PiMap_coefficient (g : AMap F) (hg : g.InExp (Vsub F W)) (α : MultiIndex) :
    ∃ x : ℝ ⊗[ℚ] H1 F W, inclR F W x = coefficients g.log α ∧
      coefficients (PiMap F W g).log α = redR F W x := PiMap_rel F W g hg α

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

/-- `Π` takes normalized maps of `exp V` to normalized maps -/
theorem PiMap_normalized (g : AMap F) (hg : g.InExp (Vsub F W)) (hn : g.Normalized) :
    (PiMap F W g).Normalized := by
  obtain ⟨x, h1, h2⟩ := PiMap_rel F W g hg 0
  have h0 : inclR F W x = inclR F W 0 := by rw [h1]; exact hn.trans (map_zero _).symm
  have hx : x = 0 := W62C.inclR_injective F W h0
  change coefficients (PiMap F W g).log 0 = 0
  rw [h2, hx, map_zero]

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

/-- characterization of the pull-back: `exp U = {g ∈ exp V : Π g ∈ exp Ū}`. -/
theorem inExp_pullbackPi (Ubar : MGSub (FHq F W)) (g : AMap F) :
    g.InExp (MGSub.pullbackPi F W Ubar) ↔ g.InExp (Vsub F W) ∧ (PiMap F W g).InExp Ubar := by
  have hmap : ∀ α, (((Ubar.U α).comap (redQ F W)).map (H1 F W).incl.toLinearMap).baseChange ℝ =
      (((Ubar.U α).baseChange ℝ).comap (redR F W)).map (inclR F W) := by
    intro α
    rw [W62C.baseChange_map, W62C.baseChange_comap]; rfl
  constructor
  · intro h
    have hV : g.InExp (Vsub F W) := fun α =>
      Submodule.baseChange_mono ℝ (inf_le_left : (MGSub.pullbackPi F W Ubar).U α ≤ (Vsub F W).U α) (h α)
    refine ⟨hV, fun α => ?_⟩
    obtain ⟨x, hx1, hx2⟩ := PiMap_rel F W g hV α
    have h1 : coefficients g.log α ∈
        (((Ubar.U α).comap (redQ F W)).map (H1 F W).incl.toLinearMap).baseChange ℝ :=
      Submodule.baseChange_mono ℝ
        (inf_le_right : (MGSub.pullbackPi F W Ubar).U α ≤ _) (h α)
    rw [hmap] at h1
    obtain ⟨y, hy, hyc⟩ := h1
    have : y = x := W62C.inclR_injective F W (hyc.trans hx1.symm)
    subst this
    change coefficients (PiMap F W g).log α ∈ (Ubar.U α).baseChange ℝ
    rw [hx2]
    exact hy
  · rintro ⟨hV, hP⟩ α
    obtain ⟨x, hx1, hx2⟩ := PiMap_rel F W g hV α
    have hx : x ∈ ((Ubar.U α).baseChange ℝ).comap (redR F W) := by
      change redR F W x ∈ (Ubar.U α).baseChange ℝ
      rw [← hx2]; exact hP α
    have h1 : coefficients g.log α ∈
        (((Ubar.U α).comap (redQ F W)).map (H1 F W).incl.toLinearMap).baseChange ℝ := by
      rw [hmap]; exact ⟨x, hx, hx1⟩
    exact W62C.baseChange_inf_le _ _ ⟨hV α, h1⟩

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

/-- `Π` is multigraded: `Π(g)_α = (g_α mod 𝔥_s)`; hence on `exp V` it commutes with `𝒟_A` and `timeFree`. -/
theorem PiMap_dil (A : Var → ℝ) (g : AMap F) (hg : g.InExp (Vsub F W)) :
    PiMap F W (g.dil A) = (PiMap F W g).dil A := by
  refine PiRel_unique F W (PiMap_rel F W _ (W62C.inExp_of_dil F A hg)) ?_
  intro α
  obtain ⟨x, hx1, hx2⟩ := PiMap_rel F W g hg α
  refine ⟨monomialScale A α • x, ?_, ?_⟩
  · change _ = coefficients (dilPoly A g.log) α
    rw [coefficients_dilPoly, map_smul, hx1]
  · change coefficients (dilPoly A (PiMap F W g).log) α = _
    rw [coefficients_dilPoly, hx2, map_smul]

theorem PiMap_timeFree (g : AMap F) (hg : g.InExp (Vsub F W)) :
    PiMap F W g.timeFree = (PiMap F W g).timeFree := by
  refine PiRel_unique F W (PiMap_rel F W _ (W62C.inExp_of_timeFree F hg)) ?_
  intro α
  obtain ⟨x, hx1, hx2⟩ := PiMap_rel F W g hg α
  by_cases h : α 1 = 0 ∧ α 2 = 0
  · refine ⟨x, ?_, ?_⟩
    · change _ = coefficients (timeFreePoly g.log) α
      simp only [coefficients_timeFreePoly, h, and_self, ite_true]; exact hx1
    · change coefficients (timeFreePoly (PiMap F W g).log) α = _
      simp only [coefficients_timeFreePoly, h, and_self, ite_true]; exact hx2
  · refine ⟨0, ?_, ?_⟩
    · change _ = coefficients (timeFreePoly g.log) α
      simp only [coefficients_timeFreePoly, h, ite_false, map_zero]
    · change coefficients (timeFreePoly (PiMap F W g).log) α = _
      simp only [coefficients_timeFreePoly, h, ite_false, map_zero]

end

namespace W62C
section PreP
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

noncomputable def preP (g : AMap F) : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] H1 F W) :=
  VectorPolynomial.map ((retrR F W).restrictScalars ℚ) g.log

theorem log_eq_preP {g : AMap F} (hg : g.InExp (Vsub F W)) :
    g.log = mapLie (rhoInc F W) (preP F W g) := by
  apply coefficients.injective
  refine Finsupp.ext fun α => ?_
  change _ = coefficients (VectorPolynomial.map ((inclR F W).restrictScalars ℚ) (preP F W g)) α
  rw [coefficients_map]
  change _ = inclR F W (coefficients (VectorPolynomial.map ((retrR F W).restrictScalars ℚ) g.log) α)
  rw [coefficients_map]
  exact (inclR_retrR F W (hg α)).symm

theorem logPi_eq_preP {g : AMap F} (hg : g.InExp (Vsub F W)) :
    (PiMap F W g).log = mapLie (rhoRed F W) (preP F W g) := by
  apply coefficients.injective
  refine Finsupp.ext fun α => ?_
  have h := (piRel_iff F W hg).mp (PiMap_rel F W g hg) α
  change _ = coefficients (VectorPolynomial.map ((redR F W).restrictScalars ℚ) (preP F W g)) α
  rw [coefficients_map]
  change _ = redR F W (coefficients (VectorPolynomial.map ((retrR F W).restrictScalars ℚ) g.log) α)
  rw [coefficients_map]
  exact h

theorem coeff_inc (P : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] H1 F W)) (α : MultiIndex) :
    coefficients (mapLie (rhoInc F W) P) α = inclR F W (coefficients P α) :=
  coefficients_map ((inclR F W).restrictScalars ℚ) P α

theorem coeff_red (P : VectorPolynomial Var ℚ (ℝ ⊗[ℚ] H1 F W)) (α : MultiIndex) :
    coefficients (mapLie (rhoRed F W) P) α = redR F W (coefficients P α) :=
  coefficients_map ((redR F W).restrictScalars ℚ) P α

end PreP
end W62C

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem PiMap_mul (g h : AMap F) (hg : g.InExp (Vsub F W)) (hh : h.InExp (Vsub F W)) :
    PiMap F W (g * h) = PiMap F W g * PiMap F W h := by
  have hs : LieModule.lowerCentralSeries ℚ (VectorPolynomial Var ℚ (ℝ ⊗[ℚ] H1 F W))
      (VectorPolynomial Var ℚ (ℝ ⊗[ℚ] H1 F W)) (s + 1) = ⊥ :=
    VectorPolynomial.lowerCentralSeries_eq_bot (realification_lowerCentralSeries_eq_bot
      (FH F W).lowerCentralSeries_eq_bot)
  have ht : LieModule.lowerCentralSeries ℚ (VectorPolynomial Var ℚ (ℝ ⊗[ℚ] Hq F W))
      (VectorPolynomial Var ℚ (ℝ ⊗[ℚ] Hq F W)) s = ⊥ :=
    VectorPolynomial.lowerCentralSeries_eq_bot (realification_lowerCentralSeries_eq_bot
      (FHq F W).lowerCentralSeries_eq_bot)
  have key1 : (g * h).log = W62C.mapLie (W62C.rhoInc F W)
      (lieBCH (s + 1) (W62C.preP F W g) (W62C.preP F W h)) := by
    rw [W62C.log_mul, W62C.log_eq_preP F W hg, W62C.log_eq_preP F W hh, map_lieBCH]
  have key2 : (PiMap F W g * PiMap F W h).log = W62C.mapLie (W62C.rhoRed F W)
      (lieBCH (s + 1) (W62C.preP F W g) (W62C.preP F W h)) := by
    rw [W62C.log_mul, W62C.logPi_eq_preP F W hg, W62C.logPi_eq_preP F W hh]
    exact (map_lieBCH_of_nilpotent_steps (W62C.mapLie (W62C.rhoRed F W)) hs ht _ _).symm
  refine PiRel_unique F W (PiMap_rel F W _ (TauAux.inExp_mul (Vsub F W) hg hh)) ?_
  intro α
  refine ⟨coefficients (lieBCH (s + 1) (W62C.preP F W g) (W62C.preP F W h)) α, ?_, ?_⟩
  · rw [key1, W62C.coeff_inc]
  · rw [key2, W62C.coeff_red]

/-- `Π` is surjective onto the normalized elements of `𝒜̄` on `exp V` (`exp V` consists of
normalized maps, `V₀ = 0`). -/
theorem PiMap_surjective (gbar : AMap (FHq F W)) (hn : gbar.Normalized) :
    ∃ g : AMap F, g.InExp (Vsub F W) ∧ PiMap F W g = gbar := by
  obtain ⟨g, hg, hrel⟩ := W62C.lift_exists F W gbar hn
  exact ⟨g, hg, PiRel_unique F W (PiMap_rel F W g hg) hrel⟩

end
end MultilinearJumps.Nilseq

end
