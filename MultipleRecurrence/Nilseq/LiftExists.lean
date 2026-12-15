module

public import MultipleRecurrence.Nilseq.LiftSection

/-! # Property N4 layer: existence of a controlled lift

`exists_piControlled`: for the adapted basis `b'` of `H₁` of controlled heights (conclusion of
`motion_periodic_lattice`) and the quotient basis `bbar` of `H₁/𝔥_s` made of the images of the
`b' i` of weight `≤ s` (the basis of `topQuotientModel`), `PiControlled F W b bbar t'` holds with
`t' = (t + C)^C`.  The lift is the coefficientwise rational section `σ (bbar k) = b' (e k)`; the
coefficient bound for `Π` uses a rational left inverse of the coordinate matrix of `b'` in `b`
of controlled height (`CompatAux.exists_defining`).
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq
namespace W66D

section Coord
variable {L ι ιb : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype ιb] {s : ℕ}
  {F : NilpotentLieFiltration L (s + 1)} {W : LieSubalgebra ℚ F.AssociatedGraded}
  {b : Module.Basis ι ℚ L} {bbar : Module.Basis ιb ℚ (Hq F W)} {d₁ : ℕ}
  {b' : Module.Basis (Fin d₁) ℚ (H1 F W)} {w' : Fin d₁ → ℕ} {e : ιb → Fin d₁}

/-- real section `ℝ ⊗ Hq → ℝ ⊗ H₁` -/
noncomputable def secR (b' : Module.Basis (Fin d₁) ℚ (H1 F W)) (bbar : Module.Basis ιb ℚ (Hq F W))
    (e : ιb → Fin d₁) : ℝ ⊗[ℚ] Hq F W →ₗ[ℝ] ℝ ⊗[ℚ] H1 F W :=
  (sect b' bbar e).baseChange ℝ

theorem repr_incl_rat (b : Module.Basis ι ℚ L) (y : H1 F W) (i : ι) :
    b.repr (y : L) i = ∑ k, b'.repr y k * b.repr ((b' k : H1 F W) : L) i := by
  have h1 : ((y : H1 F W) : L) = ∑ k, b'.repr y k • ((b' k : H1 F W) : L) := by
    have e1 : (H1 F W).incl.toLinearMap y =
        (H1 F W).incl.toLinearMap (∑ k, b'.repr y k • b' k) := by rw [b'.sum_repr]
    rw [map_sum] at e1
    simp only [map_smul] at e1
    exact e1
  rw [h1]
  simp [map_sum, Finsupp.finsetSum_apply]

theorem repr_sect_rat (b : Module.Basis ι ℚ L) (y : Hq F W) (i : ι) :
    b.repr ((sect b' bbar e y : H1 F W) : L) i =
      ∑ k, bbar.repr y k * b.repr ((b' (e k) : H1 F W) : L) i := by
  have h1 : ((sect b' bbar e y : H1 F W) : L) = ∑ k, bbar.repr y k • ((b' (e k) : H1 F W) : L) := by
    have e1 : (H1 F W).incl.toLinearMap (sect b' bbar e y) =
        (H1 F W).incl.toLinearMap (sect b' bbar e (∑ k, bbar.repr y k • bbar k)) := by
      rw [bbar.sum_repr]
    rw [map_sum, map_sum] at e1
    simp only [map_smul, sect_basis] at e1
    exact e1
  rw [h1]
  simp [map_sum, Finsupp.finsetSum_apply]

theorem SecData.repr_redR (h : SecData F W bbar b' w' e) (x : ℝ ⊗[ℚ] H1 F W) (j : ιb) :
    (bbar.baseChange ℝ).repr (redR F W x) j = (b'.baseChange ℝ).repr x (e j) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    simp only [redR, LinearMap.baseChange_tmul, Module.Basis.baseChange_repr_tmul, h.repr_redQ]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem repr_inclR (b : Module.Basis ι ℚ L) (x : ℝ ⊗[ℚ] H1 F W) (i : ι) :
    (b.baseChange ℝ).repr (inclR F W x) i =
      ∑ k, (b'.baseChange ℝ).repr x k * ((b.repr ((b' k : H1 F W) : L) i : ℚ) : ℝ) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    simp only [inclR, LinearMap.baseChange_tmul, Module.Basis.baseChange_repr_tmul]
    have h' : (b.repr ((H1 F W).incl.toLinearMap y)) i =
        ∑ k, b'.repr y k * b.repr ((b' k : H1 F W) : L) i := repr_incl_rat (b' := b') b y i
    rw [h']
    simp only [Rat.smul_def, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy, add_mul, Finset.sum_add_distrib]

theorem repr_inclR_secR (b : Module.Basis ι ℚ L) (c : ℝ ⊗[ℚ] Hq F W) (i : ι) :
    (b.baseChange ℝ).repr (inclR F W (secR b' bbar e c)) i =
      ∑ k, (bbar.baseChange ℝ).repr c k * ((b.repr ((b' (e k) : H1 F W) : L) i : ℚ) : ℝ) := by
  induction c using TensorProduct.inductionOn with
  | tmul a y =>
    simp only [secR, inclR, LinearMap.baseChange_tmul, Module.Basis.baseChange_repr_tmul]
    have h' : (b.repr ((H1 F W).incl.toLinearMap (sect b' bbar e y))) i =
        ∑ k, bbar.repr y k * b.repr ((b' (e k) : H1 F W) : L) i :=
      repr_sect_rat (b' := b') (bbar := bbar) (e := e) b y i
    rw [h']
    simp only [Rat.smul_def, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy, add_mul, Finset.sum_add_distrib]

theorem SecData.secR_layer (h : SecData F W bbar b' w' e) {j : ℕ} {c : ℝ ⊗[ℚ] Hq F W}
    (hc : c ∈ ((FHq F W).realLayer j).toSubmodule) : secR b' bbar e c ∈ W62C.layerR F W j := by
  have h1 : c ∈ ((FHq F W).layer j).baseChange ℝ := hc
  have h2 : secR b' bbar e c ∈ (((FHq F W).layer j).map (sect b' bbar e)).baseChange ℝ := by
    rw [W62C.baseChange_map]; exact ⟨c, h1, rfl⟩
  refine Submodule.baseChange_mono ℝ ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact h.sect_layer hx


theorem redR_secR (h : SecData F W bbar b' w' e) (c : ℝ ⊗[ℚ] Hq F W) :
    redR F W (secR b' bbar e c) = c := by
  induction c using TensorProduct.inductionOn with
  | tmul a y => simp only [secR, redR, LinearMap.baseChange_tmul, h.redQ_sect]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Coord

/-! ### the lift -/

section Lift
variable {L ι ιb : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype ιb] {s : ℕ}
  {F : NilpotentLieFiltration L (s + 1)} {W : LieSubalgebra ℚ F.AssociatedGraded}
  {b : Module.Basis ι ℚ L} {bbar : Module.Basis ιb ℚ (Hq F W)} {d₁ : ℕ}
  {b' : Module.Basis (Fin d₁) ℚ (H1 F W)} {w' : Fin d₁ → ℕ} {e : ιb → Fin d₁}

/-- the lift `ḡ ↦ g`, coefficientwise by the rational section -/
noncomputable def liftA (h : SecData F W bbar b' w' e) (gb : AMap (FHq F W)) : AMap F :=
  ⟨⟨VectorPolynomial.map (((inclR F W).comp (secR b' bbar e)).restrictScalars ℚ) gb.log, by
    refine (mem_adapted_iff (F := F) _).mpr ?_
    intro α
    rw [coefficients_map]
    have hc := (mem_adapted_iff (F := FHq F W) _).mp gb.coord.property α
    exact W62C.inclR_layerR_le F W (h.secR_layer hc)⟩⟩

theorem coefficients_liftA (h : SecData F W bbar b' w' e) (gb : AMap (FHq F W)) (α : MultiIndex) :
    coefficients (liftA h gb).log α = inclR F W (secR b' bbar e (coefficients gb.log α)) := by
  change coefficients (VectorPolynomial.map _ gb.log) α = _
  rw [coefficients_map]; rfl

theorem liftA_coef (h : SecData F W bbar b' w' e) (gb : AMap (FHq F W)) (α : MultiIndex) (i : ι) :
    (liftA h gb).coef b α i =
      ∑ k, gb.coef bbar α k * ((b.repr ((b' (e k) : H1 F W) : L) i : ℚ) : ℝ) := by
  unfold AMap.coef
  rw [coefficients_liftA, repr_inclR_secR]

theorem liftA_normalized (h : SecData F W bbar b' w' e) {gb : AMap (FHq F W)} (hn : gb.Normalized) :
    (liftA h gb).Normalized := by
  unfold AMap.Normalized at *
  rw [coefficients_liftA, hn, map_zero, map_zero]

theorem liftA_inExp (h : SecData F W bbar b' w' e) {gb : AMap (FHq F W)} (hn : gb.Normalized) :
    (liftA h gb).InExp (Vsub F W) := by
  intro α
  rw [coefficients_liftA]
  by_cases hα : α = 0
  · subst hα
    have : coefficients gb.log 0 = 0 := hn
    rw [this, map_zero, map_zero]; exact Submodule.zero_mem _
  · have hc := (mem_adapted_iff (F := FHq F W) _).mp gb.coord.property α
    have hl := h.secR_layer hc
    change inclR F W (secR b' bbar e (coefficients gb.log α)) ∈ ((Vsub F W).U α).baseChange ℝ
    rw [W62C.Vsub_U_eq F W hα, W62C.baseChange_map]
    exact ⟨_, hl, rfl⟩

theorem liftA_pi (h : SecData F W bbar b' w' e) {gb : AMap (FHq F W)} (hn : gb.Normalized) :
    PiMap F W (liftA h gb) = gb := by
  refine PiRel_unique F W (PiMap_rel F W _ (liftA_inExp h hn)) ?_
  intro α
  exact ⟨secR b' bbar e (coefficients gb.log α), (coefficients_liftA h gb α).symm,
    (redR_secR h _).symm⟩

end Lift

section Quant
variable {L ι ιb : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype ιb] {s : ℕ}
  {F : NilpotentLieFiltration L (s + 1)} {W : LieSubalgebra ℚ F.AssociatedGraded}
  {b : Module.Basis ι ℚ L} {bbar : Module.Basis ιb ℚ (Hq F W)} {d₁ : ℕ}
  {b' : Module.Basis (Fin d₁) ℚ (H1 F W)} {w' : Fin d₁ → ℕ} {e : ιb → Fin d₁}

theorem linInd_incl (b' : Module.Basis (Fin d₁) ℚ (H1 F W)) (z : Fin d₁ → ℚ)
    (hz : ∑ k, z k • ((b' k : H1 F W) : L) = 0) : z = 0 := by
  have h1 : ∑ k, z k • b' k = 0 := by
    apply Subtype.val_injective
    simpa using hz
  exact funext fun k => (Fintype.linearIndependent_iff.mp b'.linearIndependent) z h1 k

theorem card_le_of_b' (b : Module.Basis ι ℚ L) (b' : Module.Basis (Fin d₁) ℚ (H1 F W)) :
    d₁ ≤ Fintype.card ι := by
  have hli : LinearIndependent ℚ (fun k : Fin d₁ => ((b' k : H1 F W) : L)) := by
    rw [Fintype.linearIndependent_iff]
    intro z hz k
    exact congrFun (linInd_incl b' z hz) k
  have : Module.Finite ℚ L := Module.Finite.of_basis b
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_eq_card_basis b] at this

theorem matrix_leftInv {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq κ] (A : Matrix ρ κ ℚ)
    (hinj : ∀ z, A *ᵥ z = 0 → z = 0) (S : Matrix κ ρ ℚ) (h : A * S * A = A) : S * A = 1 := by
  ext i j
  have hz : (S * A - 1) *ᵥ (Pi.single j 1) = 0 := by
    apply hinj
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, sub_self,
      Matrix.zero_mulVec]
  have := congrFun hz i
  rw [Matrix.mulVec_single_one] at this
  simpa [sub_eq_zero] using this


theorem SecData.pi_coef_le (h : SecData F W bbar b' w' e) (S : Matrix (Fin d₁) ι ℚ)
    (hS : S * CompatAux.coordMatrix b (fun k => ((b' k : H1 F W) : L)) = 1) {Bs : ℝ}
    (hSB : ∀ k i, |((S k i : ℚ) : ℝ)| ≤ Bs) (g : AMap F) (hg : g.InExp (Vsub F W))
    (α : MultiIndex) (j : ιb) :
    |(PiMap F W g).coef bbar α j| ≤ Bs * ∑ i, |g.coef b α i| := by
  classical
  obtain ⟨x, hx1, hx2⟩ := PiMap_coefficient F W g hg α
  set xk : Fin d₁ → ℝ := fun k => (b'.baseChange ℝ).repr x k with hxk
  have hpi : (PiMap F W g).coef bbar α j = xk (e j) := by
    unfold AMap.coef
    rw [hx2, h.repr_redR]
  have hy : ∀ i, g.coef b α i = ∑ k, xk k * ((b.repr ((b' k : H1 F W) : L) i : ℚ) : ℝ) := by
    intro i
    unfold AMap.coef
    rw [← hx1, repr_inclR]
  have hSB' : ∀ k k', ∑ i, ((S k i : ℚ) : ℝ) * ((b.repr ((b' k' : H1 F W) : L) i : ℚ) : ℝ) =
      if k = k' then 1 else 0 := by
    intro k k'
    have := congrFun (congrFun hS k) k'
    rw [Matrix.mul_apply] at this
    have h2 : ∑ i, S k i * b.repr ((b' k' : H1 F W) : L) i = if k = k' then 1 else 0 := by
      simpa [CompatAux.coordMatrix, Matrix.one_apply] using this
    have h3 := congrArg (fun q : ℚ => (q : ℝ)) h2
    simpa [Rat.cast_sum, apply_ite] using h3
  have hx : ∀ k, xk k = ∑ i, ((S k i : ℚ) : ℝ) * g.coef b α i := by
    intro k
    simp_rw [hy]
    calc xk k = ∑ k', xk k' * (if k = k' then 1 else 0) := by simp
      _ = ∑ k', xk k' * ∑ i, ((S k i : ℚ) : ℝ) * ((b.repr ((b' k' : H1 F W) : L) i : ℚ) : ℝ) := by
          simp_rw [hSB']
      _ = ∑ i, ((S k i : ℚ) : ℝ) * ∑ k', xk k' * ((b.repr ((b' k' : H1 F W) : L) i : ℚ) : ℝ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k' _ => by ring
  rw [hpi, hx (e j)]
  calc |∑ i, ((S (e j) i : ℚ) : ℝ) * g.coef b α i|
      ≤ ∑ i, |((S (e j) i : ℚ) : ℝ) * g.coef b α i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, Bs * |g.coef b α i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hSB _ _) (abs_nonneg _)
    _ = Bs * ∑ i, |g.coef b α i| := by rw [Finset.mul_sum]


theorem SecData.lift_slow (h : SecData F W bbar b' w' e) [Nonempty ιb] {t t' : ℝ}
    (hB : ∀ i k, |((b.repr ((b' k : H1 F W) : L) i : ℚ) : ℝ)| ≤ Real.exp t)
    (hcard : (Fintype.card ιb : ℝ) ≤ Real.exp t) (ht' : Real.exp t * Real.exp t ≤ Real.exp t')
    (A : Var → ℝ) (B : ℝ) (gb : AMap (FHq F W)) (hs : gb.IsSlow bbar A B) :
    (liftA h gb).IsSlow b A (Real.exp t' * B) := by
  intro α i
  obtain ⟨k0⟩ := ‹Nonempty ιb›
  have hM : 0 ≤ B / monomialScale A α := (abs_nonneg _).trans (hs α k0)
  rw [liftA_coef, mul_div_assoc]
  have hexp0 : 0 ≤ Real.exp t := (Real.exp_pos t).le
  calc |∑ k, gb.coef bbar α k * ((b.repr ((b' (e k) : H1 F W) : L) i : ℚ) : ℝ)|
      ≤ ∑ k, |gb.coef bbar α k * ((b.repr ((b' (e k) : H1 F W) : L) i : ℚ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ιb, (B / monomialScale A α) * Real.exp t := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hs α k) (hB _ _) (abs_nonneg _) hM
    _ = (Fintype.card ιb : ℝ) * ((B / monomialScale A α) * Real.exp t) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ Real.exp t * ((B / monomialScale A α) * Real.exp t) := by
        gcongr
    _ = (Real.exp t * Real.exp t) * (B / monomialScale A α) := by ring
    _ ≤ Real.exp t' * (B / monomialScale A α) := mul_le_mul_of_nonneg_right ht' hM

theorem SecData.lift_rational (h : SecData F W bbar b' w' e) {K : ℕ} (hK0 : 0 < K)
    (hK : ∀ i k, (b.repr ((b' k : H1 F W) : L) i).den ∣ K) {mb : ℕ} {gb : AMap (FHq F W)}
    (hr : gb.IsRational bbar mb) : (liftA h gb).IsRational b (K * mb) := by
  refine ⟨Nat.mul_pos hK0 hr.1, ?_⟩
  obtain ⟨n, hn⟩ := hr.2
  have hn' : ∀ (α : MultiIndex) (k : ιb), (n (α, k) : ℝ) = (mb : ℝ) * gb.coef bbar α k :=
    fun α k => congrFun hn (α, k)
  choose m hm using fun (i : ι) (k : ιb) =>
    ClosureAux.exists_int_of_den_dvd (b.repr ((b' (e k) : H1 F W) : L) i) K (hK i (e k))
  refine ⟨fun z => ∑ k, n (z.1, k) * m z.2 k, funext fun z => ?_⟩
  change ((∑ k, n (z.1, k) * m z.2 k : ℤ) : ℝ) = ((K * mb : ℕ) : ℝ) * (liftA h gb).coef b z.1 z.2
  rw [liftA_coef]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hn', ← hm]
  ring

end Quant
end W66D

open W66D in
theorem exists_piControlled (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι ιb : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype ιb]
      (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
      (b : Module.Basis ι ℚ L) (bbar : Module.Basis ιb ℚ (Hq F W)) (t : ℝ), 2 ≤ t →
      BasisControlled b t → Nonempty ιb →
      ∀ (d₁ : ℕ) (b' : Module.Basis (Fin d₁) ℚ (H1 F W)) (w' : Fin d₁ → ℕ)
        (_hl : ∀ j, (FH F W).layer j = Submodule.span ℚ (b' '' {i | j ≤ w' i}))
        (e : ιb → Fin d₁), (∀ k, bbar k = redQ F W (b' (e k))) →
        (∀ i, w' i ≤ s → ∃ k, e k = i) →
        (∀ i j, rationalLogHeight (b.repr ((b' i : H1 F W) : L) j) ≤ t) →
        PiControlled F W b bbar ((t + C) ^ C) := by
  refine ⟨7, by norm_num, ?_⟩
  intro L ι ιb _ _ _ _ F W b bbar t ht hb hne d₁ b' w' hl e hbar hrange hh
  classical
  have h : SecData F W bbar b' w' e := ⟨hl, hbar, hrange⟩
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = (t + ((7 : ℕ) : ℝ)) ^ 7 := ⟨_, rfl⟩
  rw [← ht']
  have hd : (d₁ : ℝ) ≤ t := by
    have := card_le_of_b' b b'
    exact (Nat.cast_le.mpr this).trans hb.1
  have hdb : (Fintype.card ιb : ℝ) ≤ t := by
    have : Fintype.card ιb ≤ d₁ := by
      simpa using Fintype.card_le_of_injective e h.e_injective
    exact (Nat.cast_le.mpr this).trans hd
  have ht7 : (7 : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
  have hu : (1 : ℝ) ≤ t + 7 := by linarith
  have hb1 : 2 * t ≤ t' := by
    rw [ht']; push_cast
    calc 2 * t ≤ (t + 7) ^ 2 := by nlinarith
      _ ≤ (t + 7) ^ 7 := pow_le_pow_right₀ hu (by norm_num)
  have hb2 : (t + 2) ^ 7 ≤ t' := by
    rw [ht']; push_cast
    exact pow_le_pow_left₀ (by linarith) (by linarith) 7
  have hb3 : t * (t * t) ≤ t' := by
    rw [ht']; push_cast
    calc t * (t * t) ≤ (t + 7) ^ 3 := by nlinarith [sq_nonneg t]
      _ ≤ (t + 7) ^ 7 := pow_le_pow_right₀ hu (by norm_num)
  -- the left inverse
  set A : Matrix ι (Fin d₁) ℚ := CompatAux.coordMatrix b (fun k => ((b' k : H1 F W) : L)) with hA
  obtain ⟨S, hASA, hSh, -⟩ := CompatAux.exists_defining A ht0 hb.1
    (by simpa using hd) (fun i k => hh k i)
  have hinj : ∀ z, A *ᵥ z = 0 → z = 0 := by
    intro z hz
    apply linInd_incl b' z
    apply b.repr.injective
    ext i
    have key : b.repr (∑ k, z k • ((b' k : H1 F W) : L)) i = (A *ᵥ z) i := by
      simp [hA, Matrix.mulVec, dotProduct, CompatAux.coordMatrix, map_sum, Finsupp.finsetSum_apply,
        mul_comm]
    rw [key, hz]; simp
  have hS : S * A = 1 := matrix_leftInv A hinj S hASA
  -- the denominators
  set K : ℕ := ∏ i, ∏ k, (b.repr ((b' k : H1 F W) : L) i).den with hKdef
  have hK0 : 0 < K := Finset.prod_pos fun i _ => Finset.prod_pos fun k _ => (b.repr _ i).pos
  have hK : ∀ i k, (b.repr ((b' k : H1 F W) : L) i).den ∣ K := fun i k =>
    (Finset.dvd_prod_of_mem (fun k => (b.repr ((b' k : H1 F W) : L) i).den) (Finset.mem_univ k)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ k, (b.repr ((b' k : H1 F W) : L) i).den) (Finset.mem_univ i))
  have hKle : (K : ℝ) ≤ Real.exp t' := by
    have h1 : ∀ i k, ((b.repr ((b' k : H1 F W) : L) i).den : ℝ) ≤ Real.exp t := fun i k =>
      (Nat.cast_le.mpr (CompatAux.rhl_of_log (hh k i)).2).trans (Nat.floor_le (Real.exp_nonneg t))
    calc (K : ℝ) = ∏ i, ∏ k, ((b.repr ((b' k : H1 F W) : L) i).den : ℝ) := by
          rw [hKdef]; push_cast; rfl
      _ ≤ ∏ _i : ι, ∏ _k : Fin d₁, Real.exp t :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            fun i _ => Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ => h1 i k
      _ = Real.exp (t * ((Fintype.card ι : ℝ) * d₁)) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp t' := Real.exp_le_exp.mpr (by
          have h1 : (Fintype.card ι : ℝ) * d₁ ≤ t * t := mul_le_mul hb.1 hd (Nat.cast_nonneg _) ht0
          nlinarith)
  have hSB : ∀ k i, |((S k i : ℚ) : ℝ)| ≤ Real.exp ((t + 2) ^ 7) := fun k i =>
    CompatAux.abs_le_exp_of_log (hSh k i)
  refine ⟨fun g hg α j => ?_, liftA h, fun gb hn => ⟨liftA_inExp h hn, liftA_normalized h hn,
    liftA_pi h hn⟩, fun A' B gb _ hs => ?_, K, hK0, hKle, fun mb gb _ hr => h.lift_rational hK0 hK hr⟩
  · calc |(PiMap F W g).coef bbar α j| ≤ Real.exp ((t + 2) ^ 7) * ∑ i, |g.coef b α i| :=
          h.pi_coef_le S hS hSB g hg α j
      _ ≤ Real.exp t' * ∑ i, |g.coef b α i| :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb2) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · have hcard : (Fintype.card ιb : ℝ) ≤ Real.exp t :=
      hdb.trans (by linarith [Real.add_one_le_exp t])
    refine h.lift_slow (b := b) (t := t) (fun i k => CompatAux.abs_le_exp_of_log (hh k i)) hcard ?_
      A' B gb hs
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

end MultilinearJumps.Nilseq

end
