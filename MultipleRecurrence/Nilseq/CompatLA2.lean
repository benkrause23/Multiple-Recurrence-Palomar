module

public import MultipleRecurrence.Nilseq.CompatLA

/-! # Compatibility of splittings: rational linear algebra for the common splitting

* `exists_small_subfamily`: the intersection of a finite family of subspaces of an `n`-dimensional
  space is the intersection of at most `n` of them.
* `ratHeight_iInf`, `real_iInf`: the intersection of boundedly many rational subspaces of controlled
  height has controlled height, and commutes with extension of scalars.
* `simul_step`: the stacking argument of [NS] `cert:compat`: if for every `t` in a bounded index
  set `v = a t + y t + w t` with `a t` small, `y t` of controlled denominator and `w t` in the real
  span of `V t`, then there are a small `e` and a `f` of controlled denominator with `e ≡ a t`,
  `f ≡ y t` modulo `V t` for all `t` simultaneously.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace MultilinearJumps.Nilseq

namespace CompatAux

theorem iInf_le_biInf {κ V : Type*} [AddCommGroup V] [Module ℚ V] (W : κ → Submodule ℚ V)
    (T : Finset κ) : (⨅ k, W k) ≤ ⨅ k ∈ T, W k :=
  le_iInf₂ fun k _ => iInf_le _ k

/-- a finite family of subspaces of a space of dimension `n` has the same intersection as a
subfamily with at most `n` members. -/
theorem exists_small_subfamily {κ : Type*} {V : Type*} [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] (W : κ → Submodule ℚ V) :
    ∃ T : Finset κ, T.card ≤ Module.finrank ℚ V ∧ (⨅ k ∈ T, W k) = ⨅ k, W k := by
  classical
  have key : ∀ d : ℕ, ∀ S : Finset κ, Module.finrank ℚ ↥(⨅ k ∈ S, W k) ≤ d →
      ∃ T : Finset κ, S ⊆ T ∧ T.card ≤ S.card + d ∧ (⨅ k ∈ T, W k) = ⨅ k, W k := by
    intro d
    induction d with
    | zero =>
      intro S hS
      refine ⟨S, subset_rfl, by simp, ?_⟩
      have h0 : (⨅ k ∈ S, W k) = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hS)
      refine le_antisymm ?_ (iInf_le_biInf W S)
      rw [h0]
      exact bot_le
    | succ d ih =>
      intro S hS
      by_cases h : ∀ k, (⨅ k ∈ S, W k) ≤ W k
      · refine ⟨S, subset_rfl, by omega, le_antisymm ?_ (iInf_le_biInf W S)⟩
        exact le_iInf h
      · rw [not_forall] at h
        obtain ⟨k', hk'⟩ := h
        have hlt : (⨅ k ∈ insert k' S, W k) < ⨅ k ∈ S, W k := by
          rw [Finset.iInf_insert]
          exact lt_of_le_of_ne inf_le_right (fun he => hk' (he ▸ inf_le_left))
        have hfin : Module.finrank ℚ ↥(⨅ k ∈ insert k' S, W k) ≤ d := by
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
        obtain ⟨T, hT1, hT2, hT3⟩ := ih (insert k' S) hfin
        refine ⟨T, (Finset.subset_insert _ _).trans hT1, ?_, hT3⟩
        have hc : (insert k' S).card ≤ S.card + 1 := Finset.card_insert_le _ _
        omega
  obtain ⟨T, -, hT2, hT3⟩ := key (Module.finrank ℚ V) ∅ (by
    have h : (⨅ k ∈ (∅ : Finset κ), W k) = ⊤ := by simp
    rw [h, finrank_top])
  exact ⟨T, by simpa using hT2, hT3⟩

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {ι : Type*} [Fintype ι]

/-- a rational matrix with a (non-quantitative) generalized inverse -/
theorem exists_ginv {ρ κ : Type*} [Fintype ρ] [Fintype κ] (A : Matrix ρ κ ℚ) :
    ∃ S : Matrix κ ρ ℚ, A * S * A = A := by
  classical
  set H : ℕ := ∑ i, ∑ j, max (A i j).num.natAbs (A i j).den + 1 with hH
  have hA : ∀ i j, RationalHeightLE (A i j) H := by
    intro i j
    have h1 : max (A i j).num.natAbs (A i j).den ≤ ∑ i, ∑ j, max (A i j).num.natAbs (A i j).den :=
      (Finset.single_le_sum (f := fun j => max (A i j).num.natAbs (A i j).den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, max (A i j).num.natAbs (A i j).den)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact ⟨(le_max_left _ _).trans (h1.trans (Nat.le_succ _)),
      (le_max_right _ _).trans (h1.trans (Nat.le_succ _))⟩
  obtain ⟨S, hS, -⟩ := exists_bounded_rational_image_section A (Nat.le_add_left 1 _) hA
  exact ⟨S, hS⟩

/-- defining matrix of a rational subspace of controlled height -/
theorem exists_defining_L (b : Module.Basis ι ℚ L) {p : ℝ} (hp : 0 ≤ p) (hb : BasisControlled b p)
    {V : Submodule ℚ L} (hV : MGSub.RatHeightLE b p V) :
    ∃ Q : Matrix ι ι ℚ, (∀ i j, rationalLogHeight (Q i j) ≤ (p + 2) ^ 10) ∧
      (∀ u : L, u ∈ V ↔ Q *ᵥ (fun i => (b.repr u i : ℚ)) = 0) ∧
      (∀ x : ℝ ⊗[ℚ] L, x ∈ V.baseChange ℝ ↔
        rm Q *ᵥ (fun i => (b.baseChange ℝ).repr x i) = 0) := by
  classical
  obtain ⟨d, w, hd, hspan, hh⟩ := ratHeight_reduce b hV
  have hA : ∀ i k, rationalLogHeight (coordMatrix b w i k) ≤ p := fun i k => hh k i
  obtain ⟨S, hS, -, hQ⟩ := exists_defining (coordMatrix b w) hp hb.1
    (by simpa using (Nat.cast_le (α := ℝ).mpr hd).trans hb.1) hA
  refine ⟨1 - coordMatrix b w * S, hQ, fun u => ?_, fun x => ?_⟩
  · constructor
    · intro hu
      rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨c, rfl⟩ := hu
      have : (fun i => (b.repr (∑ k, c k • w k) i : ℚ)) = coordMatrix b w *ᵥ c := by
        ext i
        simp [coordMatrix, Matrix.mulVec, dotProduct, mul_comm]
      rw [this, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hS]
      simp
    · intro h
      have h2 : (fun i => (b.repr u i : ℚ)) = coordMatrix b w *ᵥ (S *ᵥ (fun i => (b.repr u i : ℚ))) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec] at h
        exact h
      rw [← hspan, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨S *ᵥ (fun i => (b.repr u i : ℚ)), ?_⟩
      apply b.repr.injective
      ext i
      have hi := congrFun h2 i
      simp only [coordMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply] at hi
      rw [map_sum, Finsupp.finsetSum_apply]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hi]
      exact Finset.sum_congr rfl fun k _ => by simp [Matrix.mulVec, dotProduct, mul_comm]
  · rw [mem_baseChange_iff b w hspan x, mem_rangeR_iff hS]

/-- the stack of a family of matrices -/
def stackQ {τ : Type*} [Fintype τ] (Q : τ → Matrix ι ι ℚ) : Matrix (τ × ι) ι ℚ :=
  Matrix.of fun ti j => Q ti.1 ti.2 j

theorem stack_mulVec_zero_iff {τ : Type*} [Fintype τ] (Q : τ → Matrix ι ι ℚ) (z : ι → ℚ) :
    stackQ Q *ᵥ z = 0 ↔ ∀ t, Q t *ᵥ z = 0 := by
  constructor
  · intro h t
    ext i
    exact congrFun h (t, i)
  · intro h
    ext ⟨t, i⟩
    exact congrFun (h t) i

theorem rm_stack_mulVec_zero_iff {τ : Type*} [Fintype τ] (Q : τ → Matrix ι ι ℚ) (z : ι → ℝ) :
    rm (stackQ Q) *ᵥ z = 0 ↔ ∀ t, rm (Q t) *ᵥ z = 0 := by
  constructor
  · intro h t
    ext i
    exact congrFun h (t, i)
  · intro h
    ext ⟨t, i⟩
    exact congrFun (h t) i

theorem exists_stack_defining (b : Module.Basis ι ℚ L) {p : ℝ} (hp : 0 ≤ p)
    (hb : BasisControlled b p) {τ : Type*} [Fintype τ] (V : τ → Submodule ℚ L)
    (hV : ∀ t, MGSub.RatHeightLE b p (V t)) :
    ∃ Q : τ → Matrix ι ι ℚ, (∀ t i j, rationalLogHeight (Q t i j) ≤ (p + 2) ^ 10) ∧
      (∀ u : L, u ∈ ⨅ t, V t ↔ stackQ Q *ᵥ (fun i => (b.repr u i : ℚ)) = 0) ∧
      (∀ x : ℝ ⊗[ℚ] L, (∀ t, x ∈ (V t).baseChange ℝ) ↔
        rm (stackQ Q) *ᵥ (fun i => (b.baseChange ℝ).repr x i) = 0) := by
  choose Q hQh hQq hQr using fun t => exists_defining_L b hp hb (hV t)
  refine ⟨Q, hQh, fun u => ?_, fun x => ?_⟩
  · rw [Submodule.mem_iInf, stack_mulVec_zero_iff]
    exact forall_congr' fun t => hQq t u
  · rw [rm_stack_mulVec_zero_iff]
    exact forall_congr' fun t => hQr t x

/-- the intersection of finitely many rational subspaces commutes with extension of scalars -/
theorem real_iInf (b : Module.Basis ι ℚ L) {p : ℝ} (hp : 0 ≤ p) (hb : BasisControlled b p)
    {τ : Type*} [Fintype τ] (V : τ → Submodule ℚ L) (hV : ∀ t, MGSub.RatHeightLE b p (V t))
    {x : ℝ ⊗[ℚ] L} (hx : ∀ t, x ∈ (V t).baseChange ℝ) : x ∈ (⨅ t, V t).baseChange ℝ := by
  classical
  obtain ⟨Q, -, hq, hr⟩ := exists_stack_defining b hp hb V hV
  have hz := (hr x).mp hx
  obtain ⟨S, hS⟩ := exists_ginv (stackQ Q)
  set P : Matrix ι ι ℚ := 1 - S * stackQ Q with hP
  set u : ι → L := fun j => b.equivFun.symm (fun i => P i j) with hu
  have hcoord : ∀ j i, (b.repr (u j) i : ℚ) = P i j := by
    intro j i
    simp only [hu, Module.Basis.equivFun_symm_apply]
    exact congrFun (b.repr_sum_self (fun i => P i j)) i
  have hMP : stackQ Q * P = 0 := by
    rw [hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hS, sub_self]
  have hu_mem : ∀ j, u j ∈ ⨅ t, V t := by
    intro j
    rw [hq]
    have : (fun i => (b.repr (u j) i : ℚ)) = fun i => P i j := funext (hcoord j)
    rw [this]
    ext r
    have := congrFun (congrFun hMP r) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hPz : rm P *ᵥ (fun i => (b.baseChange ℝ).repr x i) = fun i => (b.baseChange ℝ).repr x i := by
    have hrmP : rm P = 1 - rm S * rm (stackQ Q) := by
      rw [hP, rm_sub, rm_one, rm_mul]
    rw [hrmP, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero,
      sub_zero]
  have hmemspan : (fun i => (b.baseChange ℝ).repr x i) ∈
      Submodule.span ℝ (Set.range fun j i => ((b.repr (u j) i : ℚ) : ℝ)) := by
    have h1 : (fun i => (b.baseChange ℝ).repr x i) ∈ LinearMap.range (rm P).mulVecLin :=
      ⟨_, hPz⟩
    rw [Matrix.range_mulVecLin] at h1
    have h2 : Set.range (rm P).col = Set.range fun j i => ((b.repr (u j) i : ℚ) : ℝ) := by
      congr 1
      ext j i
      simp [rm, hcoord]
    rwa [h2] at h1
  have hxspan : x ∈ Submodule.span ℝ (Set.range fun j => rationalLieInclusion (u j)) :=
    (real_span_family_mem_iff_coordinates b u x).mpr hmemspan
  refine (Submodule.span_le.mpr ?_) hxspan
  rintro _ ⟨j, rfl⟩
  exact Submodule.tmul_mem_baseChange_of_mem 1 (hu_mem j)

theorem poly_bound_80 {p : ℝ} (hp : 0 ≤ p) :
    (((p + 2) ^ 10 + p ^ 2) + 2) ^ 7 ≤ (p + 80) ^ 80 := by
  have hu : (2 : ℝ) ≤ p + 2 := by linarith
  have h1 : p ^ 2 + 2 ≤ (p + 2) ^ 10 := by
    have : (p + 2) ^ 2 ≤ (p + 2) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have h2 : ((p + 2) ^ 10 + p ^ 2) + 2 ≤ (p + 2) ^ 11 := by
    have : (2 : ℝ) * (p + 2) ^ 10 ≤ (p + 2) ^ 11 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hu (by positivity) |>.trans' (by linarith) |> fun h => by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ p + 2) 10]
    linarith
  calc (((p + 2) ^ 10 + p ^ 2) + 2) ^ 7 ≤ ((p + 2) ^ 11) ^ 7 :=
        pow_le_pow_left₀ (by positivity) h2 7
    _ = (p + 2) ^ 77 := by rw [← pow_mul]
    _ ≤ (p + 80) ^ 77 := by gcongr; linarith
    _ ≤ (p + 80) ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)

/-- the intersection of a bounded number of rational subspaces of controlled height has controlled
height. -/
theorem ratHeight_iInf (b : Module.Basis ι ℚ L) {p : ℝ} (hp : 0 ≤ p) (hb : BasisControlled b p)
    {τ : Type*} [Fintype τ] (hτ : (Fintype.card τ : ℝ) ≤ p) (V : τ → Submodule ℚ L)
    (hV : ∀ t, MGSub.RatHeightLE b p (V t)) :
    MGSub.RatHeightLE b ((p + 80) ^ 80) (⨅ t, V t) := by
  classical
  obtain ⟨Q, hQh, hq, -⟩ := exists_stack_defining b hp hb V hV
  set p₁ : ℝ := (p + 2) ^ 10 with hp₁
  have hp₁0 : 0 ≤ p₁ := by positivity
  set H : ℕ := ⌊Real.exp p₁⌋₊ with hH
  have hH1 : 1 ≤ H := one_le_floor_exp hp₁0
  have hHle : (H : ℝ) ≤ Real.exp p₁ := Nat.floor_le (Real.exp_nonneg _)
  have hA : ∀ (r : τ × ι) (c : ι), RationalHeightLE (stackQ Q r c) H :=
    fun r c => rhl_of_log (hQh r.1 r.2 c)
  obtain ⟨r, hr, v, -, hvspan, hvh⟩ := exists_bounded_rational_kernel_family (stackQ Q) hH1 hA
  set p₂ : ℝ := p₁ + p ^ 2 with hp₂
  have hrp : (r : ℝ) ≤ p₂ := by
    have h1 : (r : ℝ) ≤ (Fintype.card (τ × ι) : ℝ) := by exact_mod_cast hr
    rw [Fintype.card_prod] at h1
    push_cast at h1
    have h2 : (Fintype.card τ : ℝ) * Fintype.card ι ≤ p * p :=
      mul_le_mul hτ hb.1 (Nat.cast_nonneg _) hp
    nlinarith
  have hHp : (H : ℝ) ≤ Real.exp p₂ :=
    hHle.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p]))
  have hbud := rationalKernelHeight_le_budget r H (by positivity) hrp hHp
  refine ⟨_, fun k => b.equivFun.symm (v k), ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, hq]
      have hk : v k ∈ LinearMap.ker (stackQ Q).mulVecLin := by
        rw [← hvspan]; exact Submodule.subset_span ⟨k, rfl⟩
      have : (fun i => (b.repr (b.equivFun.symm (v k)) i : ℚ)) = v k := by
        funext i
        simp only [Module.Basis.equivFun_symm_apply]
        exact congrFun (b.repr_sum_self (v k)) i
      rw [this]
      exact hk
    · intro u hu
      rw [hq] at hu
      have hk : (fun i => (b.repr u i : ℚ)) ∈ Submodule.span ℚ (Set.range v) := by
        rw [hvspan]; exact hu
      rw [Submodule.mem_span_range_iff_exists_fun] at hk
      obtain ⟨c, hc⟩ := hk
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨c, ?_⟩
      apply b.equivFun.injective
      rw [map_sum]
      simp only [map_smul, LinearEquiv.apply_symm_apply]
      rw [hc]
      ext i
      simp [Module.Basis.equivFun_apply]
  · intro k i
    have : (b.repr (b.equivFun.symm (v k)) i : ℚ) = v k i := by
      simp only [Module.Basis.equivFun_symm_apply]
      exact congrFun (b.repr_sum_self (v k)) i
    rw [this]
    refine log_of_rhl (hvh k i) (hbud.trans (Real.exp_le_exp.mpr ?_))
    exact poly_bound_80 hp

end Lie


section Big

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ] {d : τ → ℕ}

/-- the matrix whose range is `{(c + u_t)_t : c ∈ ℝ^ι, u_t ∈ range (B t)}` -/
def bigMatrix (B : ∀ t, Matrix ι (Fin (d t)) ℚ) : Matrix (τ × ι) (ι ⊕ Σ t, Fin (d t)) ℚ :=
  Matrix.of fun ti c => Sum.elim (fun j => if ti.2 = j then (1 : ℚ) else 0)
    (fun tk => if ti.1 = tk.1 then B tk.1 ti.2 tk.2 else 0) c

theorem bigMatrix_mulVec (B : ∀ t, Matrix ι (Fin (d t)) ℚ) (z : (ι ⊕ Σ t, Fin (d t)) → ℝ)
    (t : τ) (i : ι) :
    (rm (bigMatrix B) *ᵥ z) (t, i) = z (Sum.inl i) + (rm (B t) *ᵥ fun k => z (Sum.inr ⟨t, k⟩)) i := by
  simp only [Matrix.mulVec, dotProduct, rm, bigMatrix, Matrix.of_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Ne.symm ht']
    · simp

theorem extract_block (B : ∀ t, Matrix ι (Fin (d t)) ℚ) (S : Matrix (ι ⊕ Σ t, Fin (d t)) (τ × ι) ℚ)
    (hS : bigMatrix B * S * bigMatrix B = bigMatrix B) {w₀ : τ × ι → ℝ}
    (hw : w₀ ∈ rangeR (bigMatrix B)) (t : τ) :
    (fun i => (rm S *ᵥ w₀) (Sum.inl i) - w₀ (t, i)) ∈ rangeR (B t) := by
  have hS' : rm (bigMatrix B) * rm S * rm (bigMatrix B) = rm (bigMatrix B) := by
    rw [← rm_mul, ← rm_mul, hS]
  obtain ⟨z, hz⟩ := hw
  have hz2 : rm (bigMatrix B) *ᵥ z = w₀ := hz
  have hz' : rm (bigMatrix B) *ᵥ (rm S *ᵥ w₀) = w₀ := by
    rw [← hz2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS']
  refine ⟨fun k => -(rm S *ᵥ w₀) (Sum.inr ⟨t, k⟩), ?_⟩
  ext i
  have h1 := congrFun hz' (t, i)
  rw [bigMatrix_mulVec] at h1
  change (rm (B t) *ᵥ fun k => -(rm S *ᵥ w₀) (Sum.inr ⟨t, k⟩)) i = _
  have hneg : (fun k => -(rm S *ᵥ w₀) (Sum.inr ⟨t, k⟩)) =
      -(fun k => (rm S *ᵥ w₀) (Sum.inr ⟨t, k⟩)) := rfl
  rw [hneg, Matrix.mulVec_neg]
  simp only [Pi.neg_apply]
  linarith

end Big

section Numerics

theorem le_pow100 {p x : ℝ} (hp : 0 ≤ p) {k : ℕ} (hk : k ≤ 100) (hx : x ≤ (p + 2) ^ k) :
    x ≤ (p + 100) ^ 100 := by
  refine hx.trans ?_
  calc (p + 2) ^ k ≤ (p + 100) ^ k := by gcongr; linarith
    _ ≤ (p + 100) ^ 100 := pow_le_pow_right₀ (by linarith) hk

theorem simul_N1 {p : ℝ} (hp : 0 ≤ p) : ((p + p ^ 2) + 16) ^ 16 ≤ (p + 100) ^ 100 := by
  have hu : (2 : ℝ) ≤ p + 2 := by linarith
  have h1 : (p + p ^ 2) + 16 ≤ (p + 2) ^ 5 := by
    have h2 : (p + 2) ^ 2 ≤ (p + 2) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : (16 : ℝ) ≤ (p + 2) ^ 5 - (p + 2) ^ 2 + 0 := by
      have : (p + 2) ^ 5 - (p + 2) ^ 2 = (p + 2) ^ 2 * ((p + 2) ^ 3 - 1) := by ring
      rw [add_zero, this]
      have h4 : (4 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
      have h5 : (7 : ℝ) ≤ (p + 2) ^ 3 - 1 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu 3]
      nlinarith
    nlinarith
  refine le_pow100 hp (k := 80) (by norm_num) ?_
  calc ((p + p ^ 2) + 16) ^ 16 ≤ ((p + 2) ^ 5) ^ 16 := pow_le_pow_left₀ (by positivity) h1 16
    _ = (p + 2) ^ 80 := by rw [← pow_mul]

theorem simul_N2 {p : ℝ} (hp : 0 ≤ p) :
    (p + p ^ 2) + ((p + p ^ 2) + 2) ^ 7 + p ≤ (p + 100) ^ 100 := by
  have hu : (2 : ℝ) ≤ p + 2 := by linarith
  have h1 : (p + p ^ 2) + 2 ≤ (p + 2) ^ 2 := by nlinarith
  have h2 : ((p + p ^ 2) + 2) ^ 7 ≤ (p + 2) ^ 14 := by
    calc ((p + p ^ 2) + 2) ^ 7 ≤ ((p + 2) ^ 2) ^ 7 := pow_le_pow_left₀ (by positivity) h1 7
      _ = (p + 2) ^ 14 := by rw [← pow_mul]
  have h3 : (p + 2) ^ 2 ≤ (p + 2) ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : p + 2 ≤ (p + 2) ^ 14 := by
    calc p + 2 = (p + 2) ^ 1 := (pow_one _).symm
      _ ≤ (p + 2) ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : (3 : ℝ) * (p + 2) ^ 14 ≤ (p + 2) ^ 16 := by
    have : (4 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
    calc (3 : ℝ) * (p + 2) ^ 14 ≤ (p + 2) ^ 2 * (p + 2) ^ 14 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (p + 2) ^ 16 := by ring
  refine le_pow100 hp (k := 16) (by norm_num) ?_
  nlinarith

theorem simul_N3 {p : ℝ} (hp : 0 ≤ p) :
    ((p + p ^ 2) + 2) ^ 7 * ((p + p ^ 2) * (p + p ^ 2)) + p ≤ (p + 100) ^ 100 := by
  have hu : (2 : ℝ) ≤ p + 2 := by linarith
  have h1 : (p + p ^ 2) + 2 ≤ (p + 2) ^ 2 := by nlinarith
  have h1' : (p + p ^ 2) ≤ (p + 2) ^ 2 := by nlinarith
  have h2 : ((p + p ^ 2) + 2) ^ 7 ≤ (p + 2) ^ 14 := by
    calc ((p + p ^ 2) + 2) ^ 7 ≤ ((p + 2) ^ 2) ^ 7 := pow_le_pow_left₀ (by positivity) h1 7
      _ = (p + 2) ^ 14 := by rw [← pow_mul]
  have h3 : (p + p ^ 2) * (p + p ^ 2) ≤ (p + 2) ^ 4 := by
    calc (p + p ^ 2) * (p + p ^ 2) ≤ (p + 2) ^ 2 * (p + 2) ^ 2 :=
          mul_le_mul h1' h1' (by positivity) (by positivity)
      _ = (p + 2) ^ 4 := by ring
  have h4 : ((p + p ^ 2) + 2) ^ 7 * ((p + p ^ 2) * (p + p ^ 2)) ≤ (p + 2) ^ 18 := by
    calc _ ≤ (p + 2) ^ 14 * (p + 2) ^ 4 := mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = (p + 2) ^ 18 := by ring
  have h5 : p + 2 ≤ (p + 2) ^ 18 := by
    calc p + 2 = (p + 2) ^ 1 := (pow_one _).symm
      _ ≤ (p + 2) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h6 : (2 : ℝ) * (p + 2) ^ 18 ≤ (p + 2) ^ 19 := by
    rw [pow_succ]
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ p + 2) 18]
  refine le_pow100 hp (k := 19) (by norm_num) ?_
  nlinarith

end Numerics

theorem grid_comp {κ₁ κ₂ : Type*} (g : κ₁ → κ₂) {l : ℕ} {z : κ₂ → ℝ}
    (hz : z ∈ realDenominatorGrid l) : (fun i => z (g i)) ∈ realDenominatorGrid l := by
  obtain ⟨n, hn⟩ := hz
  exact ⟨fun i => n (g i), funext fun i => congrFun hn (g i)⟩

theorem rlh_zero_one : rationalLogHeight 0 = 0 ∧ rationalLogHeight 1 = 0 := by
  simp [rationalLogHeight]



theorem simul_step : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L ι τ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype τ]
      (b : Module.Basis ι ℚ L) (p : ℝ), 0 ≤ p → BasisControlled b p →
      (Fintype.card τ : ℝ) ≤ p → ∀ (V : τ → Submodule ℚ L),
      (∀ t, MGSub.RatHeightLE b p (V t)) →
      ∀ (m : ℕ), 0 < m → (m : ℝ) ≤ Real.exp p → ∀ θ : ℝ, Real.exp ((p + C) ^ C) ≤ θ →
      ∀ (v : ℝ ⊗[ℚ] L) (a y : τ → ℝ ⊗[ℚ] L),
        (∀ t i, |(b.baseChange ℝ).repr (a t) i| ≤ Real.exp p / θ) →
        (∀ t, (fun i => (b.baseChange ℝ).repr (y t) i) ∈ realDenominatorGrid m) →
        (∀ t, v - a t - y t ∈ (V t).baseChange ℝ) →
        ∃ (e f : ℝ ⊗[ℚ] L) (m' : ℕ), 0 < m' ∧ (m' : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          (∀ i, |(b.baseChange ℝ).repr e i| ≤ Real.exp ((p + C) ^ C) / θ) ∧
          ((fun i => (b.baseChange ℝ).repr f i) ∈ realDenominatorGrid m') ∧
          ∀ t, e - a t ∈ (V t).baseChange ℝ ∧ f - y t ∈ (V t).baseChange ℝ := by
  refine ⟨100, by norm_num, ?_⟩
  intro L ι τ _ _ _ _ b p hp hb hτ V hV m hm hmp θ hθ v a y ha hy hv
  classical
  choose d w hd hspan hh using fun t => ratHeight_reduce b (hV t)
  set B : ∀ t, Matrix ι (Fin (d t)) ℚ := fun t => coordMatrix b (w t) with hB
  set A := bigMatrix B with hAdef
  obtain ⟨p', hp'⟩ : ∃ p', p' = p + p ^ 2 := ⟨_, rfl⟩
  have hp'0 : 0 ≤ p' := by rw [hp']; positivity
  have hpp' : p ≤ p' := by rw [hp']; nlinarith [sq_nonneg p]
  have hcardρ : (Fintype.card (τ × ι) : ℝ) ≤ p' := by
    rw [Fintype.card_prod]
    push_cast
    have := mul_le_mul hτ hb.1 (Nat.cast_nonneg _) hp
    rw [hp']; nlinarith
  have hcardκ : (Fintype.card (ι ⊕ Σ t, Fin (d t)) : ℝ) ≤ p' := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : ∑ t, d t ≤ ∑ _t : τ, Fintype.card ι := Finset.sum_le_sum fun t _ => hd t
    have h2 : (∑ t, d t : ℕ) ≤ Fintype.card τ * Fintype.card ι := by
      simpa using h1
    have h3 : ((∑ t, d t : ℕ) : ℝ) ≤ (Fintype.card τ : ℝ) * Fintype.card ι := by exact_mod_cast h2
    push_cast
    have h3' : ∑ x, (d x : ℝ) ≤ (Fintype.card τ : ℝ) * Fintype.card ι := by
      rw [← Nat.cast_sum]; exact h3
    have := mul_le_mul hτ hb.1 (Nat.cast_nonneg _) hp
    have h4 := hb.1
    rw [hp']; nlinarith
  have hAh : ∀ r c, rationalLogHeight (A r c) ≤ p' := by
    intro r c
    obtain ⟨h0, h1⟩ := rlh_zero_one
    rcases c with j | tk
    · simp only [hAdef, bigMatrix, Matrix.of_apply, Sum.elim_inl]
      split_ifs
      · rw [h1]; exact hp'0
      · rw [h0]; exact hp'0
    · simp only [hAdef, bigMatrix, Matrix.of_apply, Sum.elim_inr]
      split_ifs
      · exact (hh tk.1 tk.2 r.2).trans hpp'
      · rw [h0]; exact hp'0
  obtain ⟨S, hS, hSh, -⟩ := exists_defining A hp'0 hcardρ hcardκ hAh
  -- the data vectors
  set x : τ × ι → ℝ := fun ti => (b.baseChange ℝ).repr (a ti.1) ti.2 with hx
  set y' : τ × ι → ℝ := fun ti => (b.baseChange ℝ).repr (y ti.1) ti.2 with hy'
  have hy'grid : y' ∈ realDenominatorGrid m := by
    have hy2 : ∀ t, ∃ n : ι → ℤ, (fun i => (n i : ℝ)) =
        (m : ℝ) • (fun i => (b.baseChange ℝ).repr (y t) i) := fun t => hy t
    choose n hn using hy2
    exact ⟨fun ti => n ti.1 ti.2, funext fun ⟨t, i⟩ => congrFun (hn t) i⟩
  have hxy : x + y' ∈ rangeR A := by
    have hu : ∀ t, ∃ u : Fin (d t) → ℝ,
        rm (B t) *ᵥ u = fun i => (b.baseChange ℝ).repr (v - a t - y t) i :=
      fun t => (mem_baseChange_iff b (w t) (hspan t) _).mp (hv t)
    choose u hu using hu
    refine ⟨Sum.elim (fun i => (b.baseChange ℝ).repr v i) (fun tk => -(u tk.1 tk.2)), ?_⟩
    ext ⟨t, i⟩
    change (rm A *ᵥ _) (t, i) = _
    rw [hAdef, bigMatrix_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hneg : (fun k => -u t k) = -(u t) := rfl
    rw [hneg, Matrix.mulVec_neg, hu t]
    simp only [Pi.neg_apply, map_sub, Finsupp.sub_apply, Pi.add_apply, hx, hy']
    ring
  have hexp : Real.exp p ≤ Real.exp p' := Real.exp_le_exp.mpr hpp'
  have hθ' : Real.exp ((p' + 16) ^ 16) ≤ θ := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hθ
    have := simul_N1 hp
    rw [← hp'] at this
    simpa using this
  have hθpos : 0 < θ := lt_of_lt_of_le (Real.exp_pos _) hθ
  have hxabs : ∀ ti, |x ti| ≤ Real.exp p' / θ := fun ti =>
    (ha ti.1 ti.2).trans (div_le_div_of_nonneg_right hexp hθpos.le)
  obtain ⟨hxR, hyR⟩ := small_core A hp'0 hcardρ hcardκ hAh hm (hmp.trans hexp) hθ' hxabs
    hy'grid hxy
  set Hs : ℝ := (p' + 2) ^ 7 with hHs
  have hHs0 : 0 ≤ Hs := by positivity
  have hSabs : ∀ r c, |((S r c : ℚ) : ℝ)| ≤ Real.exp Hs := fun r c => abs_le_exp_of_log (hSh r c)
  have hrepr : ∀ c i, (b.baseChange ℝ).repr ((b.baseChange ℝ).equivFun.symm c) i = c i := by
    intro c i
    simp only [Module.Basis.equivFun_symm_apply]
    exact congrFun ((b.baseChange ℝ).repr_sum_self c) i
  have hSrhl : ∀ r c, RationalHeightLE (S r c) ⌊Real.exp Hs⌋₊ := fun r c => rhl_of_log (hSh r c)
  have hden := matrixDenominator_le S hSrhl
  have hk : ((Fintype.card (ι ⊕ Σ t, Fin (d t)) * Fintype.card (τ × ι) : ℕ) : ℝ) ≤ p' * p' := by
    push_cast
    exact mul_le_mul hcardκ hcardρ (Nat.cast_nonneg _) hp'0
  have hm'bound : ((matrixDenominator S * m : ℕ) : ℝ) ≤ Real.exp ((p + 100) ^ 100) := by
    push_cast
    have h1 : ((matrixDenominator S : ℕ) : ℝ) ≤ Real.exp (Hs * (p' * p')) := by
      have h2 : ((matrixDenominator S : ℕ) : ℝ) ≤
          ((⌊Real.exp Hs⌋₊ : ℕ) : ℝ) ^ (Fintype.card (ι ⊕ Σ t, Fin (d t)) * Fintype.card (τ × ι)) := by
        exact_mod_cast hden
      refine h2.trans ?_
      calc ((⌊Real.exp Hs⌋₊ : ℕ) : ℝ) ^ (Fintype.card (ι ⊕ Σ t, Fin (d t)) * Fintype.card (τ × ι))
          ≤ (Real.exp Hs) ^ (Fintype.card (ι ⊕ Σ t, Fin (d t)) * Fintype.card (τ × ι)) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_nonneg _)) _
        _ = Real.exp (((Fintype.card (ι ⊕ Σ t, Fin (d t)) * Fintype.card (τ × ι) : ℕ) : ℝ) * Hs) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (Hs * (p' * p')) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    calc ((matrixDenominator S : ℕ) : ℝ) * (m : ℝ) ≤ Real.exp (Hs * (p' * p')) * Real.exp p :=
          mul_le_mul h1 hmp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (Hs * (p' * p') + p) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have := simul_N3 hp
          rw [← hp'] at this
          simpa [hHs] using this
  refine ⟨(b.baseChange ℝ).equivFun.symm (fun i => (rm S *ᵥ x) (Sum.inl i)),
    (b.baseChange ℝ).equivFun.symm (fun i => (rm S *ᵥ y') (Sum.inl i)),
    matrixDenominator S * m, Nat.mul_pos (matrixDenominator_pos S) hm, hm'bound, ?_, ?_, ?_⟩
  · intro i
    rw [hrepr]
    have hlin : (rm S *ᵥ x) (Sum.inl i) = ∑ u, ((S (Sum.inl i) u : ℚ) : ℝ) * x u := rfl
    rw [hlin]
    have h1 : |∑ u, ((S (Sum.inl i) u : ℚ) : ℝ) * x u| ≤
        ∑ _u : τ × ι, Real.exp Hs * (Real.exp p / θ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hSabs _ _) ((ha u.1 u.2)) (abs_nonneg _) (Real.exp_nonneg _)
    refine h1.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h2 : (Fintype.card (τ × ι) : ℝ) * Real.exp Hs * Real.exp p ≤
        Real.exp ((p + 100) ^ 100) := by
      have h3 : (Fintype.card (τ × ι) : ℝ) ≤ Real.exp p' :=
        hcardρ.trans (by linarith [Real.add_one_le_exp p'])
      calc (Fintype.card (τ × ι) : ℝ) * Real.exp Hs * Real.exp p
          ≤ Real.exp p' * Real.exp Hs * Real.exp p := by gcongr
        _ = Real.exp (p' + Hs + p) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have := simul_N2 hp
          rw [← hp'] at this
          simpa [hHs] using this
    calc (Fintype.card (τ × ι) : ℝ) * (Real.exp Hs * (Real.exp p / θ))
        = ((Fintype.card (τ × ι) : ℝ) * Real.exp Hs * Real.exp p) / θ := by ring
      _ ≤ Real.exp ((p + 100) ^ 100) / θ := div_le_div_of_nonneg_right h2 hθpos.le
  · have hg := real_matrix_denominator_grid S m y' hy'grid
    have hg2 := grid_comp (Sum.inl : ι → ι ⊕ Σ t, Fin (d t)) hg
    have hfun : (fun i => (b.baseChange ℝ).repr ((b.baseChange ℝ).equivFun.symm
        (fun i => (rm S *ᵥ y') (Sum.inl i))) i) = fun i => (rm S *ᵥ y') (Sum.inl i) :=
      funext fun i => hrepr _ i
    rw [hfun]
    exact hg2
  · intro t
    have hS' : bigMatrix B * S * bigMatrix B = bigMatrix B := hS
    have key : ∀ (w₀ : τ × ι → ℝ) (u : ℝ ⊗[ℚ] L), w₀ ∈ rangeR A →
        (∀ i, (b.baseChange ℝ).repr u i = w₀ (t, i)) →
        (b.baseChange ℝ).equivFun.symm (fun i => (rm S *ᵥ w₀) (Sum.inl i)) - u ∈
          (V t).baseChange ℝ := by
      intro w₀ u hw₀ hu
      rw [mem_baseChange_iff b (w t) (hspan t)]
      have := extract_block B S hS' hw₀ t
      convert this using 1
      funext i
      rw [map_sub, Finsupp.sub_apply, hrepr, hu]
    exact ⟨key x (a t) hxR (fun i => rfl), key y' (y t) hyR (fun i => rfl)⟩


/-- the same, with a nonempty subfamily (at most `n + 1` members). -/
theorem exists_small_subfamily_ne {κ : Type*} [Nonempty κ] {V : Type*} [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] (W : κ → Submodule ℚ V) :
    ∃ T : Finset κ, T.Nonempty ∧ T.card ≤ Module.finrank ℚ V + 1 ∧
      (⨅ k ∈ T, W k) = ⨅ k, W k := by
  classical
  obtain ⟨T, h1, h2⟩ := exists_small_subfamily W
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  refine ⟨insert k₀ T, ⟨k₀, Finset.mem_insert_self _ _⟩,
    (Finset.card_insert_le _ _).trans (by omega), ?_⟩
  rw [Finset.iInf_insert, h2]
  exact inf_eq_right.mpr (iInf_le _ k₀)

end CompatAux

end MultilinearJumps.Nilseq

end
