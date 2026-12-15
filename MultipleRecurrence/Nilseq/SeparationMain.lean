module

public import MultipleRecurrence.Nilseq.SeparationCommon
public import MultipleRecurrence.Nilseq.SeparationVisible
public import MultipleRecurrence.Nilseq.SeparationPoly
public import MultipleRecurrence.Nilseq.LabelExt

/-! # Property N4 layer: Step 3, the separation argument

`n4_separation_argument` (`NS/n:sep#separation-argument`, source lines 329-333).  Suppose
`L_e ⊆ Σ_j L_{e_j}` for records with the gaps of the statement.  By duality (`iInf_ext_le`)
`⋂_j U_j^{ext} ⊆ U_e^{ext}` on the union `Λ*` of the labels; the common splitting of `q_{Λ*}` into
`⋂_j U_j^{ext}` at the sides `(N, 2^{k'}, 2^{k'})`, `k' = k_e + G` (`sep_common`) projects to a
splitting into `U_e` there; by uniqueness (`compat_unique`) its normal representative is the one
of the record, which is small at the earlier sides (`sep_contradiction`), contradicting
visibility. -/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace W72A

theorem sides_zero (N T : ℕ) : sides N T 0 = (N : ℝ) := rfl
theorem sides_one (N T : ℕ) : sides N T 1 = (T : ℝ) := rfl
theorem sides_two (N T : ℕ) : sides N T 2 = (T : ℝ) := rfl

theorem sides_pos {N k : ℕ} (hN : 2 ^ k ≤ N) (k' : ℕ) : ∀ i, 0 < sides N (2 ^ k') i := by
  have hN0 : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos k) hN
  intro i
  fin_cases i
  · simpa [sides_zero] using hN0
  · simp [sides_one]
  · simp [sides_two]

theorem sides_mono {N k k' : ℕ} (h : k ≤ k') : ∀ i, sides N (2 ^ k) i ≤ sides N (2 ^ k') i := by
  intro i
  fin_cases i
  · simp [sides_zero]
  · simp only [Fin.mk_one, sides_one]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) h
  · simp only [Fin.reduceFinMk, sides_two]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) h

theorem sides_ge {N k k' : ℕ} {x : ℝ} (hx : Real.exp x ≤ 2 ^ k) (hkk' : k ≤ k') (hN : 2 ^ k ≤ N) :
    ∀ i, Real.exp x ≤ sides N (2 ^ k') i := by
  intro i
  have h1 : (2 : ℝ) ^ k ≤ ((2 ^ k' : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hkk'
  have h2 : (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hN
  fin_cases i
  · simpa [sides_zero] using hx.trans h2
  · simpa [sides_one] using hx.trans h1
  · simpa [sides_two] using hx.trans h1

theorem card_union_le_aux {Λ : Type} [DecidableEq Λ] {ι : Type} [Fintype ι] (Λe : Finset Λ)
    (Λk : ι → Finset Λ) (m : ℕ) (hk : ∀ j, (Λk j).card ≤ m) (he : Λe.card ≤ m) :
    (Λe ∪ Finset.univ.biUnion Λk).card ≤ m * (Fintype.card ι + 1) := by
  calc (Λe ∪ Finset.univ.biUnion Λk).card ≤ Λe.card + (Finset.univ.biUnion Λk).card :=
        Finset.card_union_le _ _
    _ ≤ m + ∑ j : ι, (Λk j).card := add_le_add he Finset.card_biUnion_le
    _ ≤ m + ∑ _j : ι, m := add_le_add le_rfl (Finset.sum_le_sum fun j _ => hk j)
    _ = m * (Fintype.card ι + 1) := by simp [mul_add, mul_comm]; ring

end W72A

open W72A in
/-- `NS/n:sep#separation-argument`: purely algebraic. Gaps `k_e ≥ (2+t+M)^C`, `k_{e_j} ≥ k_e + (2+t+M)^C`
force `L_e ⊄ Σ_j L_{e_j}`; `C` depends on `s, m` only (the union of the labels has at most `m(M+1)` elements).
`t` bounds the complexity of the label models and the splittings. -/
theorem n4_separation_argument (s m : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (M : Λ → LabelModel s) (d : ℕ) (P : Padding M d) (t : ℝ),
      2 ≤ t → (∀ ℓ, (M ℓ).D.GeometryComplexityLE t) → (∀ ℓ, Fintype.card (Idx s × Fin ((M ℓ).dim)) ≤ d) →
      ∀ (N : ℕ) (Mn : ℕ) (e : Witness M N t) (es : Fin Mn → Witness M N t),
        (∀ w ∈ Set.range es ∪ {e}, w.Λe.card ≤ m) →
        (2 + t + Mn) ^ C ≤ (e.k : ℝ) → (∀ j, (e.k : ℝ) + (2 + t + Mn) ^ C ≤ (es j).k) →
        (∀ j, 2 ^ (es j).k ≤ N) → 2 ^ e.k ≤ N →
        ¬ annihilator M P e.U ≤ ⨆ j, annihilator M P (es j).U := by
  obtain ⟨Cs, hCs, hcom⟩ := sep_common s
  obtain ⟨Cc, hCc, hcon⟩ := sep_contradiction s
  obtain ⟨C, hC2, hpoly⟩ := exists_const m Cs Cc
  refine ⟨C, hC2, ?_⟩
  intro Λ _ _ M d P t ht2 hgeo hd N Mn e es hcard hek hgap hesN heN hann
  have _ := hd
  classical
  -- the constants
  set X : ℝ := 2 + t + Mn with hX
  have hX4 : 4 ≤ X := by
    have : (0 : ℝ) ≤ Mn := Nat.cast_nonneg Mn
    linarith
  have hX2 : 2 ≤ X := by linarith
  have htX : t ≤ X := by
    have : (0 : ℝ) ≤ Mn := Nat.cast_nonneg Mn
    linarith
  have hMX : (Mn : ℝ) + 1 ≤ X := by linarith
  set p : ℝ := pA m X with hp
  set p1 : ℝ := pB m X with hp1
  set Pv : ℝ := pP m Cs X with hPv
  set Wv : ℝ := pW m Cs Cc X with hWv
  have hp1def : p1 = (p + 2) ^ 2 := rfl
  have hPvdef : Pv = (p1 + Cs) ^ Cs := rfl
  have hWvdef : Wv = (p1 + Pv + Cc) ^ Cc := rfl
  have hXp : X ≤ p := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    calc X = 1 * 1 * X := by ring
      _ ≤ ((m : ℝ) + 1) * X * X := by
          apply mul_le_mul (mul_le_mul h1 (by linarith) (by norm_num) (by positivity)) (le_refl X)
            (by linarith) (by positivity)
  have hp0 : 0 ≤ p := by linarith
  have htp : t ≤ p := htX.trans hXp
  have hp1p : p ≤ p1 := by
    have : p ≤ (p + 2) ^ 2 := by nlinarith
    exact this
  have hp10 : 0 ≤ p1 := hp0.trans hp1p
  have hPv0 : 0 ≤ Pv := by
    rw [hPvdef]; exact pow_nonneg (by have : (0 : ℝ) ≤ Cs := Nat.cast_nonneg _; linarith) _
  have hpC : p1 ≤ p1 + Pv := by linarith
  have hPvC : Pv ≤ p1 + Pv := by linarith
  have hWge : p1 + Pv ≤ Wv := by
    have := TauAux.le_bd' (q := p1 + Pv) (by linarith) (C := Cc) (by omega)
    exact this
  have hW0 : 0 ≤ Wv := by linarith
  have hR : 2 * X + 6 * Wv + 3 ≤ X ^ C := hpoly X hX2
  set Z : ℝ := t + Wv + Pv + (p1 + Pv) + 1 with hZ
  set G : ℕ := ⌈2 * Z⌉₊ with hG
  have hZ0 : 0 ≤ Z := by linarith
  have hGZ : 2 * Z ≤ (G : ℝ) := Nat.le_ceil _
  have hGlt : (G : ℝ) < 2 * Z + 1 := Nat.ceil_lt_add_one (by linarith)
  have hZW : 2 * Z + 1 ≤ X ^ C := by nlinarith
  -- the sides
  set k' : ℕ := e.k + G with hk'
  have hek2 : 2 * Wv ≤ (e.k : ℝ) := by nlinarith
  have hekW : Real.exp Wv ≤ 2 ^ e.k := exp_le_two_pow hek2
  have hk'j : ∀ j, k' ≤ (es j).k := by
    intro j
    have h1 := hgap j
    have : ((e.k + G : ℕ) : ℝ) < (es j).k := by
      push_cast
      linarith
    exact_mod_cast this.le
  have hApos' := sides_pos heN k'
  have hApos := sides_pos heN e.k
  have hle_j : ∀ j i, sides N (2 ^ k') i ≤ sides N (2 ^ (es j).k) i := fun j => sides_mono (hk'j j)
  -- the union of the labels
  set Λs : Finset Λ := e.Λe ∪ Finset.univ.biUnion (fun j => (es j).Λe) with hΛs
  have he : e.Λe ⊆ Λs := Finset.subset_union_left
  have hk : ∀ j, (es j).Λe ⊆ Λs := fun j =>
    (Finset.subset_biUnion_of_mem (fun j => (es j).Λe) (Finset.mem_univ j)).trans
      Finset.subset_union_right
  have hcardE : e.Λe.card ≤ m := hcard e (Or.inr rfl)
  have hcardj : ∀ j, (es j).Λe.card ≤ m := fun j => hcard (es j) (Or.inl ⟨j, rfl⟩)
  have hΛcard : (Λs.card : ℝ) ≤ p := by
    have h1 := card_union_le_aux e.Λe (fun j => (es j).Λe) m hcardj hcardE
    rw [Fintype.card_fin] at h1
    have h2 : (Λs.card : ℝ) ≤ (m : ℝ) * ((Mn : ℝ) + 1) := by exact_mod_cast h1
    refine h2.trans ?_
    calc (m : ℝ) * ((Mn : ℝ) + 1) ≤ (m : ℝ) * X := mul_le_mul_of_nonneg_left hMX (Nat.cast_nonneg m)
      _ ≤ ((m : ℝ) + 1) * X * X := by
          have : (1 : ℝ) ≤ X := by linarith
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (by linarith : (0 : ℝ) ≤ X))
            (sub_nonneg.mpr this), sq_nonneg X]
  have hΛcardE : (e.Λe.card : ℝ) ≤ p := by
    have : (e.Λe.card : ℝ) ≤ (Λs.card : ℝ) := by exact_mod_cast Finset.card_le_card he
    exact this.trans hΛcard
  have hgeo' : ∀ ℓ, (M ℓ).D.GeometryComplexityLE p := fun ℓ =>
    RationalFilteredNilmanifold.GeometryComplexityLE.mono (M ℓ).D (hgeo ℓ) htp
  -- the common splitting at `A'`
  have hA'P : ∀ i, Real.exp Pv ≤ sides N (2 ^ k') i := by
    refine sides_ge ?_ (Nat.le_add_right e.k G) heN
    exact (Real.exp_le_exp.mpr (by linarith)).trans hekW
  obtain ⟨m', hm'0, hm'le, ⟨Sp⟩⟩ := hcom M p hp0 hgeo' Λs hΛcard (κ := Fin Mn) (fun j => (es j).Λe) hk
    (fun j => (es j).U) (fun j => heightLE_mono (es j).height htp) (sides N (2 ^ k')) hA'P
    (fun j => (es j).m) (fun j => ⟨(es j).m_pos, (es j).m_le.trans (Real.exp_le_exp.mpr htp)⟩)
    (fun j => ⟨splitRelax hApos' (Real.exp_le_exp.mpr htp)
      (splitMonoSides (A := sides N (2 ^ (es j).k)) (A' := sides N (2 ^ k')) hApos' (hle_j j)
        (es j).Sp)⟩)
  -- project to the labels of `e`
  have hhann : annihilator M P e.U ≤ ⨆ j, annihilator M P (es j).U := hann
  have Sp_r := splitRestrict M he e.U _
    (fun α => iInf_ext_le M P he hk e.U (fun j => (es j).U) hhann α) Sp
  -- the contradiction at the sides of `e`
  have hbC : BasisControlled (piModel M e.Λe).basis (p1 + Pv) :=
    TauAux.basisControlled_mono (basisControlled_pi M e.Λe hp0 hΛcardE hgeo') hpC
  have htpC : t ≤ p1 + Pv := htp.trans (hp1p.trans hpC)
  have hUC : e.U.HeightLE (piModel M e.Λe).basis (p1 + Pv) := heightLE_mono e.height htpC
  have hAe : ∀ i, Real.exp ((p1 + Pv + Cc) ^ Cc) ≤ sides N (2 ^ e.k) i :=
    sides_ge (x := Wv) hekW le_rfl heN
  have hrat : ∀ i, i ≠ 0 → sides N (2 ^ e.k) i * Real.exp Z ≤ sides N (2 ^ k') i := by
    intro i hi
    have hexpZ : Real.exp Z ≤ 2 ^ G := exp_le_two_pow hGZ
    have hpow : ((2 ^ k' : ℕ) : ℝ) = ((2 ^ e.k : ℕ) : ℝ) * 2 ^ G := by
      simp [hk', pow_add]
    fin_cases i
    · exact absurd rfl hi
    · simp only [Fin.mk_one, sides_one]
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hexpZ (by positivity)
    · simp only [Fin.reduceFinMk, sides_two]
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hexpZ (by positivity)
  exact hcon (F := (piModel M e.Λe).filtration) (b := (piModel M e.Λe).basis) (p1 + Pv)
    (by linarith) hbC e.U hUC t Pv (by linarith) htpC hPv0 hPvC (sides N (2 ^ e.k))
    (sides N (2 ^ k')) Z hAe (sides_mono (Nat.le_add_right e.k G)) hrat (le_of_eq hZ.symm)
    (qpi M e.Λe) (qpi_normalized M e.Λe) e.m m' e.Sp Sp_r e.m_le hm'le e.m_pos hm'0 e.E' e.tau
    (by rw [Real.exp_neg]; exact e.visible)

end MultilinearJumps.Nilseq

end
