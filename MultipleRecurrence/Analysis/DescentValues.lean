module

public import MultipleRecurrence.Analysis.FormalDescent
public import MultipleRecurrence.Analysis.DescentTree
public import MultipleRecurrence.Analysis.DescentFactors
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.Ring

/-! # Freshness and coefficient values of descendants

The fresh pair of the current level is untouched at a descendant, every coefficient of a level-`ℓ`
descendant lies in `valSet b R ℓ`, and `valSet b R ℓ` has at most
`(2 + m² (R+1)) (m³+1)^ℓ` elements (source lines 808–828). -/

@[expose] public section

open scoped Pointwise

namespace MultilinearJumps.Descent

variable {t m : ℕ}

namespace Values

theorem auxIdx_inj {L J : ℕ} {ℓ ℓ' : Fin L} {k k' : Fin J} {e e' : Fin 2}
    (h : auxIdx ℓ k e = auxIdx ℓ' k' e') : ℓ = ℓ' ∧ k = k' ∧ e = e' := by
  have h' := finProdFinEquiv.injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have h1' := finProdFinEquiv.injective h1
  simp only [Prod.mk.injEq] at h1'
  exact ⟨h1'.1, h1'.2, h2⟩

end Values

theorem desc_aux_fresh (b : Fin m → ℤ) {L J R : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m}
    {p : List (Fin m)} {i : Fin m} {c : FormalVec t (L * J * 2)}
    (hc : IsDesc b L J R c₀ i₀ p i c) (ℓ : ℕ) (hℓ : ℓ < L) (hpℓ : p.length ≤ ℓ) (k : Fin J)
    (e : Fin 2) : c.aux (auxIdx ⟨ℓ, hℓ⟩ k e) = 0 := by
  induction hc generalizing ℓ with
  | start => simp [start]
  | @step p i c hc hnt hpl a hai k' v hv1 hvR ih =>
    have hlt : p.length < ℓ := by simpa using hpℓ
    have h0 := ih ℓ hℓ hlt.le
    have n1 : auxIdx ⟨ℓ, hℓ⟩ k e ≠ auxIdx ⟨p.length, hpl⟩ k' 0 := fun h =>
      absurd (congrArg Fin.val (Values.auxIdx_inj h).1) (by simp; omega)
    have n2 : auxIdx ⟨ℓ, hℓ⟩ k e ≠ auxIdx ⟨p.length, hpl⟩ k' 1 := fun h =>
      absurd (congrArg Fin.val (Values.auxIdx_inj h).1) (by simp; omega)
    simp [child, h0, n1, n2]

theorem desc_coeff_mem (b : Fin m → ℤ) {L J R : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m}
    {p : List (Fin m)} {i : Fin m} {c : FormalVec t (L * J * 2)}
    (hc : IsDesc b L J R c₀ i₀ p i c) :
    (∀ l, c.prim l ∈ valSet b R p.length) ∧ ∀ l, c.aux l ∈ valSet b R p.length := by
  have one_mem : ∀ n, (1 : ℚ) ∈ factorProds b n := by
    intro n
    induction n with
    | zero => simp [factorProds]
    | succ n ih => simp only [factorProds]; exact Finset.mem_union_left _ ih
  have init_mem : ∀ x ∈ initVals b R, ∀ n, x ∈ valSet b R n := by
    intro x hx n
    have := Finset.mul_mem_mul hx (one_mem n)
    simpa [valSet] using this
  have step_mem : ∀ n x f, x ∈ valSet b R n → f ∈ allFactors b → x * f ∈ valSet b R (n + 1) := by
    intro n x f hx hf
    simp only [valSet] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.1 hx
    rw [mul_assoc]
    refine Finset.mem_mul.2 ⟨y, hy, z * f, ?_, rfl⟩
    simp only [factorProds]
    exact Finset.mem_union_right _ (Finset.mul_mem_mul hz hf)
  have fac_mem : ∀ i a f, f ∈ factorSet b i a → f ∈ allFactors b := by
    intro i a f hf
    simp only [allFactors, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, a, hf⟩
  induction hc with
  | start =>
    refine ⟨fun l => ?_, fun l => ?_⟩
    · apply init_mem
      simp only [start, initVals]
      have : ((((c₀ l : Fin 2) : ℕ)) : ℚ) = 0 ∨ ((((c₀ l : Fin 2) : ℕ)) : ℚ) = 1 := by
        have h := (c₀ l).isLt
        have h' : ((c₀ l : Fin 2) : ℕ) = 0 ∨ ((c₀ l : Fin 2) : ℕ) = 1 := by omega
        rcases h' with h' | h' <;> simp [h']
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl this
    · apply init_mem
      simp [start, initVals]
  | @step p i c hc hnt hpl a hai k v hv1 hvR ih =>
    obtain ⟨ihp, iha⟩ := ih
    refine ⟨fun l => ?_, fun l => ?_⟩
    · obtain ⟨f, hf, he⟩ := child_prim_mem b c i a (auxIdx ⟨p.length, hpl⟩ k 0)
        (auxIdx ⟨p.length, hpl⟩ k 1) v l
      rw [he, List.length_append, List.length_singleton]
      exact step_mem _ _ _ (ihp l) (fac_mem i a f hf)
    · rw [List.length_append, List.length_singleton]
      by_cases h1 : l = auxIdx ⟨p.length, hpl⟩ k 0
      · subst h1
        have hf0 := desc_aux_fresh b hc p.length hpl le_rfl k 0
        have hne : auxIdx ⟨p.length, hpl⟩ k 0 ≠ auxIdx ⟨p.length, hpl⟩ k 1 := by
          intro h
          have := (Values.auxIdx_inj h).2.2
          exact absurd this (by decide)
        apply init_mem
        simp only [child, hf0, zero_mul, zero_add, ↓reduceIte, hne, add_zero, initVals]
        refine Finset.mem_union_right _ ?_
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_Icc]
        exact ⟨i, a, 1, ⟨by omega, by omega⟩, by simp⟩
      · by_cases h2 : l = auxIdx ⟨p.length, hpl⟩ k 1
        · subst h2
          have hf0 := desc_aux_fresh b hc p.length hpl le_rfl k 1
          apply init_mem
          simp only [child, hf0, zero_mul, zero_add, ↓reduceIte, h1, initVals]
          refine Finset.mem_union_right _ ?_
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_Icc]
          exact ⟨i, a, v, ⟨by omega, hvR⟩, rfl⟩
        · obtain ⟨f, hf, he⟩ := child_aux_mem b c i a (auxIdx ⟨p.length, hpl⟩ k 0)
            (auxIdx ⟨p.length, hpl⟩ k 1) v l h1 h2
          rw [he]
          exact step_mem _ _ _ (iha l) (fac_mem i a f hf)

theorem card_valSet_le (b : Fin m → ℤ) (R ℓ : ℕ) :
    (valSet b R ℓ).card ≤ (2 + m ^ 2 * (R + 1)) * (m ^ 3 + 1) ^ ℓ := by
  have hfs : ∀ i a, (factorSet b i a).card ≤ m := by
    intro i a
    unfold factorSet
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.univ.erase i)
      (f := fun a' ↦ 1 - ((b a - b i : ℤ) : ℚ) / ((b a' - b i : ℤ) : ℚ))
    have h2 : (Finset.univ.erase i).card = m - 1 := by simp
    have : 0 < m := Fin.pos i
    omega
  have haf : (allFactors b).card ≤ m ^ 3 := by
    unfold allFactors
    refine (Finset.card_biUnion_le_card_mul _ _ (m ^ 2) fun i _ => ?_).trans
      (by simp [pow_succ, mul_assoc])
    exact (Finset.card_biUnion_le_card_mul _ _ m fun a _ => hfs i a).trans
      (by simp [sq])
  have hfp : ∀ n, (factorProds b n).card ≤ (m ^ 3 + 1) ^ n := by
    intro n
    induction n with
    | zero => simp [factorProds]
    | succ n ih =>
      simp only [factorProds]
      refine (Finset.card_union_le _ _).trans ?_
      have := Finset.card_mul_le (s := factorProds b n) (t := allFactors b)
      have h5 : (factorProds b n).card + (factorProds b n * allFactors b).card ≤
          (m ^ 3 + 1) ^ n + (m ^ 3 + 1) ^ n * m ^ 3 :=
        add_le_add ih (this.trans (Nat.mul_le_mul ih haf))
      have h6 : (m ^ 3 + 1) ^ n + (m ^ 3 + 1) ^ n * m ^ 3 = (m ^ 3 + 1) ^ (n + 1) := by ring
      omega
  have hiv : (initVals b R).card ≤ 2 + m ^ 2 * (R + 1) := by
    unfold initVals
    refine (Finset.card_union_le _ _).trans ?_
    have h2 : ({0, 1} : Finset ℚ).card ≤ 2 := Finset.card_le_two
    have h3 : (Finset.univ.biUnion fun i : Fin m ↦ Finset.univ.biUnion fun a : Fin m ↦
        (Finset.Icc 0 R).image fun v : ℕ ↦ ((b a - b i : ℤ) : ℚ) * (v : ℚ)).card
        ≤ m ^ 2 * (R + 1) := by
      refine (Finset.card_biUnion_le_card_mul _ _ (m * (R + 1)) fun i _ => ?_).trans
        (by simp [sq, mul_assoc])
      refine (Finset.card_biUnion_le_card_mul _ _ (R + 1) fun a _ => ?_).trans (by simp)
      exact Finset.card_image_le.trans (by simp)
    omega
  unfold valSet
  exact (Finset.card_mul_le).trans (Nat.mul_le_mul hiv (hfp ℓ))

end MultilinearJumps.Descent

end
