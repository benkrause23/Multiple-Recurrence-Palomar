module

public import MultipleRecurrence.Analysis.LevelSpanning
public import MultipleRecurrence.Analysis.DescentLevelFacts
public import MultipleRecurrence.Analysis.DescentAll
public import MultipleRecurrence.Analysis.DescentDenominators
public import MultipleRecurrence.Analysis.DescentTermination

/-! # The descent over all levels (Theorem 8.1, assembly)

Iterating the one-level lemma `exists_level_spanning` over the levels `0, …, Lv - 1` gives one
outcome of all fresh shifts, marks and trials: a formal vector determines its level, so marks and
trial tables indexed by formal vectors alone are well defined, and a descendant at level `ℓ` sees
only the auxiliary shifts of levels `< ℓ` (source lines 811–824). -/

@[expose] public section

namespace MultilinearJumps.Progression.Levels

open MultilinearJumps.Descent

variable {m : ℕ} {t : ℕ}

open Classical in
/-- The non-terminal descendants (with their slots) at level `ℓ`, inside the finite set `Dset`. -/
noncomputable def parents (b : Fin m → ℤ) (Lv J Rt : ℕ) (Dset : Finset (FormalVec t (Lv * J * 2)))
    (ℓ : ℕ) : Finset (FormalVec t (Lv * J * 2) × Fin m) :=
  (Dset ×ˢ Finset.univ).filter fun x ↦
    (∃ c₀ i₀ p, IsDesc b Lv J Rt c₀ i₀ p x.2 x.1 ∧ p.length = ℓ) ∧ ¬ IsTerminal (m := m) x.1

open Classical in
theorem mem_parents {b : Fin m → ℤ} {Lv J Rt : ℕ} {Dset : Finset (FormalVec t (Lv * J * 2))}
    (hD : ∀ (c₀ : Fin t → Fin 2) (i₀ : Fin m) (p : List (Fin m)) (i : Fin m)
      (c : FormalVec t (Lv * J * 2)), IsDesc b Lv J Rt c₀ i₀ p i c → c ∈ Dset) {ℓ : ℕ}
    {x : FormalVec t (Lv * J * 2) × Fin m} :
    x ∈ parents b Lv J Rt Dset ℓ ↔
      (∃ c₀ i₀ p, IsDesc b Lv J Rt c₀ i₀ p x.2 x.1 ∧ p.length = ℓ) ∧ ¬ IsTerminal (m := m) x.1 := by
  unfold parents
  rw [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨⟨c₀, i₀, p, hc, hl⟩, hnt⟩
    exact ⟨⟨hD c₀ i₀ p _ _ hc, Finset.mem_univ _⟩, ⟨c₀, i₀, p, hc, hl⟩, hnt⟩

open Classical in
theorem parents_card_le (b : Fin m → ℤ) (Lv J Rt : ℕ) (Dset : Finset (FormalVec t (Lv * J * 2)))
    (ℓ : ℕ) : (parents b Lv J Rt Dset ℓ).card ≤ Dset.card * m := by
  unfold parents
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_product]

theorem parents_lt {b : Fin m → ℤ} (hb : Function.Injective b) (hm : 2 ≤ m) {Lv J Rt : ℕ}
    (hLv : 1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + t)⌉₊ ≤ Lv)
    {Dset : Finset (FormalVec t (Lv * J * 2))}
    (hD : ∀ (c₀ : Fin t → Fin 2) (i₀ : Fin m) (p : List (Fin m)) (i : Fin m)
      (c : FormalVec t (Lv * J * 2)), IsDesc b Lv J Rt c₀ i₀ p i c → c ∈ Dset) {ℓ : ℕ}
    {x : FormalVec t (Lv * J * 2) × Fin m} (hx : x ∈ parents b Lv J Rt Dset ℓ) : ℓ < Lv := by
  obtain ⟨⟨c₀, i₀, p, hc, hl⟩, hnt⟩ := (mem_parents hD).1 hx
  by_contra hlt
  exact hnt (desc_terminal_of_level b hb hm hc (hLv.trans (by omega)))

theorem parents_auxLevel {b : Fin m → ℤ} (hb : Function.Injective b) {Lv J Rt : ℕ}
    {Dset : Finset (FormalVec t (Lv * J * 2))}
    (hD : ∀ (c₀ : Fin t → Fin 2) (i₀ : Fin m) (p : List (Fin m)) (i : Fin m)
      (c : FormalVec t (Lv * J * 2)), IsDesc b Lv J Rt c₀ i₀ p i c → c ∈ Dset) {ℓ : ℕ}
    {x : FormalVec t (Lv * J * 2) × Fin m} (hx : x ∈ parents b Lv J Rt Dset ℓ) :
    auxLevel x.1 = ℓ := by
  obtain ⟨⟨c₀, i₀, p, hc, hl⟩, -⟩ := (mem_parents hD).1 hx
  rw [desc_auxLevel b hb hc, hl]

theorem parents_hpar {q : ℕ} [Fact q.Prime] {b : Fin m → ℤ}
    (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q) {Lv J Rt : ℕ}
    {Dset : Finset (FormalVec t (Lv * J * 2))}
    (hD : ∀ (c₀ : Fin t → Fin 2) (i₀ : Fin m) (p : List (Fin m)) (i : Fin m)
      (c : FormalVec t (Lv * J * 2)), IsDesc b Lv J Rt c₀ i₀ p i c → c ∈ Dset) {ℓ : ℕ}
    (hℓ : ℓ < Lv) {x : FormalVec t (Lv * J * 2) × Fin m} (hx : x ∈ parents b Lv J Rt Dset ℓ) :
    ((∀ l, (((x.1.prim l).den : ℕ) : ZMod q) ≠ 0) ∧
      ∀ l, (((x.1.aux l).den : ℕ) : ZMod q) ≠ 0) ∧ ∀ k e, x.1.aux (auxIdx ⟨ℓ, hℓ⟩ k e) = 0 := by
  obtain ⟨⟨c₀, i₀, p, hc, hl⟩, -⟩ := (mem_parents hD).1 hx
  refine ⟨⟨fun l ↦ valSet_den_ne_zero q b hbq Rt _ _ ((desc_coeff_mem b hc).1 l),
    fun l ↦ valSet_den_ne_zero q b hbq Rt _ _ ((desc_coeff_mem b hc).2 l)⟩, fun k e ↦ ?_⟩
  exact desc_aux_fresh b hc ℓ hℓ hl.le k e

theorem child_isDesc (b : Fin m → ℤ) {Lv J Rt : ℕ} {c₀ : Fin t → Fin 2} {i₀ : Fin m}
    {p : List (Fin m)} {i : Fin m} {c : FormalVec t (Lv * J * 2)}
    (hc : IsDesc b Lv J Rt c₀ i₀ p i c) (hnt : ¬ IsTerminal (m := m) c) (hℓ : p.length < Lv)
    {a : Fin m} (hai : a ≠ i) (k : Fin J) (w : Fin Rt) {c' : FormalVec t (Lv * J * 2)}
    (hc' : c' = child b c i a (auxIdx ⟨p.length, hℓ⟩ k 0) (auxIdx ⟨p.length, hℓ⟩ k 1) (w + 1)) :
    IsDesc b Lv J Rt c₀ i₀ (p ++ [a]) a c' := by
  subst hc'
  exact IsDesc.step hc hnt hℓ a hai k (w + 1) (by omega) (by have := w.isLt; omega)

theorem parents_child_auxLevel {b : Fin m → ℤ} (hb : Function.Injective b) {Lv J Rt : ℕ}
    {Dset : Finset (FormalVec t (Lv * J * 2))}
    (hD : ∀ (c₀ : Fin t → Fin 2) (i₀ : Fin m) (p : List (Fin m)) (i : Fin m)
      (c : FormalVec t (Lv * J * 2)), IsDesc b Lv J Rt c₀ i₀ p i c → c ∈ Dset) {ℓ : ℕ}
    (hℓ : ℓ < Lv) {x : FormalVec t (Lv * J * 2) × Fin m} (hx : x ∈ parents b Lv J Rt Dset ℓ)
    {a : Fin m} (hai : a ≠ x.2) (k : Fin J) (w : Fin Rt) {c' : FormalVec t (Lv * J * 2)}
    (hc' : c' = child b x.1 x.2 a (auxIdx ⟨ℓ, hℓ⟩ k 0) (auxIdx ⟨ℓ, hℓ⟩ k 1) (w + 1)) :
    auxLevel c' = ℓ + 1 := by
  obtain ⟨⟨c₀, i₀, p, hc, hl⟩, hnt⟩ := (mem_parents hD).1 hx
  subst hl
  have := child_isDesc b hc hnt hℓ hai k w hc'
  rw [desc_auxLevel b hb this]
  simp

theorem site_eq_of_level {q Lv J : ℕ} [Fact q.Prime] (c : FormalVec t (Lv * J * 2)) (Y : ZMod q)
    (Z : Fin t → ZMod q) (Z₁ Z₂ : Fin (Lv * J * 2) → ZMod q) {n : ℕ} (hc : auxLevel c ≤ n)
    (h : ∀ z, (decodeAux z).1.val < n → Z₁ z = Z₂ z) : site q c Y Z Z₁ = site q c Y Z Z₂ := by
  refine site_congr_aux q c Y Z Z₁ Z₂ fun z hz ↦ h z ?_
  by_contra hlt
  exact hz (aux_eq_zero_of_auxLevel_le c z (hc.trans (not_lt.1 hlt)))

end MultilinearJumps.Progression.Levels

set_option linter.unusedDecidableInType false

namespace MultilinearJumps.Progression

open MultilinearJumps.Descent

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d t : ℕ}
variable {q : ℕ} [Fact q.Prime] {R : Type} [Fintype R] [DecidableEq R]

open Classical in
/-- The descent over all levels (source lines 811–824): one outcome of the shifts, marks and
trials such that every non-terminal descendant has at most `d` trials whose records cover its
site span. -/
theorem exists_descent_outcome (b : Fin m → ℤ) (hb : Function.Injective b) (hm : 2 ≤ m)
    (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q)
    (hd : 1 ≤ d) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y)
    (hh1 : ∀ i y, ∑ u, h i u y = 1) (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e) (T : R → (i : Fin m) → Ω i)
    (L : R → Submodule ℝ (Amb Ω d)) (hL : ∀ e, ∀ v ∈ L e, ∀ a w, w ≠ T e a → v a w = 0)
    {D : ℝ} (hD : 0 < D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    {γ : ℝ} (hγ : 0 < γ) (Q : Finset (R × ZMod q × ZMod q))
    (hQpos : ∀ en ∈ Q, 0 < edgeMass b h π T en)
    (hpruned : ∀ (i : Fin m) (y : ZMod q) (u : Ω i) (W : Submodule ℝ (Amb Ω d)),
      W < siteSpan b T L Q i y u →
      γ * ((q : ℝ)⁻¹ * h i u y) ≤
        ∑ en ∈ Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en ∧
          ¬ dir L en (Sum.inr ⟨i, (y, u)⟩) ≤ W), edgeMass b h π T en)
    {Lv J Rt : ℕ} (hLv : 1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + t)⌉₊ ≤ Lv)
    (hRtq : Rt < q) (hRt : 100 * (d : ℝ) ^ 2 / (γ / (d * D)) ^ 2 ≤ Rt)
    (hJ : ((m * (valSet b Rt Lv).card ^ t *
      (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1)) : ℕ) : ℝ) * (1 / 4) ^ J < 1)
    (Y : ZMod q) (Z : Fin t → ZMod q) (mk0 : (Fin t → Fin 2) → (a : Fin m) → Ω a) :
    ∃ (Zaux : Fin (Lv * J * 2) → ZMod q) (mark : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a)
      (trials : FormalVec t (Lv * J * 2) → Fin m →
        Finset (R × Finset (FormalVec t (Lv * J * 2) × Fin m))),
      (∀ c₀ a, mark (start c₀) a = mk0 c₀ a) ∧
      (∀ c i, (trials c i).card ≤ d) ∧
      (∀ c i, ∀ a ∈ trials c i, ∃ en ∈ Q, en.1 = a.1) ∧
      (∀ c₀ i₀ p i c, IsDesc b Lv J Rt c₀ i₀ p i c → ¬ IsTerminal (m := m) c →
        ∀ a ∈ trials c i, ∀ ch ∈ a.2, IsDesc b Lv J Rt c₀ i₀ (p ++ [ch.2]) ch.2 ch.1) ∧
      (∀ c₀ i₀ p i c, IsDesc b Lv J Rt c₀ i₀ p i c → ¬ IsTerminal (m := m) c →
        siteSpan b T L Q i (site q c Y Z Zaux) (mark c i) ≤
          ⨆ a ∈ trials c i, (L a.1 ⊔ ⨆ ch ∈ a.2,
            siteSpan b T L Q ch.2 (site q ch.1 Y Z Zaux) (mark ch.1 ch.2))) := by
  obtain ⟨Dset, hDcard, hDmem⟩ := card_all_desc_le (t := t) b hb hm Lv J Rt
  have hne : ∀ a : Fin m, Nonempty (Ω a) := fun a ↦ by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := hh1 a 0
    simp [Finset.univ_eq_empty] at this
  obtain ⟨dm⟩ : Nonempty ((a : Fin m) → Ω a) := ⟨fun a ↦ Classical.choice (hne a)⟩
  have hstart : ∀ c₀ c₁ : Fin t → Fin 2, (start (A := Lv * J * 2) c₀ : FormalVec t (Lv * J * 2)) =
      start c₁ → c₀ = c₁ := by
    intro c₀ c₁ hc
    funext l
    have := congrArg (fun c : FormalVec t (Lv * J * 2) ↦ c.prim l) hc
    simp only [start] at this
    exact Fin.ext (by exact_mod_cast this)
  obtain ⟨mk0', hmk0'⟩ : ∃ mk0' : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a,
      ∀ c₀ a, mk0' (start c₀) a = mk0 c₀ a := by
    refine ⟨fun c ↦ if hc : ∃ c₀, start c₀ = c then mk0 hc.choose else dm, fun c₀ a ↦ ?_⟩
    have hex : ∃ c₁, (start c₁ : FormalVec t (Lv * J * 2)) = start c₀ := ⟨c₀, rfl⟩
    simp only [hex, dite_true]
    rw [hstart _ _ hex.choose_spec]
  let par := Levels.parents b Lv J Rt Dset
  have hJℓ : ∀ ℓ, ((par ℓ).card : ℝ) * (1 / 4) ^ J < 1 := by
    intro ℓ
    have hle : (par ℓ).card ≤ m * (valSet b Rt Lv).card ^ t *
        (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1)) := by
      calc (par ℓ).card ≤ Dset.card * m := Levels.parents_card_le b Lv J Rt Dset ℓ
        _ ≤ ((valSet b Rt Lv).card ^ t *
            (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1))) * m :=
          Nat.mul_le_mul_right m hDcard
        _ = _ := by ring
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) hJ
    exact_mod_cast hle
  have key : ∀ n, n ≤ Lv → ∃ (Zacc : Fin (Lv * J * 2) → ZMod q)
      (mks : ℕ → FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a)
      (trs : ℕ → FormalVec t (Lv * J * 2) → Fin m →
        Finset (R × Finset (FormalVec t (Lv * J * 2) × Fin m))),
      (∀ c₀ a, mks 0 (start c₀) a = mk0 c₀ a) ∧
      ∀ ℓ (hℓ : ℓ < Lv), ℓ < n → ∀ p ∈ par ℓ,
        (trs ℓ p.1 p.2).card ≤ d ∧
        (∀ a ∈ trs ℓ p.1 p.2, (∃ en ∈ Q, en.1 = a.1) ∧ ∀ ch ∈ a.2, ch.2 ≠ p.2 ∧
          ∃ (k : Fin J) (w : Fin Rt),
            ch.1 = child b p.1 p.2 ch.2 (auxIdx ⟨ℓ, hℓ⟩ k 0) (auxIdx ⟨ℓ, hℓ⟩ k 1) (w + 1)) ∧
        siteSpan b T L Q p.2 (site q p.1 Y Z Zacc) (mks ℓ p.1 p.2) ≤
          ⨆ a ∈ trs ℓ p.1 p.2, (L a.1 ⊔ ⨆ ch ∈ a.2,
            siteSpan b T L Q ch.2 (site q ch.1 Y Z Zacc) (mks (ℓ + 1) ch.1 ch.2)) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨0, fun _ ↦ mk0', fun _ _ _ ↦ ∅, hmk0', fun ℓ hℓ hl ↦ absurd hl (by omega)⟩
    | succ n ih =>
      intro hn
      have hnl : n < Lv := hn
      obtain ⟨Zacc, mks, trs, h0, hinv⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨Zℓ, mkc, tr, hlev⟩ := exists_level_spanning b hbq hd h hh0 hh1 π hπ0 T L hL hD hπD
        hγ Q hQpos hpruned hRtq hRt n hnl Y Z Zacc (par n)
        (fun p hp ↦ Levels.parents_hpar hbq hDmem hnl hp) (mks n) (hJℓ n)
      refine ⟨updateLevel Zacc ⟨n, hnl⟩ Zℓ, fun k ↦ if k = n + 1 then mkc else mks k,
        fun k ↦ if k = n then tr else trs k, ?_, ?_⟩
      · intro c₀ a
        simpa using h0 c₀ a
      · intro ℓ hℓ hℓn p hp
        rcases Nat.lt_succ_iff_lt_or_eq.1 hℓn with hlt | heq
        · obtain ⟨hc, hrec, hsp⟩ := hinv ℓ hℓ hlt p hp
          have h1 : ¬ ℓ = n := by omega
          have h2 : ¬ ℓ = n + 1 := by omega
          have h3 : ¬ ℓ + 1 = n + 1 := by omega
          simp only [h1, h2, h3, ite_false]
          refine ⟨hc, hrec, ?_⟩
          have hagree : ∀ z, (decodeAux z).1.val < n →
              Zacc z = updateLevel Zacc ⟨n, hnl⟩ Zℓ z := fun z hz ↦
            (updateLevel_of_ne Zacc ⟨n, hnl⟩ Zℓ z (fun H ↦ by
              have := congrArg Fin.val H; simp only at this; omega)).symm
          have hal : auxLevel p.1 = ℓ := Levels.parents_auxLevel hb hDmem hp
          refine le_trans (le_of_eq ?_) (hsp.trans (iSup₂_mono fun a ha ↦
            sup_le_sup_left (iSup₂_mono fun ch hch ↦ le_of_eq ?_) _))
          · rw [Levels.site_eq_of_level p.1 Y Z _ _ (n := n) (by omega) hagree]
          · obtain ⟨_, hch'⟩ := (hrec a ha)
            obtain ⟨hne', k, w, hch1⟩ := hch' ch hch
            have hcl := Levels.parents_child_auxLevel hb hDmem hℓ hp hne' k w hch1
            rw [Levels.site_eq_of_level ch.1 Y Z _ _ (n := n) (by omega) hagree]
        · subst heq
          obtain ⟨hc, hrec, hsp⟩ := hlev p hp
          have h1 : ¬ ℓ = ℓ + 1 := by omega
          simp only [h1, ite_false, ite_true]
          refine ⟨hc, hrec, ?_⟩
          have hagree : ∀ z, (decodeAux z).1.val < ℓ →
              Zacc z = updateLevel Zacc ⟨ℓ, hnl⟩ Zℓ z := fun z hz ↦
            (updateLevel_of_ne Zacc ⟨ℓ, hnl⟩ Zℓ z (fun H ↦ by
              have := congrArg Fin.val H; simp only at this; omega)).symm
          have hal : auxLevel p.1 = ℓ := Levels.parents_auxLevel hb hDmem hp
          rw [← Levels.site_eq_of_level p.1 Y Z _ _ (n := ℓ) hal.le hagree]
          exact hsp
  obtain ⟨Zacc, mks, trs, h0, hinv⟩ := key Lv le_rfl
  refine ⟨Zacc, fun c ↦ mks (auxLevel c) c,
    fun c i ↦ if (c, i) ∈ par (auxLevel c) then trs (auxLevel c) c i else ∅, ?_, ?_, ?_, ?_, ?_⟩
  · intro c₀ a
    change mks (auxLevel (start c₀)) (start c₀) a = _
    rw [auxLevel_start]
    exact h0 c₀ a
  · intro c i
    by_cases hmem : (c, i) ∈ par (auxLevel c)
    · simp only [hmem, ite_true]
      have hl := Levels.parents_lt hb hm hLv hDmem hmem
      exact (hinv _ hl hl _ hmem).1
    · simp [hmem]
  · intro c i a ha
    by_cases hmem : (c, i) ∈ par (auxLevel c)
    · simp only [hmem, ite_true] at ha
      have hl := Levels.parents_lt hb hm hLv hDmem hmem
      exact ((hinv _ hl hl _ hmem).2.1 a ha).1
    · simp [hmem] at ha
  · intro c₀ i₀ p i c hc hnt a ha ch hch
    have hal := desc_auxLevel b hb hc
    have hmem : (c, i) ∈ par (auxLevel c) := by
      rw [hal]
      exact (Levels.mem_parents hDmem).2 ⟨⟨c₀, i₀, p, hc, rfl⟩, hnt⟩
    simp only [hmem, ite_true] at ha
    have hl := Levels.parents_lt hb hm hLv hDmem hmem
    obtain ⟨hne', k, w, hch1⟩ := ((hinv _ hl hl _ hmem).2.1 a ha).2 ch hch
    have hl' : p.length < Lv := hal ▸ hl
    refine Levels.child_isDesc b hc hnt hl' hne' k w ?_
    rw [hch1]
    simp only [hal]
  · intro c₀ i₀ p i c hc hnt
    have hal := desc_auxLevel b hb hc
    have hmem : (c, i) ∈ par (auxLevel c) := by
      rw [hal]
      exact (Levels.mem_parents hDmem).2 ⟨⟨c₀, i₀, p, hc, rfl⟩, hnt⟩
    have hl := Levels.parents_lt hb hm hLv hDmem hmem
    obtain ⟨-, hrec, hsp⟩ := hinv _ hl hl _ hmem
    simp only [hmem, ite_true]
    refine hsp.trans (le_of_eq ?_)
    refine iSup_congr fun a ↦ iSup_congr fun ha ↦ ?_
    congr 1
    refine iSup_congr fun ch ↦ iSup_congr fun hch ↦ ?_
    obtain ⟨hne', k, w, hch1⟩ := (hrec a ha).2 ch hch
    have hcl := Levels.parents_child_auxLevel hb hDmem hl hmem hne' k w hch1
    change _ = siteSpan b T L Q ch.2 (site q ch.1 Y Z Zacc) (mks (auxLevel ch.1) ch.1 ch.2)
    rw [hcl]

end MultilinearJumps.Progression

end
