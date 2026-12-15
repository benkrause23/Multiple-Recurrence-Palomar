module

public import MultipleRecurrence.Analysis.LevelSpanningSites
public import MultipleRecurrence.Analysis.LevelSpanningBatch
public import MultipleRecurrence.Analysis.LevelOutcome

/-! # The level space of the descent (Theorem 8.1)

The table of one level: one entry for every (child formal vector, slot) pair arising from a parent,
a batch and a trial, and one acceptance entry for every (parent, batch, trial) (source lines
814–821).  Entries of different trials of one batch at one parent are distinct, and so are the
entries of different batches. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Progression.Level

open MultilinearJumps.Descent

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d t : ℕ}
variable {q : ℕ} [Fact q.Prime] {R : Type} [Fintype R] [DecidableEq R]
variable {Lv J : ℕ}

/-- The child in slot `a` of the parent `p` for batch `k` and trial `w` (common difference
`npar + Z'_k + (w+1) Z''_k`). -/
def cv (b : Fin m → ℤ) (ℓ : Fin Lv) (p : FormalVec t (Lv * J * 2) × Fin m) (a : Fin m)
    (k : Fin J) {Rt : ℕ} (w : Fin Rt) : FormalVec t (Lv * J * 2) :=
  child b p.1 p.2 a (auxIdx ℓ k 0) (auxIdx ℓ k 1) (w + 1)

open Classical in
/-- All (child formal vector, slot) pairs of the parents `par`. -/
noncomputable def childSet (b : Fin m → ℤ) (ℓ : Fin Lv)
    (par : Finset (FormalVec t (Lv * J * 2) × Fin m)) (Rt : ℕ) :
    Finset (FormalVec t (Lv * J * 2) × Fin m) :=
  (par ×ˢ (Finset.univ : Finset (Fin J × Fin Rt × Fin m))).image
    fun x ↦ (cv b ℓ x.1 x.2.2.2 x.2.1 x.2.2.1, x.2.2.2)

theorem cv_mem_childSet (b : Fin m → ℤ) (ℓ : Fin Lv)
    (par : Finset (FormalVec t (Lv * J * 2) × Fin m)) (Rt : ℕ)
    (p : FormalVec t (Lv * J * 2) × Fin m) (hp : p ∈ par) (a : Fin m) (k : Fin J) (w : Fin Rt) :
    (cv b ℓ p a k w, a) ∈ childSet b ℓ par Rt := by
  classical
  unfold childSet
  exact Finset.mem_image.2 ⟨(p, k, w, a), Finset.mem_product.2 ⟨hp, Finset.mem_univ _⟩, rfl⟩

/-- The index type of the level table. -/
abbrev Ix (b : Fin m → ℤ) (ℓ : Fin Lv) (par : Finset (FormalVec t (Lv * J * 2) × Fin m))
    (Rt : ℕ) : Type :=
  {c // c ∈ childSet b ℓ par Rt} ⊕ ({p // p ∈ par} × Fin J × Fin Rt)

/-- The table entry of slot `a` of trial `w` of batch `k` at the parent `P`: the acceptance entry
for the parent's own slot, the child's entry otherwise. -/
def eX (b : Fin m → ℤ) (ℓ : Fin Lv) (par : Finset (FormalVec t (Lv * J * 2) × Fin m)) (Rt : ℕ)
    (P : {p // p ∈ par}) (k : Fin J) (w : Fin Rt) (a : Fin m) : Ix b ℓ par Rt :=
  if a = P.1.2 then Sum.inr (P, k, w)
  else Sum.inl ⟨(cv b ℓ P.1 a k w, a), cv_mem_childSet b ℓ par Rt P.1 P.2 a k w⟩

theorem cv_aux_k (b : Fin m → ℤ) (ℓ : Fin Lv) (p : FormalVec t (Lv * J * 2) × Fin m)
    (hp : FreshAt p.1 ℓ) (a : Fin m) (k : Fin J) {Rt : ℕ} (w : Fin Rt) (k' : Fin J) (e' : Fin 2) :
    (cv b ℓ p a k w).aux (auxIdx ℓ k' e') =
      if k' = k then (if e' = 0 then ((b a - b p.2 : ℤ) : ℚ)
        else ((b a - b p.2 : ℤ) : ℚ) * ((w : ℕ) + 1 : ℕ)) else 0 :=
  child_aux_auxIdx b p.1 ℓ hp p.2 a k _ k' e'

theorem cv_injective (b : Fin m → ℤ) (hb : ∀ a i, a ≠ i → b a ≠ b i) (ℓ : Fin Lv)
    (p : FormalVec t (Lv * J * 2) × Fin m) (hp : FreshAt p.1 ℓ) (a : Fin m) (hai : a ≠ p.2)
    (k k' : Fin J) {Rt : ℕ} (w w' : Fin Rt) (h : cv b ℓ p a k w = cv b ℓ p a k' w') :
    k = k' ∧ w = w' := by
  have hβ : ((b a - b p.2 : ℤ) : ℚ) ≠ 0 := by
    have := sub_ne_zero.2 (hb a p.2 hai)
    exact_mod_cast this
  have h1 := congrArg (fun c ↦ c.aux (auxIdx ℓ k 0)) h
  simp only [cv_aux_k b ℓ p hp a k w k 0, cv_aux_k b ℓ p hp a k' w' k 0] at h1
  have hk : k = k' := by
    by_contra hk
    simp only [ite_true, hk, ite_false] at h1
    exact hβ h1
  subst hk
  have h2 := congrArg (fun c ↦ c.aux (auxIdx ℓ k 1)) h
  simp only [cv_aux_k b ℓ p hp a k w k 1, cv_aux_k b ℓ p hp a k w' k 1] at h2
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [ite_true, h10, ite_false] at h2
  refine ⟨rfl, ?_⟩
  have h3 := mul_left_cancel₀ hβ h2
  have h4 : (w : ℕ) = w' := by exact_mod_cast Nat.succ_injective (by exact_mod_cast h3)
  exact Fin.ext h4

theorem eX_injective (b : Fin m → ℤ) (hb : ∀ a i, a ≠ i → b a ≠ b i) (ℓ : Fin Lv)
    (par : Finset (FormalVec t (Lv * J * 2) × Fin m)) (Rt : ℕ)
    (hpar : ∀ p ∈ par, FreshAt p.1 ℓ) (P : {p // p ∈ par}) (k k' : Fin J) (w w' : Fin Rt)
    (a a' : Fin m) (h : eX b ℓ par Rt P k w a = eX b ℓ par Rt P k' w' a') :
    k = k' ∧ w = w' ∧ a = a' := by
  unfold eX at h
  by_cases ha : a = P.1.2 <;> by_cases ha' : a' = P.1.2
  · simp only [ha, ha', ite_true, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨h.1, h.2, ha.trans ha'.symm⟩
  · simp [ha, ha'] at h
  · simp [ha, ha'] at h
  · simp only [ha, ha', ite_false, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    obtain ⟨hk, hw⟩ := cv_injective b hb ℓ P.1 (hpar P.1 P.2) a ha k k' w w' h1
    exact ⟨hk, hw, rfl⟩

section Kernel

variable (dm : (a : Fin m) → Ω a) (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ)
  (π : R → ℝ) (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d))
  (Q : Finset (R × ZMod q × ZMod q)) (D : ℝ) (mk : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a)
  (Y : ZMod q) (Z : Fin t → ZMod q) (Zold : Fin (Lv * J * 2) → ZMod q) (ℓ : Fin Lv)
  (par : Finset (FormalVec t (Lv * J * 2) × Fin m)) (Rt : ℕ)

/-- The law of a table entry as a function of the level's fresh shifts `ω`: the mark of the child's
site for a child entry, the acceptance draws at the batch's common difference for an acceptance
entry. -/
noncomputable def kap : Ix b ℓ par Rt → (Fin J → ZMod q × ZMod q) → TrialRand Ω R d → ℝ
  | Sum.inl c, ω, s => markK dm h c.1.2 (site q c.1.1 Y Z (updateLevel Zold ℓ ω)) s
  | Sum.inr (P, k, w), ω, s =>
    accK dm b h π T L Q D P.1.2 (site q P.1.1 Y Z Zold) (mk P.1.1 P.1.2)
      (npar q b P.1.1 P.1.2 Z Zold + (ω k).1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * (ω k).2) s

theorem kap_eX (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q)
    (hpar : ∀ p ∈ par, ((∀ l, (((p.1.prim l).den : ℕ) : ZMod q) ≠ 0) ∧
      ∀ l, (((p.1.aux l).den : ℕ) : ZMod q) ≠ 0) ∧ FreshAt p.1 ℓ)
    (P : {p // p ∈ par}) (k : Fin J) (w : Fin Rt) (a : Fin m)
    (ω : Fin J → ZMod q × ZMod q) :
    kap dm b h π T L Q D mk Y Z Zold ℓ par Rt (eX b ℓ par Rt P k w a) ω =
      coordK dm b h π T L Q D P.1.2 (site q P.1.1 Y Z Zold) (mk P.1.1 P.1.2) a
        (npar q b P.1.1 P.1.2 Z Zold + (ω k).1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * (ω k).2) := by
  funext s
  by_cases ha : a = P.1.2
  · simp [eX, ha, kap, coordK]
  · have hc := site_child_level q b hbq ℓ P.1.1 (hpar P.1 P.2).2 (hpar P.1 P.2).1 P.1.2 a ha k w Y Z
      Zold ω
    simp only [eX, ha, ↓reduceIte, kap, coordK, cv]
    rw [hc]

theorem kap_nonneg (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1)
    (hπ0 : ∀ e, 0 ≤ π e) (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (x : Ix b ℓ par Rt) (ω : Fin J → ZMod q × ZMod q) (s : TrialRand Ω R d) :
    0 ≤ kap dm b h π T L Q D mk Y Z Zold ℓ par Rt x ω s := by
  rcases x with c | ⟨P, k, w⟩
  · exact markK_nonneg dm h hh0 _ _ s
  · exact accK_nonneg dm b h π T L Q hh0 hh1 hπ0 hD hπD _ _ _ _ s

theorem sum_kap (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1)
    (hπ0 : ∀ e, 0 ≤ π e) (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (x : Ix b ℓ par Rt) (ω : Fin J → ZMod q × ZMod q) :
    ∑ s : TrialRand Ω R d, kap dm b h π T L Q D mk Y Z Zold ℓ par Rt x ω s = 1 := by
  rcases x with c | ⟨P, k, w⟩
  · exact (sum_markK dm h _ _).trans (hh1 _ _)
  · exact sum_accK dm b h π T L Q hh0 hh1 hπ0 hD hπD _ _ _ _

/-- The failure event of batch `k` at the parent `P`: its `R` trial vectors, read off the level
table, do not span the parent's site span. -/
def Fev (P : {p // p ∈ par}) (k : Fin J) (ω : Fin J → ZMod q × ZMod q)
    (ξ : Ix b ℓ par Rt → TrialRand Ω R d) : Prop :=
  Submodule.span ℝ (Set.range fun w : Fin Rt ↦ trialVec b T L Q P.1.2 (site q P.1.1 Y Z Zold)
    (mk P.1.1 P.1.2)
    (npar q b P.1.1 P.1.2 Z Zold + (ω k).1 + (((w : ℕ) + 1 : ℕ) : ZMod q) * (ω k).2)
    (asmT P.1.2 (mk P.1.1 P.1.2) (fun a ↦ ξ (eX b ℓ par Rt P k w a)))) ≠
    siteSpan b T L Q P.1.2 (site q P.1.1 Y Z Zold) (mk P.1.1 P.1.2)

theorem pos_of_siteSpan_ne_bot (hh0 : ∀ i u y, 0 ≤ h i u y)
    (hQpos : ∀ en ∈ Q, 0 < edgeMass b h π T en) (i : Fin m) (y : ZMod q) (u : Ω i)
    (hne : siteSpan b T L Q i y u ≠ ⊥) : 0 < h i u y := by
  by_contra hcon
  have h0 : h i u y = 0 := le_antisymm (not_lt.1 hcon) (hh0 _ _ _)
  apply hne
  rw [eq_bot_iff]
  refine iSup₂_le fun en hen => ?_
  exfalso
  have hmem := Finset.mem_filter.1 hen
  obtain ⟨hT, hx⟩ := (mem_meets_inr b T en i y u).1 hmem.2
  have hpos := hQpos en hmem.1
  have hz : ∏ a, h a (T en.1 a) (en.2.1 + (b a : ZMod q) * en.2.2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hT, hx]; exact h0)
  have : edgeMass b h π T en = 0 := by
    unfold edgeMass
    simp [hz]
  linarith

open Classical in
/-- Some outcome of the level's shifts and tables gives every parent a spanning batch. -/
theorem exists_level_choice (hd : 1 ≤ d) (hbq : ∀ a i, a ≠ i → b a ≠ b i ∧ |b a - b i| < q)
    (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1) (hπ0 : ∀ e, 0 ≤ π e)
    {D : ℝ} (hD : 0 < D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    {γ : ℝ} (hγ : 0 < γ) (hQpos : ∀ en ∈ Q, 0 < edgeMass b h π T en)
    (hpruned : ∀ (i : Fin m) (y : ZMod q) (u : Ω i) (W : Submodule ℝ (Amb Ω d)),
      W < siteSpan b T L Q i y u →
      γ * ((q : ℝ)⁻¹ * h i u y) ≤
        ∑ en ∈ Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en ∧
          ¬ dir L en (Sum.inr ⟨i, (y, u)⟩) ≤ W), edgeMass b h π T en)
    (hRtq : Rt < q) (hRt : 100 * (d : ℝ) ^ 2 / (γ / (d * D)) ^ 2 ≤ Rt)
    (hpar : ∀ p ∈ par, ((∀ l, (((p.1.prim l).den : ℕ) : ZMod q) ≠ 0) ∧
      ∀ l, (((p.1.aux l).den : ℕ) : ZMod q) ≠ 0) ∧ FreshAt p.1 ℓ)
    (hJ : (par.card : ℝ) * (1 / 4) ^ J < 1) :
    ∃ (ω : Fin J → ZMod q × ZMod q) (ξ : Ix b ℓ par Rt → TrialRand Ω R d),
      ∀ P : {p // p ∈ par}, ∃ k, ¬ Fev b T L Q mk Y Z Zold ℓ par Rt P k ω ξ := by
  have hq : (q : ℝ) ≠ 0 := by
    have := (Fact.out : q.Prime).pos
    exact_mod_cast this.ne'
  have hne : ∀ a : Fin m, Nonempty (Ω a) := fun a ↦ by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := hh1 a 0
    simp [Finset.univ_eq_empty] at this
  obtain ⟨dm⟩ : Nonempty ((a : Fin m) → Ω a) := ⟨fun a ↦ Classical.choice (hne a)⟩
  have hp0 : ∀ _x : ZMod q × ZMod q, 0 ≤ ((q : ℝ)⁻¹) ^ 2 := fun _ ↦ by positivity
  have hp1 : ∑ _x : ZMod q × ZMod q, ((q : ℝ)⁻¹) ^ 2 = 1 := by
    simp [ZMod.card]
    field_simp
  let St : {p // p ∈ par} → Fin J → Finset (Ix b ℓ par Rt) := fun P k ↦
    Finset.univ.image (fun wa : Fin Rt × Fin m ↦ eX b ℓ par Rt P k wa.1 wa.2)
  have hinj := fun P : {p // p ∈ par} ↦ eX_injective b (fun a i hai ↦ (hbq a i hai).1) ℓ par Rt
    (fun p hp ↦ (hpar p hp).2) P
  have hdt : ∀ P : {p // p ∈ par}, Pairwise fun k k' ↦ Disjoint (St P k) (St P k') := by
    intro P k k' hkk'
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨⟨w, a⟩, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨⟨w', a'⟩, _, h2⟩ := Finset.mem_image.1 hx'
    exact hkk' (hinj P k k' w w' a a' h2.symm).1
  have hκeq := kap_eX dm b h π T L Q D mk Y Z Zold ℓ par Rt hbq hpar
  have hκdep : ∀ (P : {p // p ∈ par}) (k : Fin J), ∀ j ∈ St P k, ∀ ω ω' : Fin J → ZMod q × ZMod q,
      ω k = ω' k → kap dm b h π T L Q D mk Y Z Zold ℓ par Rt j ω =
        kap dm b h π T L Q D mk Y Z Zold ℓ par Rt j ω' := by
    intro P k j hj ω ω' hω
    obtain ⟨⟨w, a⟩, _, rfl⟩ := Finset.mem_image.1 hj
    simp only [hκeq, hω]
  have hFdep : ∀ (P : {p // p ∈ par}) (k : Fin J) (ω : Fin J → ZMod q × ZMod q)
      (ξ : Ix b ℓ par Rt → TrialRand Ω R d) (ω' : Fin J → ZMod q × ZMod q)
      (ξ' : Ix b ℓ par Rt → TrialRand Ω R d), ω k = ω' k → (∀ j ∈ St P k, ξ j = ξ' j) →
      (Fev b T L Q mk Y Z Zold ℓ par Rt P k ω ξ ↔ Fev b T L Q mk Y Z Zold ℓ par Rt P k ω' ξ') := by
    intro P k ω ξ ω' ξ' hω hξ
    have hξ2 : ∀ w a, ξ (eX b ℓ par Rt P k w a) = ξ' (eX b ℓ par Rt P k w a) := fun w a ↦
      hξ _ (Finset.mem_image.2 ⟨(w, a), Finset.mem_univ _, rfl⟩)
    unfold Fev
    simp only [hω, hξ2]
  have key := MultilinearJumps.exists_level_outcome (J := J) (X := ZMod q × ZMod q)
    (Ξ := TrialRand Ω R d) (fun _ ↦ ((q : ℝ)⁻¹) ^ 2) hp0 hp1
    (kap dm b h π T L Q D mk Y Z Zold ℓ par Rt)
    (kap_nonneg dm b h π T L Q D mk Y Z Zold ℓ par Rt hh0 hh1 hπ0 hD.le hπD)
    (sum_kap dm b h π T L Q D mk Y Z Zold ℓ par Rt hh0 hh1 hπ0 hD.le hπD)
    (Finset.univ : Finset {p // p ∈ par}) St hdt hκdep
    (fun P k ω ξ ↦ Fev b T L Q mk Y Z Zold ℓ par Rt P k ω ξ) hFdep
  refine (fun ⟨ω, ξ, hωξ⟩ ↦ ⟨ω, ξ, fun P ↦ hωξ P (Finset.mem_univ P)⟩)
    (key ?_ (by simpa using hJ))
  intro P _ k
  have hw := batch_space_weight (Is := Fin J) b h π T L Q (D := D) dm P.1.2
    (site q P.1.1 Y Z Zold) (mk P.1.1 P.1.2) (kap dm b h π T L Q D mk Y Z Zold ℓ par Rt) k
    (eX b ℓ par Rt P k) (fun w a a' hh ↦ (hinj P k k w w a a' hh).2.2)
    (fun w w' hww' c c' hh ↦ hww' (hinj P k k w w' c c' hh).2.1)
    (npar q b P.1.1 P.1.2 Z Zold) (fun w a ω ↦ hκeq P k w a ω)
    (sum_kap dm b h π T L Q D mk Y Z Zold ℓ par Rt hh0 hh1 hπ0 hD.le hπD)
  have hbd := batch_failure_bound b hd h hh0 hh1 π hπ0 T L hD hπD hγ Q P.1.2
    (site q P.1.1 Y Z Zold) (mk P.1.1 P.1.2)
    (pos_of_siteSpan_ne_bot b h π T L Q hh0 hQpos _ _ _)
    (hpruned P.1.2 (site q P.1.1 Y Z Zold) (mk P.1.1 P.1.2)) hRtq hRt
    (npar q b P.1.1 P.1.2 Z Zold)
  refine le_trans (le_of_eq ?_) (hw.trans_le hbd)
  exact filter_sum_congr _ _ _ _ _ _

end Kernel

end MultilinearJumps.Progression.Level

end
