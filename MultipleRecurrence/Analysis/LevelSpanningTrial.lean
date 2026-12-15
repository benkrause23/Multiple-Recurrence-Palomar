module

public import MultipleRecurrence.Analysis.TrialLaw
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # Reading a trial off the level tables (descent of Theorem 8.1)

The randomness of one trial is assembled from one table entry per slot: for `a ≠ i` the entry of the
child in slot `a` carries the mark of slot `a` (law `h_{a,·}` at the child's site, all other
components at a default), and the entry of slot `i` carries the acceptance draws.  The fibre of the
read-off map over a `TrialRand` has total weight `trialLaw` (source lines 815–821, 826–829). -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Progression.Level

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d : ℕ}
variable {q : ℕ} [NeZero q] {R : Type} [Fintype R] [DecidableEq R]

/-- The canonical table entry carrying the mark `u` of slot `a` (other marks at the default `dm`,
no acceptance draws). -/
def mkOf (dm : (a : Fin m) → Ω a) (a : Fin m) (u : Ω a) : TrialRand Ω R d :=
  (Function.update dm a u, fun _ ↦ none)

/-- The canonical table entry carrying the acceptance draws `f` (marks at the default). -/
def accOf (dm : (a : Fin m) → Ω a) (f : ((a : Fin m) → Ω a) → Option (R × Fin d)) :
    TrialRand Ω R d := (dm, f)

/-- General fibre-sum lemma: a weight supported on the image of an injective section. -/
theorem sum_canon {S V : Type*} [Fintype S] [Fintype V] [DecidableEq S] (g : V → S) (r : S → V)
    (hrg : ∀ v, r (g v) = v) (φ : V → ℝ) :
    ∑ s, (if s = g (r s) then φ (r s) else 0) = ∑ v, φ v := by
  have h1 : ∀ s, (if s = g (r s) then φ (r s) else 0) = ∑ v, if s = g v then φ v else 0 := by
    intro s
    by_cases hs : s = g (r s)
    · simp only [eq_true hs, ↓reduceIte]
      rw [Finset.sum_eq_single (r s)]
      · simp only [eq_true hs, ↓reduceIte]
      · intro v _ hv
        have : s ≠ g v := by
          intro h
          apply hv
          rw [h, hrg]
        simp only [eq_false this, ↓reduceIte]
      · simp
    · simp only [eq_false hs, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro v _
      have : s ≠ g v := by
        intro h
        apply hs
        rw [h, hrg]
      simp only [eq_false this, ↓reduceIte]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

variable (dm : (a : Fin m) → Ω a)

/-- The law of a table entry that carries the mark of slot `a`: mark `h_{a,·}(σ)`, everything else
at the default. -/
noncomputable def markK (h : (i : Fin m) → Ω i → ZMod q → ℝ) (a : Fin m) (σ : ZMod q)
    (s : TrialRand Ω R d) : ℝ :=
  if s = mkOf dm a (s.1 a) then h a (s.1 a) σ else 0

/-- The law of a table entry that carries the acceptance draws of a trial: independent `accLaw`
draws, marks at the default. -/
noncomputable def accK (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q))
    (D : ℝ) (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (s : TrialRand Ω R d) : ℝ :=
  if s = accOf dm s.2 then ∏ τ, accLaw b h π T L Q D i y u n τ (s.2 τ) else 0

/-- The law of the table entry used for slot `a` of the trial with common difference `n` at the
parent `(i, y, u)`: acceptance draws for `a = i`, the mark of the child's site for `a ≠ i`. -/
noncomputable def coordK (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q))
    (D : ℝ) (i : Fin m) (y : ZMod q) (u : Ω i) (a : Fin m) (n : ZMod q)
    (s : TrialRand Ω R d) : ℝ :=
  if a = i then accK dm b h π T L Q D i y u n s
  else markK dm h a (y + ((b a - b i : ℤ) : ZMod q) * n) s

/-- The canonical family of table entries encoding a `TrialRand`. -/
def embT (i : Fin m) (ξ : TrialRand Ω R d) : Fin m → TrialRand Ω R d :=
  fun a ↦ if a = i then accOf dm ξ.2 else mkOf dm a (ξ.1 a)

/-- The `TrialRand` read off from one table entry per slot: marks of slots `a ≠ i` from entry `a`,
slot `i` carries the parent's mark `u`, acceptance draws from entry `i`. -/
def asmT (i : Fin m) (u : Ω i) (s : Fin m → TrialRand Ω R d) : TrialRand Ω R d :=
  (withSlot (fun a ↦ (s a).1 a) i u, (s i).2)

theorem mkOf_fst (a : Fin m) (u : Ω a) : (mkOf (R := R) (d := d) dm a u).1 a = u := by
  simp [mkOf]

theorem markK_nonneg (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y)
    (a : Fin m) (σ : ZMod q) (s : TrialRand Ω R d) : 0 ≤ markK dm h a σ s := by
  unfold markK
  split_ifs
  · exact hh0 _ _ _
  · exact le_rfl

theorem sum_markK (h : (i : Fin m) → Ω i → ZMod q → ℝ) (a : Fin m) (σ : ZMod q) :
    ∑ s : TrialRand Ω R d, markK dm h a σ s = ∑ u, h a u σ :=
  sum_canon (mkOf dm a) (fun s ↦ s.1 a) (mkOf_fst dm a) (fun u ↦ h a u σ)

section Acc

variable (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ)
  (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q))
  {D : ℝ}

theorem accK_nonneg (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1)
    (hπ0 : ∀ e, 0 ≤ π e) (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (s : TrialRand Ω R d) :
    0 ≤ accK dm b h π T L Q D i y u n s := by
  unfold accK
  split_ifs
  · exact Finset.prod_nonneg fun τ _ =>
      (accLaw_law b h hh0 hh1 π hπ0 T L Q hD hπD i y u n τ).1 _
  · exact le_rfl

theorem sum_accK (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1)
    (hπ0 : ∀ e, 0 ≤ π e) (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) :
    ∑ s : TrialRand Ω R d, accK dm b h π T L Q D i y u n s = 1 := by
  have := sum_canon (S := TrialRand Ω R d) (accOf dm) (fun s ↦ s.2) (fun _ ↦ rfl)
    (fun f ↦ ∏ τ, accLaw b h π T L Q D i y u n τ (f τ))
  unfold accK
  rw [this, ← Fintype.prod_sum (fun τ o ↦ accLaw b h π T L Q D i y u n τ o)]
  exact Finset.prod_eq_one fun τ _ => (accLaw_law b h hh0 hh1 π hπ0 T L Q hD hπD i y u n τ).2

theorem coordK_nonneg (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1)
    (hπ0 : ∀ e, 0 ≤ π e) (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (i : Fin m) (y : ZMod q) (u : Ω i) (a : Fin m) (n : ZMod q) (s : TrialRand Ω R d) :
    0 ≤ coordK dm b h π T L Q D i y u a n s := by
  unfold coordK
  split_ifs
  · exact accK_nonneg dm b h π T L Q hh0 hh1 hπ0 hD hπD i y u n s
  · exact markK_nonneg dm h hh0 _ _ s

theorem sum_coordK (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1)
    (hπ0 : ∀ e, 0 ≤ π e) (hD : 0 ≤ D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    (i : Fin m) (y : ZMod q) (u : Ω i) (a : Fin m) (n : ZMod q) :
    ∑ s : TrialRand Ω R d, coordK dm b h π T L Q D i y u a n s = 1 := by
  unfold coordK
  by_cases ha : a = i
  · simp only [ha, ↓reduceIte]
    exact sum_accK dm b h π T L Q hh0 hh1 hπ0 hD hπD i y u n
  · simp only [ha, ↓reduceIte]
    rw [sum_markK]
    exact hh1 _ _

open Classical in
theorem prod_coordK (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (s : Fin m → TrialRand Ω R d) :
    ∏ a, coordK dm b h π T L Q D i y u a n (s a) =
      if s = embT dm i (asmT i u s) then
        trialLaw b h π T L Q D i y u n (asmT i u s) else 0 := by
  set ξ := asmT i u s with hξ
  have hξ1 : ∀ a, a ≠ i → ξ.1 a = (s a).1 a := fun a ha => by
    simp [hξ, asmT, withSlot, Function.update_of_ne ha]
  have hξ2 : ξ.2 = (s i).2 := rfl
  have hξi : ξ.1 i = u := by simp [hξ, asmT, withSlot]
  by_cases hs : s = embT dm i ξ
  · simp only [eq_true hs, ↓reduceIte]
    have hi : coordK dm b h π T L Q D i y u i n (s i) =
        ∏ τ, accLaw b h π T L Q D i y u n τ (ξ.2 τ) := by
      have : s i = accOf dm ξ.2 := by
        rw [hs]; simp [embT]
      simp only [coordK, accK, ↓reduceIte, this, accOf]
    have ha : ∀ a ∈ Finset.univ.erase i, coordK dm b h π T L Q D i y u a n (s a) =
        h a (ξ.1 a) (y + ((b a - b i : ℤ) : ZMod q) * n) := by
      intro a ha
      have hai : a ≠ i := Finset.ne_of_mem_erase ha
      have : s a = mkOf dm a (ξ.1 a) := by
        rw [hs]; simp [embT, hai]
      simp only [coordK, markK, hai, ↓reduceIte, this, mkOf_fst]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hi,
      Finset.prod_congr rfl ha]
    unfold trialLaw
    simp only [hξi, ↓reduceIte]
    ring
  · simp only [eq_false hs, ↓reduceIte]
    obtain ⟨a, ha⟩ : ∃ a, s a ≠ embT dm i ξ a := by
      by_contra hcon
      exact hs (funext fun a => by_contra fun h' => hcon ⟨a, h'⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    by_cases hai : a = i
    · subst hai
      have : ¬ s a = accOf dm (s a).2 := by
        intro hc
        apply ha
        rw [hc]
        simp [embT, hξ2, accOf]
      simp [coordK, accK, this]
    · have : ¬ s a = mkOf dm a ((s a).1 a) := by
        intro hc
        apply ha
        rw [hc]
        simp [embT, hai, hξ1 a hai]
      simp [coordK, markK, hai, this]

theorem asmT_embT (i : Fin m) (u : Ω i) (ξ : TrialRand Ω R d) (hξ : ξ.1 i = u) :
    asmT i u (embT dm i ξ) = ξ := by
  refine Prod.ext ?_ ?_
  · funext a
    by_cases ha : a = i
    · subst ha
      simp [asmT, withSlot, hξ]
    · simp only [asmT, withSlot, Function.update_of_ne ha, embT, ha, ↓reduceIte, mkOf_fst]
  · simp [asmT, embT, accOf]

open Classical in
/-- The total weight of the fibre of the read-off map over `ξ` is the trial law. -/
theorem sum_fiber_aux (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (ξ : TrialRand Ω R d) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin m → TrialRand Ω R d ↦ asmT i u s = ξ),
      ∏ a, coordK dm b h π T L Q D i y u a n (s a) = trialLaw b h π T L Q D i y u n ξ := by
  by_cases hξ : ξ.1 i = u
  · have hasm := asmT_embT dm i u ξ hξ
    have key : ∀ s ∈ Finset.univ.filter (fun s : Fin m → TrialRand Ω R d ↦ asmT i u s = ξ),
        ∏ a, coordK dm b h π T L Q D i y u a n (s a) =
          if embT dm i ξ = s then trialLaw b h π T L Q D i y u n ξ else 0 := by
      intro s hs
      have hs' := (Finset.mem_filter.1 hs).2
      rw [prod_coordK, hs']
      by_cases h1 : s = embT dm i ξ
      · simp [h1]
      · have : ¬ embT dm i ξ = s := fun h2 => h1 h2.symm
        simp [h1, this]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    simp [hasm]
  · have hz : trialLaw b h π T L Q D i y u n ξ = 0 := by
      unfold trialLaw
      simp [hξ]
    rw [hz]
    refine Finset.sum_eq_zero fun s hs => ?_
    exfalso
    apply hξ
    rw [← (Finset.mem_filter.1 hs).2]
    simp [asmT, withSlot]

/-- The total weight of the fibre of the read-off map over `ξ` is the trial law (for any
decidability instance of the fibre). -/
theorem sum_fiber (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q) (ξ : TrialRand Ω R d)
    [DecidablePred (fun s : Fin m → TrialRand Ω R d ↦ asmT i u s = ξ)] :
    ∑ s ∈ Finset.univ.filter (fun s : Fin m → TrialRand Ω R d ↦ asmT i u s = ξ),
      ∏ a, coordK dm b h π T L Q D i y u a n (s a) = trialLaw b h π T L Q D i y u n ξ := by
  convert sum_fiber_aux dm b h π T L Q i y u n ξ

end Acc

end MultilinearJumps.Progression.Level

end
