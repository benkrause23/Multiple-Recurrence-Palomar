module

public import MultipleRecurrence.Paper.MarksStatements
public import MultipleRecurrence.Analysis.PropagationTheorem

/-! # Lemma `twomarks`: counting the exceptional scales from Property N4

Paper `sources/Multilinear_Jumps_Standalone.tex`, proof of Lemma `twomarks` (lines 877-902):
the records of a fixed tuple at one level are separated, so there are polynomially many; the
layer-cake bound for the remaining means; the polynomial bookkeeping. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace TwoMarksProof


theorem exists_separated_subset (G : ℕ) (hG : 1 ≤ G) :
    ∀ (n : ℕ) (X : Finset ℕ), X.card = n → ∃ T ⊆ X,
      (∀ x ∈ T, ∀ y ∈ T, x < y → x + G ≤ y) ∧ X.card ≤ G * T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX
    by_cases hne : X.Nonempty
    · set x0 := X.min' hne with hx0
      set X' := X.filter (fun x => x0 + G ≤ x) with hX'
      have hx0X : x0 ∈ X := Finset.min'_mem X hne
      have hlt : X'.card < n := by
        rw [← hX]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have := h hx0X
        simp only [hX', Finset.mem_filter] at this
        omega
      obtain ⟨T', hT'X', hsep', hcard'⟩ := ih _ hlt X' rfl
      have hT'big : ∀ y ∈ T', x0 + G ≤ y := fun y hy => by
        have := hT'X' hy
        simp only [hX', Finset.mem_filter] at this
        exact this.2
      have hx0T' : x0 ∉ T' := fun h => by have := hT'big _ h; omega
      refine ⟨insert x0 T', ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hx0X
        · exact (Finset.filter_subset _ _) (hT'X' hy)
      · intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rcases Finset.mem_insert.1 hy with rfl | hy
          · omega
          · exact hT'big _ hy
        · rcases Finset.mem_insert.1 hy with rfl | hy
          · have := hT'big _ hx; omega
          · exact hsep' x hx y hy hxy
      · rw [Finset.card_insert_of_notMem hx0T']
        have hsplit : X.card ≤ (X.filter (fun x => ¬ x0 + G ≤ x)).card + X'.card := by
          have := Finset.card_filter_add_card_filter_not (s := X) (fun x => x0 + G ≤ x)
          rw [hX']
          omega
        have hsmall : (X.filter (fun x => ¬ x0 + G ≤ x)).card ≤ G := by
          have hsub : X.filter (fun x => ¬ x0 + G ≤ x) ⊆ Finset.Ico x0 (x0 + G) := by
            intro x hx
            simp only [Finset.mem_filter] at hx
            simp only [Finset.mem_Ico]
            exact ⟨Finset.min'_le X x hx.1, by omega⟩
          simpa using Finset.card_le_card hsub
        calc X.card ≤ G + G * T'.card := by omega
          _ = G * (T'.card + 1) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩


section Count

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, Finite (Ω i)]

omit [∀ i, Finite (Ω i)] in
theorem finrank_tupleCoordinates_le (d : ℕ) (τ : LabelTuple Ω) :
    Module.finrank ℝ (tupleCoordinates d τ) ≤ m * d := by
  let f : ((Σ i, Ω i) → Fin d → ℝ) →ₗ[ℝ] (Fin m → Fin d → ℝ) :=
    { toFun := fun x i => (τ i).elim 0 (fun u => x ⟨i, u⟩)
      map_add' := by
        intro x y
        funext i
        cases hτ : τ i <;> simp [hτ]
      map_smul' := by
        intro r x
        funext i
        cases hτ : τ i <;> simp [hτ] }
  have hinj : Function.Injective (f.domRestrict (tupleCoordinates d τ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    funext ℓ
    by_cases hℓ : τ ℓ.1 = some ℓ.2
    · have := congrFun hx ℓ.1
      simpa [f, hℓ] using this
    · exact x.2 ℓ hℓ
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi_fintype] using this

theorem chain_card_le (C : ℕ) (p : ℝ) (hp : 0 ≤ p) (d : ℕ)
    (L : LabelTuple Ω → ℕ → Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ)) (τ : LabelTuple Ω)
    (K : Finset ℕ)
    (hsep : ∀ (M : ℕ) (k : ℕ) (ks : Fin M → ℕ), k ∈ K → (∀ j, ks j ∈ K) →
      (2 + p + M) ^ C ≤ (k : ℝ) → (∀ j, (k : ℝ) + (2 + p + M) ^ C ≤ ks j) →
      ¬ L τ k ≤ ⨆ j, L τ (ks j))
    (G : ℕ) (hG : (2 + p + ((m * d : ℕ) : ℝ)) ^ C ≤ (G : ℝ)) :
    ∀ X : Finset ℕ, X ⊆ K → X.card ≤ m * d + 1 → (∀ x ∈ X, G ≤ x) →
      (∀ x ∈ X, ∀ y ∈ X, x < y → x + G ≤ y) →
      X.card ≤ Module.finrank ℝ (↥(⨆ k ∈ X, L τ k)) := by
  intro X
  refine Finset.induction_on_min X ?_ ?_
  · intro _ _ _ _
    simp
  · intro a s has ih hsub hcard hbig hsepX
    have haX : a ∈ insert a s := Finset.mem_insert_self _ _
    have has' : a ∉ s := fun h => lt_irrefl _ (has a h)
    have hcs : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem has'
    have hss : s ⊆ K := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have ih' := ih hss (by omega) (fun x hx => hbig x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy hxy => hsepX x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy) hxy)
    have hnot : ¬ L τ a ≤ ⨆ k ∈ s, L τ k := by
      intro hle
      refine hsep s.card a (fun j => s.orderEmbOfFin rfl j) (hsub haX)
        (fun j => hss (Finset.orderEmbOfFin_mem s rfl j)) ?_ ?_ ?_
      · have h1 : ((2 : ℝ) + p + (s.card : ℝ)) ^ C ≤ (2 + p + ((m * d : ℕ) : ℝ)) ^ C := by
          refine pow_le_pow_left₀ (by positivity) ?_ C
          have : (s.card : ℝ) ≤ ((m * d : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith
        have h2 : (G : ℝ) ≤ a := by exact_mod_cast hbig a haX
        linarith
      · intro j
        have hjs := Finset.orderEmbOfFin_mem s rfl j
        have h1 : ((2 : ℝ) + p + (s.card : ℝ)) ^ C ≤ (2 + p + ((m * d : ℕ) : ℝ)) ^ C := by
          refine pow_le_pow_left₀ (by positivity) ?_ C
          have : (s.card : ℝ) ≤ ((m * d : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith
        have h2 : (a : ℝ) + G ≤ (s.orderEmbOfFin rfl j : ℕ) := by
          exact_mod_cast hsepX a haX _ (Finset.mem_insert_of_mem hjs) (has _ hjs)
        linarith
      · refine hle.trans (iSup₂_le fun k hk => ?_)
        have : k ∈ Set.range (s.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hk
        obtain ⟨j, rfl⟩ := this
        exact le_iSup (fun j => L τ (s.orderEmbOfFin rfl j)) j
    have hsup : (⨆ k ∈ insert a s, L τ k) = L τ a ⊔ ⨆ k ∈ s, L τ k := by
      exact Finset.iSup_insert _ _ _
    have hlt : (⨆ k ∈ s, L τ k) < ⨆ k ∈ insert a s, L τ k := by
      rw [hsup]
      refine lt_of_le_of_ne le_sup_right fun h => hnot ?_
      rw [h]; exact le_sup_left
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

theorem records_card_le (C : ℕ) (p : ℝ) (hp : 0 ≤ p) (d : ℕ)
    (L : LabelTuple Ω → ℕ → Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ))
    (hL : ∀ τ k, L τ k ≤ tupleCoordinates d τ) (τ : LabelTuple Ω) (K : Finset ℕ)
    (hsep : ∀ (M : ℕ) (k : ℕ) (ks : Fin M → ℕ), k ∈ K → (∀ j, ks j ∈ K) →
      (2 + p + M) ^ C ≤ (k : ℝ) → (∀ j, (k : ℝ) + (2 + p + M) ^ C ≤ ks j) →
      ¬ L τ k ≤ ⨆ j, L τ (ks j)) :
    K.card ≤ (⌈(2 + p + ((m * d : ℕ) : ℝ)) ^ C⌉₊ + 1) * (m * d + 1) := by
  set G := ⌈(2 + p + ((m * d : ℕ) : ℝ)) ^ C⌉₊ + 1 with hGdef
  have hG : (2 + p + ((m * d : ℕ) : ℝ)) ^ C ≤ (G : ℝ) := by
    have := Nat.le_ceil ((2 + p + ((m * d : ℕ) : ℝ)) ^ C)
    rw [hGdef, Nat.cast_add, Nat.cast_one]; linarith
  have hG1 : 1 ≤ G := by omega
  have hchain := chain_card_le C p hp d L τ K hsep G hG
  -- the large part
  set X := K.filter (fun x => G ≤ x) with hX
  obtain ⟨T, hTX, hTsep, hXT⟩ := exists_separated_subset G hG1 X.card X rfl
  have hTcard : T.card ≤ m * d := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq (s := T) (n := m * d + 1) (by omega)
    have h1 := hchain T' (fun x hx => (Finset.mem_filter.1 (hTX (hT'T hx))).1)
      (by omega) (fun x hx => (Finset.mem_filter.1 (hTX (hT'T hx))).2)
      (fun x hx y hy hxy => hTsep x (hT'T hx) y (hT'T hy) hxy)
    have h2 : Module.finrank ℝ (↥(⨆ k ∈ T', L τ k)) ≤ m * d := by
      refine le_trans (Submodule.finrank_mono ?_) (finrank_tupleCoordinates_le d τ)
      exact iSup₂_le fun k _ => hL τ k
    omega
  have hsmall : (K.filter (fun x => ¬ G ≤ x)).card ≤ G := by
    have hsub : K.filter (fun x => ¬ G ≤ x) ⊆ Finset.range G := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      simp only [Finset.mem_range]; omega
    simpa using Finset.card_le_card hsub
  have := Finset.card_filter_add_card_filter_not (s := K) (fun x => G ≤ x)
  calc K.card = X.card + (K.filter (fun x => ¬ G ≤ x)).card := by rw [hX]; omega
    _ ≤ G * (m * d) + G := by nlinarith
    _ ≤ G * (m * d + 1) := by ring_nf; omega

end Count



theorem layer_cake {ι : Type*} (X : Finset ι) (x : ι → ℝ) (hx0 : ∀ i, 0 ≤ x i) (ℓ0 : ℕ)
    (hlt : ∀ i ∈ X, x i < Real.exp (-(ℓ0 : ℝ))) (A : ℝ) (hA : 0 ≤ A)
    (hn : ∀ ℓ : ℕ, ℓ0 ≤ ℓ →
      ((X.filter (fun i => Real.exp (-((ℓ : ℝ) + 1)) ≤ x i)).card : ℝ) ≤
        A * Real.exp ((ℓ : ℝ) / 2)) :
    ∑ i ∈ X, x i ≤ 3 * A * Real.exp (-(ℓ0 : ℝ) / 2) := by
  classical
  set w : ι → ℕ → ℝ := fun i j =>
    if Real.exp (-((ℓ0 + j : ℕ) + 1 : ℝ)) ≤ x i then Real.exp (-((ℓ0 + j : ℕ) : ℝ)) else 0 with hw
  have hr : (0 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  have hr2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hsumm : ∀ i, Summable (w i) := by
    intro i
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      (summable_geometric_of_lt_one (r := Real.exp (-1)) (Real.exp_pos _).le
        (by rw [Real.exp_lt_one_iff]; norm_num) |>.mul_left (Real.exp (-(ℓ0 : ℝ))))
    · simp only [hw]; split_ifs <;> positivity
    · simp only [hw]
      split_ifs
      · rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply le_of_eq; congr 1; push_cast; ring
      · positivity
  have hpt : ∀ i ∈ X, x i ≤ ∑' j, w i j := by
    intro i hi
    by_cases hz : x i = 0
    · rw [hz]; exact tsum_nonneg fun j => by simp only [hw]; split_ifs <;> positivity
    · have hpos : 0 < x i := lt_of_le_of_ne (hx0 i) (Ne.symm hz)
      set r := -Real.log (x i) with hr_def
      have hrl : (ℓ0 : ℝ) < r := by
        have := Real.log_lt_log hpos (hlt i hi)
        rw [Real.log_exp] at this
        rw [hr_def]; linarith
      have hr0 : 0 ≤ r := by
        have : (0 : ℝ) ≤ ℓ0 := Nat.cast_nonneg _
        linarith
      set J := ⌊r⌋₊ with hJ
      have hJl : ℓ0 ≤ J := by
        rw [hJ]; exact Nat.le_floor hrl.le
      have hJ1 : (J : ℝ) ≤ r := Nat.floor_le hr0
      have hJ2 : r < J + 1 := Nat.lt_floor_add_one r
      have hxe : x i = Real.exp (-r) := by
        rw [hr_def, neg_neg, Real.exp_log hpos]
      have hj : ℓ0 + (J - ℓ0) = J := by omega
      have hcond : Real.exp (-((J : ℝ) + 1)) ≤ x i := by
        rw [hxe]; exact Real.exp_le_exp.2 (by linarith)
      have hterm : x i ≤ w i (J - ℓ0) := by
        have hwv : w i (J - ℓ0) = Real.exp (-((J : ℕ) : ℝ)) := by
          simp only [hw, hj, hcond, ↓reduceIte]
        rw [hwv, hxe]; exact Real.exp_le_exp.2 (by linarith)
      exact hterm.trans ((hsumm i).le_tsum (J - ℓ0) fun j _ => by
        simp only [hw]; split_ifs <;> positivity)
  have hS : ∑ i ∈ X, x i ≤ ∑ i ∈ X, ∑' j, w i j := Finset.sum_le_sum hpt
  rw [← Summable.tsum_finsetSum (fun i _ => hsumm i)] at hS
  have hcol : ∀ j : ℕ, ∑ i ∈ X, w i j ≤
      A * Real.exp (-(ℓ0 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)) ^ j := by
    intro j
    have h1 : ∑ i ∈ X, w i j =
        ((X.filter (fun i => Real.exp (-((ℓ0 + j : ℕ) + 1 : ℝ)) ≤ x i)).card : ℝ) *
        Real.exp (-((ℓ0 + j : ℕ) : ℝ)) := by
      simp only [hw]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 := hn (ℓ0 + j) (by omega)
    calc _ ≤ (A * Real.exp (((ℓ0 + j : ℕ) : ℝ) / 2)) * Real.exp (-((ℓ0 + j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = A * Real.exp (-(ℓ0 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)) ^ j := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
  have hgeo : Summable (fun j : ℕ => A * Real.exp (-(ℓ0 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)) ^ j) :=
    (summable_geometric_of_lt_one hr hr1).mul_left _
  calc ∑ i ∈ X, x i ≤ ∑' j, ∑ i ∈ X, w i j := hS
    _ ≤ ∑' j : ℕ, A * Real.exp (-(ℓ0 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)) ^ j :=
        Summable.tsum_le_tsum hcol (summable_sum fun i _ => hsumm i) hgeo
    _ = A * Real.exp (-(ℓ0 : ℝ) / 2) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]
    _ ≤ 3 * A * Real.exp (-(ℓ0 : ℝ) / 2) := by
        have : (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ 3 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hp : 0 ≤ A * Real.exp (-(ℓ0 : ℝ) / 2) := by positivity
        nlinarith



/-- `f` is bounded by a fixed power of `X`, uniformly in the parameters. -/
def PolyB {P : Type*} (X : P → ℝ) (f : P → ℝ) : Prop := ∃ e : ℕ, ∀ x, f x ≤ X x ^ e

section PolyB

variable {P : Type*} {X : P → ℝ}

theorem PolyB.mono {f g : P → ℝ} (hf : PolyB X f) (hgf : ∀ x, g x ≤ f x) :
    PolyB X g := by
  obtain ⟨e, he⟩ := hf
  exact ⟨e, fun x => (hgf x).trans (he x)⟩

theorem PolyB.of_exp (hX : ∀ x, 1 ≤ X x) {f : P → ℝ} {e e' : ℕ} (h : ∀ x, f x ≤ X x ^ e)
    (hee : e ≤ e') : PolyB X f :=
  ⟨e', fun x => (h x).trans (pow_le_pow_right₀ (hX x) hee)⟩

theorem PolyB.add (hX : ∀ x, 2 ≤ X x) {f g : P → ℝ} (hf : PolyB X f) (hg : PolyB X g) :
    PolyB X (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun x => ?_⟩
  have h1 : X x ^ a ≤ X x ^ (max a b) := pow_le_pow_right₀ (by linarith [hX x]) (le_max_left _ _)
  have h2 : X x ^ b ≤ X x ^ (max a b) := pow_le_pow_right₀ (by linarith [hX x]) (le_max_right _ _)
  have h3 : 0 ≤ X x ^ (max a b) := by have := hX x; positivity
  calc f x + g x ≤ 2 * X x ^ (max a b) := by linarith [ha x, hb x]
    _ ≤ X x * X x ^ (max a b) := mul_le_mul_of_nonneg_right (hX x) h3
    _ = X x ^ (max a b + 1) := by ring

theorem PolyB.mul (hX : ∀ x, 1 ≤ X x) {f g : P → ℝ} (hf : PolyB X f) (hg : PolyB X g)
    (hg0 : ∀ x, 0 ≤ g x) : PolyB X (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun x => ?_⟩
  rw [pow_add]
  exact mul_le_mul (ha x) (hb x) (hg0 x) (by have := hX x; positivity)

theorem PolyB.pow {f : P → ℝ} (hf : PolyB X f) (hf0 : ∀ x, 0 ≤ f x) (n : ℕ) :
    PolyB X (fun x => f x ^ n) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * n, fun x => ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (hf0 x) (ha x) n

theorem PolyB.const (hX : ∀ x, 2 ≤ X x) (c : ℝ) : PolyB X (fun _ => c) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, fun x => hn.le.trans ?_⟩
  exact pow_le_pow_left₀ (by norm_num) (hX x) n

theorem PolyB.base : PolyB X X := ⟨1, fun x => by simp⟩

theorem PolyB.max (hX : ∀ x, 2 ≤ X x) {f g : P → ℝ} (hf : PolyB X f) (hg : PolyB X g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) : PolyB X (fun x => max (f x) (g x)) :=
  (hf.add hX hg).mono (fun x => max_le_add_of_nonneg (hf0 x) (hg0 x))

theorem PolyB.ceil (hX : ∀ x, 2 ≤ X x) {f : P → ℝ} (hf : PolyB X f) (hf0 : ∀ x, 0 ≤ f x) :
    PolyB X (fun x => (⌈f x⌉₊ : ℝ)) :=
  ((hf.add hX (PolyB.const hX 1))).mono
    (fun x => (Nat.ceil_lt_add_one (hf0 x)).le)

end PolyB


end TwoMarksProof

end MultilinearJumps

end
