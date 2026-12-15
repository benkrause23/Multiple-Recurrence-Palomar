module

public import MultipleRecurrence.Analysis.TrialModel
public import MultipleRecurrence.Analysis.ProgressionLemmas
public import MultipleRecurrence.Analysis.EdgeMasses
public import MultipleRecurrence.Analysis.SiteSampling
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # The escape probability of one trial (descent of Theorem 8.1)

For a proper subspace `W'` of the site span at the marked site `(i, y, u)`, the trial's returned
vector escapes `W'` with probability at least `γ / (d D)` (source lines 796–798). The proof sums out
the randomness the returned vector does not read, reindexes the remaining sum over the edges of
`Q` meeting the site, and applies `escape_probability_ge`. -/

@[expose] public section

namespace MultilinearJumps.Progression

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {m : ℕ} {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d : ℕ}
variable {q : ℕ} [NeZero q] {R : Type} [Fintype R] [DecidableEq R]

namespace TrialEscape


private lemma sum_pi_single {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (p : I → V → ℝ) (hp1 : ∀ i, ∑ v, p i v = 1) (k₀ : I) (H : V → ℝ) :
    ∑ ω : I → V, (∏ i, p i (ω i)) * H (ω k₀) = ∑ v, p k₀ v * H v := by
  have h1 : ∀ ω : I → V, (∏ i, p i (ω i)) * H (ω k₀) =
      ∏ i, (if i = k₀ then p i (ω i) * H (ω i) else p i (ω i)) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ p i (ω i)) (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ if i = k₀ then p i (ω i) * H (ω i) else p i (ω i)) (Finset.mem_univ k₀)]
    simp only [ite_true]
    rw [mul_right_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (x : V) ↦ if i = k₀ then p i x * H x else p i x)]
  rw [Finset.prod_eq_single k₀]
  · simp
  · intro i _ hi
    simp [hi, hp1]
  · simp

variable (b : Fin m → ℤ) (h : (i : Fin m) → Ω i → ZMod q → ℝ) (π : R → ℝ)
  (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q))
  (D : ℝ) (i : Fin m) (y : ZMod q) (u : Ω i) (n : ZMod q)

private lemma accLaw_sum_one (τ : (a : Fin m) → Ω a) :
    ∑ o, accLaw b h π T L Q D i y u n τ o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [accLaw]

private lemma sum_draws (μ : (a : Fin m) → Ω a) (G : Option (R × Fin d) → ℝ) :
    ∑ ω : ((a : Fin m) → Ω a) → Option (R × Fin d),
      (∏ τ, accLaw b h π T L Q D i y u n τ (ω τ)) * G (ω μ) =
    ∑ o, accLaw b h π T L Q D i y u n μ o * G o :=
  sum_pi_single (fun τ o ↦ accLaw b h π T L Q D i y u n τ o)
    (fun τ ↦ accLaw_sum_one b h π T L Q D i y u n τ) μ G

/-- The vector returned on observing the tuple `μ` and the draw `o`. -/
private noncomputable def vecO (μ : (a : Fin m) → Ω a) : Option (R × Fin d) → Amb Ω d
  | none => 0
  | some (e, k) =>
    open Classical in
    if (e, y - (b i : ZMod q) * n, n) ∈ Q ∧ T e = μ then
      dirBasis L (e, y - (b i : ZMod q) * n, n) i y u k
    else 0

private lemma trialVec_eq (μ : (a : Fin m) → Ω a)
    (ω : ((a : Fin m) → Ω a) → Option (R × Fin d)) (hμ : μ i = u) :
    trialVec b T L Q i y u n (μ, ω) = vecO b T L Q i y u n μ (ω μ) := by
  have hw : withSlot μ i u = μ := by
    simp only [withSlot]
    exact Function.update_eq_self_iff.mpr hμ.symm
  simp only [trialVec, hw]
  rcases ω μ with _ | ⟨e, k⟩
  · rfl
  · simp only [vecO]

variable (W' : Submodule ℝ (Amb Ω d))

open Classical in
private lemma accSome_mul_ind (μ : (a : Fin m) → Ω a) (hμ : μ i = u) (e : R) (k : Fin d) :
    accSome b h π T L Q D i y u n μ e k *
        (if vecO b T L Q i y u n μ (some (e, k)) ∈ W' then 0 else 1) =
      accSome b h π T L Q D i y u n μ e k *
        (if dirBasis L (e, y - (b i : ZMod q) * n, n) i y u k ∈ W' then 0 else 1) := by
  have hw : withSlot μ i u = μ := by
    simp only [withSlot]
    exact Function.update_eq_self_iff.mpr hμ.symm
  by_cases hc : (e, y - (b i : ZMod q) * n, n) ∈ Q ∧ T e = μ
  · simp only [vecO, ite_eq_left hc]
  · have : accSome b h π T L Q D i y u n μ e k = 0 := by
      unfold accSome
      rw [ite_eq_right]
      rintro ⟨h1, h2, -⟩
      exact hc ⟨h1, by rw [h2, hw]⟩
    rw [this]
    simp

open Classical in
private lemma sum_option_acc (μ : (a : Fin m) → Ω a) (hμ : μ i = u) :
    ∑ o, accLaw b h π T L Q D i y u n μ o *
        (if vecO b T L Q i y u n μ o ∈ W' then 0 else 1) =
      ∑ e, ∑ k, accSome b h π T L Q D i y u n μ e k *
        (if dirBasis L (e, y - (b i : ZMod q) * n, n) i y u k ∈ W' then 0 else 1) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have h0 : vecO b T L Q i y u n μ none = 0 := rfl
  simp only [h0, W'.zero_mem, ite_true, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← accSome_mul_ind b h π T L Q D i y u n W' μ hμ e k]
  rfl

open Classical in
private lemma sum_xi_step :
    ∑ ξ : TrialRand Ω R d, (q : ℝ)⁻¹ * trialLaw b h π T L Q D i y u n ξ *
        (if trialVec b T L Q i y u n ξ ∈ W' then 0 else 1) =
      ∑ μ : (a : Fin m) → Ω a, if μ i = u then
        (q : ℝ)⁻¹ * (∏ a ∈ Finset.univ.erase i,
          h a (μ a) (y + ((b a - b i : ℤ) : ZMod q) * n)) *
        ∑ e, ∑ k, accSome b h π T L Q D i y u n μ e k *
          (if dirBasis L (e, y - (b i : ZMod q) * n, n) i y u k ∈ W' then 0 else 1)
      else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ i = u
  · simp only [hμ, ite_true]
    have h1 : ∀ ω : ((a : Fin m) → Ω a) → Option (R × Fin d),
        (q : ℝ)⁻¹ * trialLaw b h π T L Q D i y u n (μ, ω) *
          (if trialVec b T L Q i y u n (μ, ω) ∈ W' then 0 else 1) =
        ((q : ℝ)⁻¹ * ∏ a ∈ Finset.univ.erase i,
            h a (μ a) (y + ((b a - b i : ℤ) : ZMod q) * n)) *
          ((∏ τ, accLaw b h π T L Q D i y u n τ (ω τ)) *
            (if vecO b T L Q i y u n μ (ω μ) ∈ W' then 0 else 1)) := by
      intro ω
      rw [trialVec_eq b T L Q i y u n μ ω hμ]
      simp only [trialLaw, hμ, ite_true, one_mul]
      ring
    simp only [h1]
    rw [← Finset.mul_sum,
      sum_draws b h π T L Q D i y u n μ (fun o ↦ if vecO b T L Q i y u n μ o ∈ W' then 0 else 1),
      sum_option_acc b h π T L Q D i y u n W' μ hμ]
  · simp [trialLaw, hμ]

open Classical in
private lemma accSome_eq_zero (μ : (a : Fin m) → Ω a) (hμ : μ i = u) (e : R) (k : Fin d)
    (hne : T e ≠ μ) : accSome b h π T L Q D i y u n μ e k = 0 := by
  have hw : withSlot μ i u = μ := by
    simp only [withSlot]
    exact Function.update_eq_self_iff.mpr hμ.symm
  unfold accSome
  rw [ite_eq_right]
  rintro ⟨-, h2, -⟩
  exact hne (by rw [h2, hw])

open Classical in
private lemma collapse_marks (F : R → Fin d → ℝ) (A : ((a : Fin m) → Ω a) → ℝ) :
    ∑ μ : (a : Fin m) → Ω a, (if μ i = u then A μ * ∑ e, ∑ k, accSome b h π T L Q D i y u n μ e k *
        F e k else 0) =
      ∑ e, ∑ k, if T e i = u then A (T e) * (accSome b h π T L Q D i y u n (T e) e k * F e k)
        else 0 := by
  have h1 : ∀ μ : (a : Fin m) → Ω a, (if μ i = u then A μ * ∑ e, ∑ k,
      accSome b h π T L Q D i y u n μ e k * F e k else 0) =
      ∑ e, ∑ k, if μ i = u then A μ * (accSome b h π T L Q D i y u n μ e k * F e k) else 0 := by
    intro μ
    by_cases hμ : μ i = u
    · simp [hμ, Finset.mul_sum]
    · simp [hμ]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single_of_mem (T e) (Finset.mem_univ _)]
  intro μ _ hne
  by_cases hμ : μ i = u
  · rw [accSome_eq_zero b h π T L Q D i y u n μ hμ e k (Ne.symm hne)]
    simp
  · simp [hμ]

open Classical in
private lemma key_identity (hD : 0 < D) (hr : 0 < h i u y) (e : R) (k : Fin d) (hTe : T e i = u) :
    (q : ℝ)⁻¹ * (∏ a ∈ Finset.univ.erase i, h a (T e a) (y + ((b a - b i : ℤ) : ZMod q) * n)) *
        accSome b h π T L Q D i y u n (T e) e k =
      if (e, y - (b i : ZMod q) * n, n) ∈ Q ∧
          k.val < Module.finrank ℝ (dir L (e, y - (b i : ZMod q) * n, n) (Sum.inr ⟨i, (y, u)⟩))
      then edgeMass b h π T (e, y - (b i : ZMod q) * n, n) / (D * ((q : ℝ)⁻¹ * h i u y)) /
        Module.finrank ℝ (dir L (e, y - (b i : ZMod q) * n, n) (Sum.inr ⟨i, (y, u)⟩))
      else 0 := by
  have hw : withSlot (T e) i u = T e := by
    simp only [withSlot]
    exact Function.update_eq_self_iff.mpr hTe.symm
  by_cases hc : (e, y - (b i : ZMod q) * n, n) ∈ Q ∧
      k.val < Module.finrank ℝ (dir L (e, y - (b i : ZMod q) * n, n) (Sum.inr ⟨i, (y, u)⟩))
  · rw [ite_eq_left hc]
    unfold accSome
    rw [ite_eq_left ⟨hc.1, hw.symm, hc.2⟩, hw]
    have hpos : 0 < h i (T e i) (y - (b i : ZMod q) * n + (b i : ZMod q) * n) := by
      rw [hTe, sub_add_cancel]; exact hr
    have hsg := site_generation_probability b Ω q h i (T e) (y - (b i : ZMod q) * n) n hpos
    rw [hTe, sub_add_cancel] at hsg
    have hP : ∏ a ∈ Finset.univ.erase i, h a (T e a) (y + ((b a - b i : ℤ) : ZMod q) * n) =
        ∏ a ∈ Finset.univ.erase i, h a (T e a) (y - (b i : ZMod q) * n + (b a : ZMod q) * n) := by
      refine Finset.prod_congr rfl fun a _ => ?_
      have : y + ((b a - b i : ℤ) : ZMod q) * n = y - (b i : ZMod q) * n + (b a : ZMod q) * n := by
        push_cast; ring
      rw [this]
    rw [hP, hsg]
    have hem : edgeMass b h π T (e, y - (b i : ZMod q) * n, n) =
        (π e / ∑ x : ZMod q, ∑ n : ZMod q,
          (q : ℝ)⁻¹ ^ 2 * ∏ a, h a (T e a) (x + (b a : ZMod q) * n)) *
        ((q : ℝ)⁻¹ ^ 2 * ∏ a, h a (T e a) (y - (b i : ZMod q) * n + (b a : ZMod q) * n)) := by
      unfold edgeMass
      ring
    rw [hem]
    generalize (π e / ∑ x : ZMod q, ∑ n : ZMod q,
          (q : ℝ)⁻¹ ^ 2 * ∏ a, h a (T e a) (x + (b a : ZMod q) * n)) = c
    generalize ((q : ℝ)⁻¹ ^ 2 * ∏ a, h a (T e a) (y - (b i : ZMod q) * n + (b a : ZMod q) * n)) = A
    generalize Module.finrank ℝ (dir L (e, y - (b i : ZMod q) * n, n) (Sum.inr ⟨i, (y, u)⟩)) = f
    have hr' : (q : ℝ)⁻¹ * h i u y ≠ 0 := by
      have : (0 : ℝ) < (q : ℝ)⁻¹ := by
        have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        positivity
      positivity
    by_cases hA : A = 0
    · simp [hA]
    · have := hD.ne'
      field_simp
  · rw [ite_eq_right hc]
    unfold accSome
    rw [ite_eq_right (fun h' => hc ⟨h'.1, h'.2.2⟩), mul_zero]

open Classical in
private lemma sum_n_step (hD : 0 < D) (hr : 0 < h i u y) :
    ∑ ξ : TrialRand Ω R d, (q : ℝ)⁻¹ * trialLaw b h π T L Q D i y u n ξ *
        (if trialVec b T L Q i y u n ξ ∈ W' then 0 else 1) =
      ∑ e, ∑ k, if T e i = u then
        (if (e, y - (b i : ZMod q) * n, n) ∈ Q ∧
          k.val < Module.finrank ℝ (dir L (e, y - (b i : ZMod q) * n, n) (Sum.inr ⟨i, (y, u)⟩))
        then edgeMass b h π T (e, y - (b i : ZMod q) * n, n) / (D * ((q : ℝ)⁻¹ * h i u y)) /
          Module.finrank ℝ (dir L (e, y - (b i : ZMod q) * n, n) (Sum.inr ⟨i, (y, u)⟩))
        else 0) *
          (if dirBasis L (e, y - (b i : ZMod q) * n, n) i y u k ∈ W' then 0 else 1)
      else 0 := by
  refine (sum_xi_step b h π T L Q D i y u n W').trans
    ((collapse_marks b h π T L Q D i y u n
      (fun e k ↦ if dirBasis L (e, y - (b i : ZMod q) * n, n) i y u k ∈ W' then 0 else 1)
      (fun μ ↦ (q : ℝ)⁻¹ * ∏ a ∈ Finset.univ.erase i,
          h a (μ a) (y + ((b a - b i : ℤ) : ZMod q) * n))).trans ?_)
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hT : T e i = u
  · simp only [hT, ite_true]
    rw [← key_identity b h π T L Q D i y u n hD hr e k hT]
    ring
  · simp [hT]

private lemma finrank_dir_le (en : R × ZMod q × ZMod q) :
    Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q)) ≤ d := by
  have h1 := Submodule.finrank_mono (dir_le_vblock L en (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q))
  have h2 : Module.finrank ℝ (vblock (Ω := Ω) (d := d) (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q)) = d :=
    finrank_blockE i u
  omega

open Classical in
/-- The fixed basis of the direction of `en` at the site, as a finset. -/
private noncomputable def basisOf (en : R × ZMod q × ZMod q) : Finset (Amb Ω d) :=
  (Finset.univ.filter (fun k : Fin d ↦
    k.val < Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩)))).image (dirBasis L en i y u)

private lemma dirBasis_injOn (en : R × ZMod q × ZMod q) :
    Set.InjOn (dirBasis L en i y u)
      {k : Fin d | k.val < Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩))} := by
  intro k1 hk1 k2 hk2 heq
  have hk1' : k1.val < Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩)) := hk1
  have hk2' : k2.val < Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩)) := hk2
  simp only [dirBasis, dite_eq_left hk1', dite_eq_left hk2'] at heq
  have := (Module.finBasis ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩))).injective (Subtype.ext heq)
  exact Fin.ext (by simpa using congrArg Fin.val this)

private lemma dir_le_span_basisOf (en : R × ZMod q × ZMod q) :
    dir L en (Sum.inr ⟨i, (y, u)⟩) ≤ Submodule.span ℝ (basisOf L i y u en : Set (Amb Ω d)) := by
  classical
  set P := dir L en (Sum.inr ⟨i, (y, u)⟩) with hP
  have h1 : P = Submodule.span ℝ (P.subtype '' Set.range (Module.finBasis ℝ P)) := by
    rw [← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]
  rw [h1]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  have hj : j.val < d := lt_of_lt_of_le j.2 (finrank_dir_le L i y u en)
  simp only [basisOf, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
  refine ⟨⟨j.val, hj⟩, j.2, ?_⟩
  have hj2 : j.val < Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩)) := j.2
  simp [dirBasis, hj2]
  rfl

open Classical in
private lemma inner_sum (en : R × ZMod q × ZMod q) (c : ℝ) :
    ∑ k : Fin d, (if k.val < Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩))
        then c / Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩)) else 0) *
        (if dirBasis L en i y u k ∈ W' then 0 else 1) =
      c * ((((basisOf L i y u en).filter (fun v ↦ v ∉ W')).card : ℝ) /
        (basisOf L i y u en).card) := by
  set f := Module.finrank ℝ (dir L en (Sum.inr ⟨i, (y, u)⟩)) with hf
  have hfd : f ≤ d := finrank_dir_le L i y u en
  set K : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ k.val < f) with hK
  have hKc : K.card = f := by
    rw [hK, Fin.card_filter_val_lt]; omega
  have hinj : Set.InjOn (dirBasis L en i y u) (K : Set (Fin d)) := by
    intro k1 hk1 k2 hk2 heq
    exact dirBasis_injOn L i y u en
      (by simpa [hK] using hk1) (by simpa [hK] using hk2) heq
  have hB : basisOf L i y u en = K.image (dirBasis L en i y u) := rfl
  have hcard : (basisOf L i y u en).card = f := by
    rw [hB, Finset.card_image_of_injOn hinj, hKc]
  have hfilt : ((basisOf L i y u en).filter (fun v ↦ v ∉ W')).card =
      (K.filter (fun k ↦ dirBasis L en i y u k ∉ W')).card := by
    rw [hB, Finset.filter_image, Finset.card_image_of_injOn]
    exact hinj.mono (by intro k hk; exact Finset.mem_of_mem_filter k hk)
  rw [hcard, hfilt]
  have h1 : ∀ k : Fin d, (if k.val < f then c / f else 0) *
      (if dirBasis L en i y u k ∈ W' then 0 else 1) =
      if k ∈ K then (c / f) * (if dirBasis L en i y u k ∈ W' then 0 else 1) else 0 := by
    intro k
    by_cases hk : k.val < f <;> simp [hK, hk]
  simp_rw [h1]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have h2 : ∑ k ∈ Finset.univ.filter (fun k ↦ k ∈ K),
      (if dirBasis L en i y u k ∈ W' then (0 : ℝ) else 1) =
      ((K.filter (fun k ↦ dirBasis L en i y u k ∉ W')).card : ℝ) := by
    have : Finset.univ.filter (fun k ↦ k ∈ K) = K := by ext; simp
    rw [this]
    simp_rw [← ite_not (dirBasis L en i y u _ ∈ W') ]
    rw [Finset.sum_boole]
  rw [h2]
  ring

open Classical in
private lemma sum_edges (G : R × ZMod q × ZMod q → ℝ) :
    ∑ en ∈ Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en), G en =
      ∑ n : ZMod q, ∑ e : R,
        if (e, y - (b i : ZMod q) * n, n) ∈ Q ∧ T e i = u then
          G (e, y - (b i : ZMod q) * n, n) else 0 := by
  have h1 : ∑ en ∈ Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en), G en =
      ∑ en : R × ZMod q × ZMod q,
        if en ∈ Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en)
        then G en else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext en; simp
  rw [h1]
  calc _ = ∑ e : R, ∑ x : ZMod q, ∑ n : ZMod q,
        if (e, x, n) ∈ Q.filter
          (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en)
        then G (e, x, n) else 0 := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    _ = ∑ e : R, ∑ n : ZMod q, ∑ x : ZMod q,
        if (e, x, n) ∈ Q.filter
          (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en)
        then G (e, x, n) else 0 := Finset.sum_congr rfl (fun e _ => Finset.sum_comm)
    _ = _ := ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  have hmem : ∀ x : ZMod q, (e, x, n) ∈ Q.filter
      (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en) ↔
      ((e, x, n) ∈ Q ∧ T e i = u ∧ x + (b i : ZMod q) * n = y) := by
    intro x
    rw [Finset.mem_filter, mem_meets_inr]
  rw [Finset.sum_eq_single_of_mem (y - (b i : ZMod q) * n) (Finset.mem_univ _)]
  · by_cases hc : (e, y - (b i : ZMod q) * n, n) ∈ Q ∧ T e i = u
    · rw [ite_eq_left ((hmem _).2 ⟨hc.1, hc.2, by ring⟩), ite_eq_left hc]
    · rw [ite_eq_right (fun h' => hc (by have := (hmem _).1 h'; exact ⟨this.1, this.2.1⟩)),
        ite_eq_right hc]
  · intro x _ hx
    rw [ite_eq_right]
    intro h'
    have := ((hmem x).1 h').2.2
    exact hx (by rw [← this]; ring)

private lemma edgeMass_nonneg (hh0 : ∀ i u y, 0 ≤ h i u y) (hπ0 : ∀ e, 0 ≤ π e)
    (en : R × ZMod q × ZMod q) : 0 ≤ edgeMass b h π T en := by
  have hq : (0 : ℝ) ≤ (q : ℝ)⁻¹ ^ 2 := by positivity
  unfold edgeMass
  refine div_nonneg (mul_nonneg (hπ0 _) (mul_nonneg hq (Finset.prod_nonneg fun a _ => hh0 _ _ _)))
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg hq (Finset.prod_nonneg fun a _ => hh0 _ _ _))

end TrialEscape

open Classical in
theorem trial_escape (b : Fin m → ℤ) (hd : 1 ≤ d) (h : (i : Fin m) → Ω i → ZMod q → ℝ)
    (hh0 : ∀ i u y, 0 ≤ h i u y) (hh1 : ∀ i y, ∑ u, h i u y = 1) (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) (Q : Finset (R × ZMod q × ZMod q))
    {D : ℝ} (hD : 0 < D)
    (hπD : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    {γ : ℝ} (hγ : 0 ≤ γ) (i : Fin m) (y : ZMod q) (u : Ω i) (hr : 0 < h i u y)
    (hpruned : ∀ W : Submodule ℝ (Amb Ω d), W < siteSpan b T L Q i y u →
      γ * ((q : ℝ)⁻¹ * h i u y) ≤
        ∑ en ∈ Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en ∧
          ¬ dir L en (Sum.inr ⟨i, (y, u)⟩) ≤ W), edgeMass b h π T en)
    (W' : Submodule ℝ (Amb Ω d)) (hW' : W' ≤ siteSpan b T L Q i y u)
    (hne : W' ≠ siteSpan b T L Q i y u) :
    γ / (d * D) ≤ ∑ n : ZMod q, ∑ ξ : TrialRand Ω R d,
      (q : ℝ)⁻¹ * trialLaw b h π T L Q D i y u n ξ *
      (if trialVec b T L Q i y u n ξ ∈ W' then 0 else 1) := by
  have _ := hh1
  have _ := hπD
  have _ := hγ
  set s := Q.filter (fun en ↦ (Sum.inr ⟨i, (y, u)⟩ : Vertex Ω q) ∈ meets b T en) with hs
  have hr' : 0 < (q : ℝ)⁻¹ * h i u y := by
    have : (0 : ℝ) < (q : ℝ)⁻¹ := by
      have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      positivity
    positivity
  have hnn := TrialEscape.edgeMass_nonneg b h π T hh0 hπ0
  have hmass : γ * ((q : ℝ)⁻¹ * h i u y) ≤
      ∑ en ∈ s.filter (fun en ↦ ¬ Submodule.span ℝ
        (TrialEscape.basisOf L i y u en : Set (Amb Ω d)) ≤ W'), edgeMass b h π T en := by
    refine (hpruned W' (lt_of_le_of_ne hW' hne)).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun en _ _ => hnn en)
    intro en hen
    rw [Finset.mem_filter] at hen
    rw [Finset.mem_filter, hs, Finset.mem_filter]
    refine ⟨⟨hen.1, hen.2.1⟩, fun hle => hen.2.2 ?_⟩
    exact (TrialEscape.dir_le_span_basisOf L i y u en).trans hle
  have hcard : ∀ en ∈ s, (TrialEscape.basisOf L i y u en).card ≤ d := by
    intro en _
    unfold TrialEscape.basisOf
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  have hesc := escape_probability_ge (V := Amb Ω d) s (fun en ↦ edgeMass b h π T en)
    (fun en _ => hnn en) (TrialEscape.basisOf L i y u) hd hcard W' hD hr' hmass
  refine hesc.trans (le_of_eq ?_)
  rw [hs, TrialEscape.sum_edges b T Q i y u (fun en ↦
    edgeMass b h π T en / (D * ((q : ℝ)⁻¹ * h i u y)) *
    ((((TrialEscape.basisOf L i y u en).filter (fun v ↦ v ∉ W')).card : ℝ) /
      (TrialEscape.basisOf L i y u en).card))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [TrialEscape.sum_n_step b h π T L Q D i y u n W' hD hr]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hc : (e, y - (b i : ZMod q) * n, n) ∈ Q ∧ T e i = u
  · rw [ite_eq_left hc]
    have := TrialEscape.inner_sum L i y u W' (e, y - (b i : ZMod q) * n, n)
      (edgeMass b h π T (e, y - (b i : ZMod q) * n, n) / (D * ((q : ℝ)⁻¹ * h i u y)))
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hc.2, hc.1]
  · rw [ite_eq_right hc]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hT : T e i = u
    · have hQ : (e, y - (b i : ZMod q) * n, n) ∉ Q := fun hq => hc ⟨hq, hT⟩
      simp [hT, hQ]
    · simp [hT]

end MultilinearJumps.Progression

end
