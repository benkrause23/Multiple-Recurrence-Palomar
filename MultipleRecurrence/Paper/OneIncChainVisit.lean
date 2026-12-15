module

public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1, Step 2: one visit of an interval

`visit_exists` (C2): repeat the update on one dyadic interval until the test holds. Each failure of
the test yields a legitimate update (the adjoint `D` with `χ` the sign of the inner average); it
decreases the energy of its slot on `J` by `a_i² C₀⁻² |J|`, so the process terminates. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncChain

/-- A dyadic interval is an integer interval. -/
theorem exists_Icc_of_grid {P J : Finset ℤ} (hJ : J ∈ dyadicGrid P) :
    ∃ lo hi : ℤ, J = Finset.Icc lo hi := by
  obtain ⟨-, s, K, k, j, -, -, -, rfl⟩ := Subdivision.mem_dyadicGrid.1 hJ
  exact ⟨_, _, rfl⟩

theorem card_pos_of_grid {P J : Finset ℤ} (hJ : J ∈ dyadicGrid P) : 0 < J.card :=
  Subdivision.card_pos_of_isDyadicIn (Subdivision.mem_dyadicGrid.1 hJ).2

/-- The adjoint of a valid update is bounded by `C₀`. -/
theorem abs_D_le {b : Fin m → ℤ} (hb0 : ∀ i, b i ≠ 0) {C₀ pstar : ℝ} {P : Finset ℤ}
    {up : Update m} (hv : up.Valid b C₀ pstar P) (y : ℤ) : |up.D b y| ≤ C₀ := by
  obtain ⟨hJ, hFJ, hFne, -, hadm, hχ, hu⟩ := hv
  obtain ⟨lo, hi, hJe⟩ := exists_Icc_of_grid hJ
  unfold Update.D
  rw [hJe] at hFJ hadm hu ⊢
  exact abs_signedAdjoint_le b up.slot (hb0 _) hFne hFJ up.N hadm up.χ hχ up.u hu y

theorem chainValid_valid {b : Fin m → ℤ} {C₀ pstar : ℝ} {P : Finset ℤ} {a lam : Fin m → ℝ}
    {v g : Fin m → ℤ → ℝ} {ups : List (Update m)} (h : ChainValid b C₀ pstar P a lam v g ups) :
    ∀ up ∈ ups, up.Valid b C₀ pstar P := by
  induction h with
  | nil g => simp
  | cons g up ups hv _ _ ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hv
    · exact ih u hu

/-- A point of the inner sum and the product splits at the slot `i`. -/
theorem prod_update_eq (b : Fin m → ℤ) (i : Fin m) (u : Fin m → ℤ → ℝ) (a : ℤ → ℝ) (x : ℤ)
    (n : ℕ) :
    ∏ j, Function.update u i a j (x + b j * n) =
      a (x + b i * n) * ∏ j ∈ Finset.univ.erase i, u j (x + b j * n) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The sign of a real number, as a real number of absolute value `≤ 1`. -/
noncomputable def sgn (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

theorem sgn_mul (t : ℝ) : sgn t * t = |t| := by
  unfold sgn
  split_ifs with h1 h2
  · rw [one_mul, abs_of_pos h1]
  · rw [neg_one_mul, abs_of_neg h2]
  · have : t = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    simp [this]

theorem abs_sgn_le (t : ℝ) : |sgn t| ≤ 1 := by
  unfold sgn
  split_ifs <;> simp

/-- A failure of the test produces a legitimate, strictly correlating update. -/
theorem exists_update {b : Fin m → ℤ} (hb0 : ∀ i, b i ≠ 0) {C₀ : ℝ} (pstar : ℝ) {P : Finset ℤ}
    (v : Fin m → ℤ → ℝ) (a : Fin m → ℝ) {J : Finset ℤ} (hJ : J ∈ dyadicGrid P)
    (g : Fin m → ℤ → ℝ) (h : ¬ TestHolds b C₀ pstar a v g J) :
    ∃ up : Update m, up.J = J ∧ up.Valid b C₀ pstar P ∧
      a up.slot * up.J.card < ∑ y ∈ up.J, (v up.slot y - g up.slot y) * up.D b y := by
  have _ := hb0
  unfold TestHolds at h
  push Not at h
  obtain ⟨i, F, N, u, hFJ, hcard, hadm, hu, hlt⟩ := h
  have hJpos : (0 : ℝ) < J.card := by exact_mod_cast card_pos_of_grid hJ
  have hFpos : 0 < F.card := by
    have : (0 : ℝ) < F.card :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hJpos) hcard
    exact_mod_cast this
  have hFne : F.Nonempty := Finset.card_pos.1 hFpos
  set inner : ℤ → ℝ := fun x => (N x : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N x),
    (v i (x + b i * n) - g i (x + b i * n)) * ∏ j ∈ Finset.univ.erase i, u j (x + b j * n)
    with hinner
  refine ⟨⟨i, J, F, N, fun x => sgn (inner x), u⟩, rfl,
    ⟨hJ, hFJ, hFne, hcard, hadm, fun x _ => abs_sgn_le _, fun j _ y _ => hu j y⟩, ?_⟩
  obtain ⟨lo, hi, hJe⟩ := exists_Icc_of_grid hJ
  change a i * J.card <
    ∑ y ∈ J, (v i y - g i y) * Update.D b ⟨i, J, F, N, fun x => sgn (inner x), u⟩ y
  unfold Update.D
  simp only
  rw [hJe] at hFJ hadm hJpos ⊢
  have hspec := signedAdjoint_spec b i hFne hFJ N hadm (fun x => sgn (inner x)) u
    (fun y => v i y - g i y)
  have hrhs : ∀ x ∈ F, sgn (inner x) *
      Paper.intAverage b (Function.update u i (fun y => v i y - g i y)) (N x) x = |inner x| := by
    intro x _
    rw [← sgn_mul]
    congr 1
    unfold Paper.intAverage
    simp_rw [prod_update_eq]
    rfl
  rw [Finset.sum_congr rfl hrhs] at hspec
  have hlt' : a i * (F.card : ℝ) < ∑ x ∈ F, |inner x| := by
    have hFr : (0 : ℝ) < F.card := by exact_mod_cast hFpos
    have this : a i < (F.card : ℝ)⁻¹ * ∑ x ∈ F, |inner x| := hlt
    rwa [lt_inv_mul_iff₀ hFr, mul_comm] at this
  have hcardF : (0 : ℝ) < F.card := by exact_mod_cast hFpos
  have h1 : a i < ((Finset.Icc lo hi).card : ℝ)⁻¹ * ∑ y ∈ Finset.Icc lo hi,
      (v i y - g i y) * signedAdjoint b i (Finset.Icc lo hi) F N (fun x => sgn (inner x)) u y := by
    rw [hspec]
    rwa [lt_inv_mul_iff₀ hcardF, mul_comm]
  rwa [lt_inv_mul_iff₀ hJpos, mul_comm] at h1

/-- The energy of slot `i` on `J` decreases by `a_i² C₀⁻² |J|` at an update of slot `i`. -/
theorem energy_step {b : Fin m → ℤ} (hb0 : ∀ i, b i ≠ 0) {C₀ pstar : ℝ} (hC : 0 < C₀)
    {P : Finset ℤ} (v : Fin m → ℤ → ℝ) (a lam : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (hlam : ∀ i, lam i = a i / C₀ ^ 2) {J : Finset ℤ} (g : Fin m → ℤ → ℝ) (up : Update m)
    (hJ : up.J = J) (hv : up.Valid b C₀ pstar P)
    (hcorr : a up.slot * up.J.card < ∑ y ∈ up.J, (v up.slot y - g up.slot y) * up.D b y)
    (i : Fin m) :
    ∑ y ∈ J, (v i y - (applyUpdate b lam g up) i y) ^ 2 +
        (if up.slot = i then a i ^ 2 / C₀ ^ 2 * J.card else 0) ≤
      ∑ y ∈ J, (v i y - g i y) ^ 2 := by
  by_cases hi : up.slot = i
  · subst hi
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hd := energy_decrement J J subset_rfl (v up.slot) (g up.slot) (up.D b) (ha up.slot) hC
      (fun y _ => abs_D_le hb0 hv y) (by rwa [hJ] at hcorr)
    have : ∑ y ∈ J, (v up.slot y - (applyUpdate b lam g up) up.slot y) ^ 2 =
        ∑ y ∈ J, (v up.slot y - (g up.slot y +
          if y ∈ J then a up.slot / C₀ ^ 2 * up.D b y else 0)) ^ 2 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      simp [applyUpdate, hy, hJ, hlam]
    rw [this]
    linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), add_zero]
    refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
    simp [applyUpdate, Ne.symm hi]

end OneIncChain

/-- (C2) one visit of an interval: repeat the update until the test holds; each update lowers the
energy of its slot by `a_i² C₀⁻² |J|`. -/
theorem visit_exists (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (pstar : ℝ) (P : Finset ℤ) (hP : Paper.IsDyadicRoot P) (v : Fin m → ℤ → ℝ)
    (a lam : Fin m → ℝ) (ha : ∀ i, 0 < a i) (hlam : ∀ i, lam i = a i / C₀ ^ 2)
    (J : Finset ℤ) (hJ : J ∈ dyadicGrid P) (g : Fin m → ℤ → ℝ) :
    ∃ ups : List (Update m), (∀ up ∈ ups, up.J = J) ∧ ChainValid b C₀ pstar P a lam v g ups ∧
      TestHolds b C₀ pstar a v (ups.foldl (applyUpdate b lam) g) J ∧
      ∀ i, ((ups.filter fun up => decide (up.slot = i)).length : ℝ) *
          (a i ^ 2 / C₀ ^ 2 * J.card) ≤
        ∑ y ∈ J, (v i y - g i y) ^ 2 -
          ∑ y ∈ J, (v i y - (ups.foldl (applyUpdate b lam) g) i y) ^ 2 := by
  have _ := hP
  have hC : 0 < C₀ := by linarith
  have hJpos : (0 : ℝ) < J.card := by exact_mod_cast OneIncChain.card_pos_of_grid hJ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (fun i => a i ^ 2 / C₀ ^ 2 * J.card) Finset.univ_nonempty
  set δ : ℝ := a i0 ^ 2 / C₀ ^ 2 * J.card with hδ
  have hδpos : 0 < δ := by have := ha i0; positivity
  have hδle : ∀ i, δ ≤ a i ^ 2 / C₀ ^ 2 * J.card := fun i => hi0 i (Finset.mem_univ i)
  set E : (Fin m → ℤ → ℝ) → ℝ := fun g' => ∑ i, ∑ y ∈ J, (v i y - g' i y) ^ 2 with hE
  have hE0 : ∀ g', 0 ≤ E g' := fun g' =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have key : ∀ n : ℕ, ∀ g' : Fin m → ℤ → ℝ, E g' < n * δ →
      ∃ ups : List (Update m), (∀ up ∈ ups, up.J = J) ∧ ChainValid b C₀ pstar P a lam v g' ups ∧
        TestHolds b C₀ pstar a v (ups.foldl (applyUpdate b lam) g') J ∧
        ∀ i, ((ups.filter fun up => decide (up.slot = i)).length : ℝ) *
            (a i ^ 2 / C₀ ^ 2 * J.card) ≤
          ∑ y ∈ J, (v i y - g' i y) ^ 2 -
            ∑ y ∈ J, (v i y - (ups.foldl (applyUpdate b lam) g') i y) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro g' h
      have := hE0 g'
      simp at h
      linarith
    | succ n ih =>
      intro g' hg'
      by_cases hT : TestHolds b C₀ pstar a v g' J
      · exact ⟨[], by simp, ChainValid.nil _, by simpa using hT, by simp⟩
      · obtain ⟨up, hupJ, hvalid, hcorr⟩ := OneIncChain.exists_update hb0 pstar v a hJ g' hT
        have hstep := OneIncChain.energy_step hb0 hC v a lam ha hlam g' up hupJ hvalid hcorr
        set g'' := applyUpdate b lam g' up with hg''
        have hEdec : E g'' + δ ≤ E g' := by
          have h1 : ∑ i, (∑ y ∈ J, (v i y - g'' i y) ^ 2 +
              (if up.slot = i then a i ^ 2 / C₀ ^ 2 * J.card else 0)) ≤
              ∑ i, ∑ y ∈ J, (v i y - g' i y) ^ 2 :=
            Finset.sum_le_sum fun i _ => hstep i
          rw [Finset.sum_add_distrib] at h1
          have h2 : ∑ i : Fin m, (if up.slot = i then a i ^ 2 / C₀ ^ 2 * J.card else 0) =
              a up.slot ^ 2 / C₀ ^ 2 * J.card := by
            simp [Finset.sum_ite_eq]
          rw [h2] at h1
          have := hδle up.slot
          change E g'' + δ ≤ E g'
          simp only [hE]
          linarith
        have hE'' : E g'' < n * δ := by
          have : (((n + 1 : ℕ) : ℝ)) * δ = n * δ + δ := by push_cast; ring
          rw [this] at hg'
          linarith
        obtain ⟨ups, h1, h2, h3, h4⟩ := ih g'' hE''
        refine ⟨up :: ups, ?_, ChainValid.cons g' up ups hvalid hcorr h2, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact hupJ
          · exact h1 u hu
        · simpa using h3
        · intro i
          have h5 := h4 i
          have h6 := hstep i
          simp only [List.foldl_cons, List.filter_cons]
          by_cases hi : up.slot = i
          · subst hi
            simp only [decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h6
            nlinarith
          · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at h6
            nlinarith
  refine key (⌈E g / δ⌉₊ + 1) g ?_
  have : E g / δ ≤ ⌈E g / δ⌉₊ := Nat.le_ceil _
  have h2 : E g ≤ ⌈E g / δ⌉₊ * δ := by rwa [div_le_iff₀ hδpos] at this
  push_cast
  nlinarith

end MultilinearJumps

end
