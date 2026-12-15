module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Expect
public import MultipleRecurrence.Nilseq.Motion

/-!
# Property N4 layer: the motion base case

In degree zero the nilmanifold is a point, the probe is a bounded function of `v₀` and of the
residues of `v₁, v₂` modulo `r`, and the two box means differ by at most `8 r / T₀`.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

set_option linter.style.longLine false

set_option linter.unusedSectionVars false

namespace MultilinearJumps.Nilseq

namespace W58C

section degreeZero

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem subsingleton_space (D : RationalFilteredNilmanifold L 0 d) : Subsingleton D.Space := by
  have hL : Subsingleton L := by
    refine ⟨fun a b => ?_⟩
    have h1 : D.filtration.layer 1 = ⊤ := D.filtration.one_eq_top
    have h2 : D.filtration.layer (0 + 1) = ⊥ := D.filtration.terminal
    have ha : a ∈ D.filtration.layer 1 := by rw [h1]; trivial
    have hb : b ∈ D.filtration.layer 1 := by rw [h1]; trivial
    have h2' : D.filtration.layer 1 = ⊥ := h2
    rw [h2'] at ha hb
    simp only [Submodule.mem_bot] at ha hb
    rw [ha, hb]
  have hR : Subsingleton (ℝ ⊗[ℚ] L) := inferInstance
  have hG : Subsingleton D.RealGroup := by
    refine ⟨fun a b => ?_⟩
    apply NilpotentLieBCHGroup.ext
    exact Subsingleton.elim _ _
  exact Function.Surjective.subsingleton (QuotientGroup.mk_surjective (s := D.realLattice))

end degreeZero


section periodic

theorem sum_Ico_int_consecutive (h : ℤ → ℂ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ x ∈ Finset.Ico m n, h x + ∑ x ∈ Finset.Ico n k, h x = ∑ x ∈ Finset.Ico m k, h x := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive m n k),
    Finset.Ico_union_Ico_eq_Ico hmn hnk]

theorem sum_Ico_periodic (r : ℕ) (h : ℤ → ℂ) (hp : ∀ x, h (x + r) = h x) (k : ℕ) :
    ∑ x ∈ Finset.Ico (1 : ℤ) (1 + (k * r : ℕ)), h x = k • ∑ x ∈ Finset.Ico (1 : ℤ) (1 + r), h x := by
  have hper : Function.Periodic h (r : ℤ) := hp
  induction k with
  | zero => simp
  | succ k ih =>
    have hdisj := sum_Ico_int_consecutive h (show (1 : ℤ) ≤ 1 + (k * r : ℕ) by omega)
      (show (1 + (k * r : ℕ) : ℤ) ≤ 1 + ((k + 1) * r : ℕ) by push_cast; nlinarith [Nat.zero_le r])
    rw [← hdisj, ih]
    have hshift : ∑ x ∈ Finset.Ico (1 + (k * r : ℕ) : ℤ) (1 + ((k + 1) * r : ℕ)), h x =
        ∑ x ∈ Finset.Ico (1 : ℤ) (1 + r), h x := by
      have := Finset.sum_Ico_add' h (1 : ℤ) (1 + r) ((k * r : ℕ) : ℤ)
      have e : (1 + ((k + 1) * r : ℕ) : ℤ) = 1 + r + ((k * r : ℕ) : ℤ) := by push_cast; ring
      rw [e, ← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := (hper.nat_mul k) x
      simpa [Nat.cast_mul] using this
    rw [hshift, succ_nsmul]

theorem norm_mean_Ico_sub_le (r : ℕ) (hr : 1 ≤ r) (h : ℤ → ℂ) (hp : ∀ x, h (x + r) = h x)
    (hb : ∀ x, ‖h x‖ ≤ 1) (N : ℕ) (hN : 0 < N) :
    ‖(𝔼 x ∈ Finset.Ico (1 : ℤ) (1 + N), h x) - 𝔼 x ∈ Finset.Ico (1 : ℤ) (1 + r), h x‖ ≤
      2 * r / N := by
  set P := ∑ x ∈ Finset.Ico (1 : ℤ) (1 + r), h x with hP
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hPn : ‖P‖ ≤ r := by
    calc ‖P‖ ≤ ∑ x ∈ Finset.Ico (1 : ℤ) (1 + r), ‖h x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ Finset.Ico (1 : ℤ) (1 + r), (1 : ℝ) := Finset.sum_le_sum fun x _ => hb x
      _ = r := by simp
  set k := N / r with hk
  set ρ := N % r with hρ
  have hNe : N = k * r + ρ := by rw [hk, hρ]; rw [mul_comm]; exact (Nat.div_add_mod N r).symm
  have hρr : ρ < r := Nat.mod_lt _ hr
  have hsum : ∑ x ∈ Finset.Ico (1 : ℤ) (1 + N), h x =
      k • P + ∑ x ∈ Finset.Ico (1 + (k * r : ℕ) : ℤ) (1 + N), h x := by
    rw [← sum_Ico_periodic r h hp k, sum_Ico_int_consecutive]
    · omega
    · have : k * r ≤ N := by omega
      omega
  set E := ∑ x ∈ Finset.Ico (1 + (k * r : ℕ) : ℤ) (1 + N), h x with hE
  have hEn : ‖E‖ ≤ ρ := by
    calc ‖E‖ ≤ ∑ x ∈ Finset.Ico (1 + (k * r : ℕ) : ℤ) (1 + N), ‖h x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ Finset.Ico (1 + (k * r : ℕ) : ℤ) (1 + N), (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => hb x
      _ = ρ := by
        simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
        have : (1 + (N : ℤ) - (1 + ((k * r : ℕ) : ℤ))).toNat = ρ := by omega
        rw [this]
  have hmean : (𝔼 x ∈ Finset.Ico (1 : ℤ) (1 + N), h x) = (∑ x ∈ Finset.Ico (1 : ℤ) (1 + N), h x) / N := by
    rw [Finset.expect_eq_sum_div_card]; simp
  have hmeanr : (𝔼 x ∈ Finset.Ico (1 : ℤ) (1 + r), h x) = P / r := by
    rw [Finset.expect_eq_sum_div_card]; simp [hP]
  rw [hmean, hmeanr, hsum]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hid : (k • P + E) / N - P / r = (E - (ρ : ℂ) * (P / r)) / N := by
    have hN' : (N : ℂ) = k * r + ρ := by exact_mod_cast hNe
    field_simp
    rw [hN']
    simp only [nsmul_eq_mul]
    ring
  rw [hid, norm_div, Complex.norm_natCast, div_le_div_iff_of_pos_right hNpos]
  calc ‖E - (ρ : ℂ) * (P / r)‖ ≤ ‖E‖ + ‖(ρ : ℂ) * (P / r)‖ := norm_sub_le _ _
    _ ≤ ρ + ρ * 1 := by
      gcongr
      · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        have : ‖P‖ / r ≤ 1 := by rw [div_le_one hrpos]; exact hPn
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ 2 * r := by
      have : (ρ : ℝ) ≤ r := by exact_mod_cast hρr.le
      linarith

end periodic

section box

/-- the mean over a product box, as an iterated mean over three intervals. -/
theorem expect_box (f : (Fin 3 → ℤ) → ℂ) (a₀ : ℤ) (ℓ n₀ n₁ : ℕ) :
    𝔼 v ∈ translatedIntegerBox ![a₀, 1, 1] ![ℓ, n₀, n₁], f v =
      𝔼 a ∈ Finset.Ico a₀ (a₀ + ℓ), 𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + n₀),
        𝔼 c ∈ Finset.Ico (1 : ℤ) (1 + n₁), f ![a, b, c] := by
  have hbox : translatedIntegerBox ![a₀, 1, 1] ![ℓ, n₀, n₁] =
      (Finset.Ico a₀ (a₀ + ℓ) ×ˢ (Finset.Ico (1 : ℤ) (1 + n₀) ×ˢ Finset.Ico (1 : ℤ) (1 + n₁))).image
        (fun x : ℤ × ℤ × ℤ => ![x.1, x.2.1, x.2.2]) := by
    ext v
    simp only [mem_translatedIntegerBox, Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Prod.exists]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨v 0, v 1, v 2, ⟨h0, h1, h2⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨a, b, c, ⟨h0, h1, h2⟩, rfl⟩
      exact ⟨h0, h1, h2⟩
  rw [hbox, Finset.expect_image]
  · rw [Finset.expect_product]
    exact Finset.expect_congr rfl fun a _ => by rw [Finset.expect_product]
  · intro x _ y _ hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    have h2 := congrFun hxy 2
    exact Prod.ext (by simpa using h0) (Prod.ext (by simpa using h1) (by simpa using h2))

end box

section mean

theorem norm_expect_le_of_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℂ) {c : ℝ}
    (hf : ∀ x ∈ s, ‖f x‖ ≤ c) : ‖𝔼 x ∈ s, f x‖ ≤ c := by
  calc ‖𝔼 x ∈ s, f x‖ ≤ 𝔼 x ∈ s, ‖f x‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 x ∈ s, c := Finset.expect_le_expect hf
    _ = c := Finset.expect_const hs c

theorem norm_mean_two_le (r : ℕ) (hr : 1 ≤ r) (Φ : ℤ → ℤ → ℂ) (hpb : ∀ b c, Φ (b + r) c = Φ b c)
    (hpc : ∀ b c, Φ b (c + r) = Φ b c) (hbd : ∀ b c, ‖Φ b c‖ ≤ 1) (N₀ N₁ : ℕ) (h₀ : 0 < N₀)
    (h₁ : 0 < N₁) :
    ‖(𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + N₀), 𝔼 c ∈ Finset.Ico (1 : ℤ) (1 + N₁), Φ b c) -
        𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + r), 𝔼 c ∈ Finset.Ico (1 : ℤ) (1 + r), Φ b c‖ ≤
      2 * r / N₀ + 2 * r / N₁ := by
  set m : ℤ → ℂ := fun b => 𝔼 c ∈ Finset.Ico (1 : ℤ) (1 + r), Φ b c with hm
  have hne : ∀ n : ℕ, 0 < n → (Finset.Ico (1 : ℤ) (1 + n)).Nonempty := fun n hn => ⟨1, by
    simp only [Finset.mem_Ico]; omega⟩
  have hmp : ∀ b, m (b + r) = m b := fun b => by simp only [hm, hpb]
  have hmb : ∀ b, ‖m b‖ ≤ 1 := fun b =>
    norm_expect_le_of_le (hne r hr) _ fun c _ => hbd b c
  have h1 : ‖(𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + N₀), 𝔼 c ∈ Finset.Ico (1 : ℤ) (1 + N₁), Φ b c) -
      𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + N₀), m b‖ ≤ 2 * r / N₁ := by
    rw [← Finset.expect_sub_distrib]
    refine norm_expect_le_of_le (hne N₀ h₀) _ fun b _ => ?_
    exact norm_mean_Ico_sub_le r hr (fun c => Φ b c) (fun c => hpc b c) (fun c => hbd b c) N₁ h₁
  have h2 := norm_mean_Ico_sub_le r hr m hmp hmb N₀ h₀
  calc _ = ‖((𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + N₀), 𝔼 c ∈ Finset.Ico (1 : ℤ) (1 + N₁), Φ b c) -
      𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + N₀), m b) +
      ((𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + N₀), m b) - 𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + r), m b)‖ := by
        congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

end mean

section close

theorem norm_box_mean_sub_le (r : ℕ) (hr : 1 ≤ r) (Φ : ℤ → ℤ → ℤ → ℂ) (a₀ : ℤ) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hpb : ∀ a b c, Φ a (b + r) c = Φ a b c) (hpc : ∀ a b c, Φ a b (c + r) = Φ a b c)
    (hbd : ∀ a ∈ Finset.Ico a₀ (a₀ + ℓ), ∀ b c, ‖Φ a b c‖ ≤ 1) (n₀ n₁ : ℕ) (h₀ : 0 < n₀)
    (h₁ : 0 < n₁) :
    ‖(𝔼 v ∈ translatedIntegerBox ![a₀, 1, 1] ![ℓ, n₀, n₁], Φ (v 0) (v 1) (v 2)) -
        𝔼 a ∈ Finset.Ico a₀ (a₀ + ℓ), 𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + r),
          𝔼 c ∈ Finset.Ico (1 : ℤ) (1 + r), Φ a b c‖ ≤ 2 * r / n₀ + 2 * r / n₁ := by
  rw [expect_box (fun v => Φ (v 0) (v 1) (v 2)), ← Finset.expect_sub_distrib]
  refine norm_expect_le_of_le ⟨a₀, by simp only [Finset.mem_Ico]; omega⟩ _ fun a ha => ?_
  simpa using norm_mean_two_le r hr (Φ a) (hpb a) (hpc a) (hbd a ha) n₀ n₁ h₀ h₁

end close

end W58C

open W58C in
/-- `NS/cert:motion#base-and-residue`, degree zero: the hypotheses are contradictory. -/
theorem motion_base : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L 0 d) (t : ℝ) (q : AMap D.filtration) (S T₀ : ℕ)
      (a₀ : ℤ) (ℓ₀ r : ℕ) (F : (Var → ZMod r) → ℝ → D.Space → ℂ) (N : Fin 2 → Fin 2 → ℕ),
      MotionHyp D t q S T₀ a₀ ℓ₀ r F N → Real.exp ((t + C) ^ C) ≤ T₀ → False := by
  refine ⟨3, by norm_num, ?_⟩
  intro L _ _ d _ _ _ _ D t q S T₀ a₀ ℓ₀ r F N hH hT
  have := subsingleton_space D
  obtain ⟨h2t, -, -, hS, hT0, ⟨ha₀, haℓ⟩, hlong, hr1, hrt, hobs, hN, hdiff⟩ := hH
  let x0 : D.Space := q.point D 0
  let Φ : ℤ → ℤ → ℤ → ℂ := fun a b c =>
    F (fun i => ((![a, b, c] i : ℤ) : ZMod r)) ((a : ℝ) / S) x0
  have hprobe : ∀ v, probe D r S F q v = Φ (v 0) (v 1) (v 2) := by
    intro v
    have e : (fun i => ((v i : ℤ) : ZMod r)) = fun i => ((![v 0, v 1, v 2] i : ℤ) : ZMod r) := by
      funext i; fin_cases i <;> rfl
    unfold probe
    rw [Subsingleton.elim (q.point D v) x0]
    change F (fun i => ((v i : ℤ) : ZMod r)) _ x0 = F (fun i => ((![v 0, v 1, v 2] i : ℤ) : ZMod r)) _ x0
    rw [e]
  have hpb : ∀ a b c, Φ a (b + r) c = Φ a b c := by
    intro a b c; simp only [Φ]; congr 2; funext i; fin_cases i <;> simp
  have hpc : ∀ a b c, Φ a b (c + r) = Φ a b c := by
    intro a b c; simp only [Φ]; congr 2; funext i; fin_cases i <;> simp
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have hℓ : 0 < ℓ₀ := by
    have : 0 < Real.exp (-t) * S := by positivity
    have h2 : (0 : ℝ) < ℓ₀ := lt_of_lt_of_le this hlong
    exact_mod_cast h2
  have hbd : ∀ a ∈ Finset.Ico a₀ (a₀ + ℓ₀), ∀ b c, ‖Φ a b c‖ ≤ 1 := by
    intro a ha b c
    simp only [Finset.mem_Ico] at ha
    have h0 : (0 : ℝ) ≤ (a : ℝ) / S := div_nonneg (by exact_mod_cast (by omega : 0 ≤ a)) hSpos.le
    have h1 : (a : ℝ) / S ≤ 1 := by
      rw [div_le_one hSpos]
      exact_mod_cast (by omega : a ≤ (S : ℤ))
    exact (hobs _).1 _ ⟨h0, h1⟩ _
  have hT0r : (0 : ℝ) < T₀ := by exact_mod_cast hT0
  let μ : ℂ := 𝔼 a ∈ Finset.Ico a₀ (a₀ + ℓ₀), 𝔼 b ∈ Finset.Ico (1 : ℤ) (1 + r),
    𝔼 c ∈ Finset.Ico (1 : ℤ) (1 + r), Φ a b c
  have hmean : ∀ N' : Fin 2 → ℕ, T₀ ≤ N' 0 → T₀ ≤ N' 1 →
      ‖(𝔼 v ∈ motionBox a₀ ℓ₀ N', probe D r S F q v) - μ‖ ≤ 4 * r / T₀ := by
    intro N' h0 h1
    have h0' : 0 < N' 0 := lt_of_lt_of_le hT0 h0
    have h1' : 0 < N' 1 := lt_of_lt_of_le hT0 h1
    have key := norm_box_mean_sub_le r hr1 Φ a₀ ℓ₀ hℓ hpb hpc hbd (N' 0) (N' 1) h0' h1'
    have e : (𝔼 v ∈ motionBox a₀ ℓ₀ N', probe D r S F q v) =
        𝔼 v ∈ translatedIntegerBox ![a₀, 1, 1] ![ℓ₀, N' 0, N' 1], Φ (v 0) (v 1) (v 2) :=
      Finset.expect_congr rfl fun v _ => hprobe v
    rw [e]
    refine key.trans ?_
    have c0 : (T₀ : ℝ) ≤ N' 0 := by exact_mod_cast h0
    have c1 : (T₀ : ℝ) ≤ N' 1 := by exact_mod_cast h1
    have d0 : 2 * (r : ℝ) / N' 0 ≤ 2 * r / T₀ :=
      div_le_div_of_nonneg_left (by positivity) hT0r c0
    have d1 : 2 * (r : ℝ) / N' 1 ≤ 2 * r / T₀ :=
      div_le_div_of_nonneg_left (by positivity) hT0r c1
    have : 4 * (r : ℝ) / T₀ = 2 * r / T₀ + 2 * r / T₀ := by ring
    linarith
  have hA := hmean (N 0) (hN 0 0).1 (hN 0 1).1
  have hB := hmean (N 1) (hN 1 0).1 (hN 1 1).1
  have hdiff' : Real.exp (-t) ≤ 8 * r / T₀ := by
    refine hdiff.trans ?_
    calc _ = ‖((𝔼 v ∈ motionBox a₀ ℓ₀ (N 0), probe D r S F q v) - μ) -
          ((𝔼 v ∈ motionBox a₀ ℓ₀ (N 1), probe D r S F q v) - μ)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by
          have : 8 * (r : ℝ) / T₀ = 4 * r / T₀ + 4 * r / T₀ := by ring
          linarith)
  have hE : 0 < Real.exp t := Real.exp_pos t
  have h8 : (r : ℝ) / T₀ ≤ Real.exp t / T₀ := div_le_div_of_nonneg_right hrt hT0r.le
  have hmul : Real.exp (-t) * T₀ ≤ 8 * Real.exp t := by
    have h1 : Real.exp (-t) * T₀ ≤ 8 * r / T₀ * T₀ :=
      mul_le_mul_of_nonneg_right hdiff' hT0r.le
    rw [div_mul_cancel₀ _ hT0r.ne'] at h1
    exact h1.trans (by nlinarith)
  have hT2 : Real.exp t * Real.exp t * 16 ≤ T₀ := by
    refine le_trans ?_ hT
    have e1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have e4 : (16 : ℝ) ≤ Real.exp 4 := by
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) e1 4
    have hexp : Real.exp (2 * t + 4) ≤ Real.exp ((t + (3 : ℕ)) ^ 3) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [sq_nonneg t]
    calc Real.exp t * Real.exp t * 16 ≤ Real.exp t * Real.exp t * Real.exp 4 :=
          mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = Real.exp (2 * t + 4) := by
          rw [Real.exp_add, show 2 * t = t + t by ring, Real.exp_add]
      _ ≤ _ := hexp
  have hinv : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have : Real.exp t * Real.exp t * 16 ≤ 8 * Real.exp t * Real.exp t := by
    have := mul_le_mul_of_nonneg_left hmul hE.le
    nlinarith [hinv]
  nlinarith [mul_pos hE hE]


end MultilinearJumps.Nilseq

end
