module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import MultipleRecurrence.Paper.TransferDefs
public import MultipleRecurrence.Paper.TransferCutExpand
public import MultipleRecurrence.Tests.Basic
public import MultipleRecurrence.Tests.Products

/-! # Proposition `transfer`: the localization cutoff

The cutoff of Lemma `avoid` (paper lines ~913-920): a Lipschitz ramp on the circle, a degree-one
test of complexity `(2+Λ)^κ`, supported in the interval `A`, equal to one except at
`≤ 2 e^{-Λ}|A|` sites of `A` (T1 `exists_cutoff`). -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace TransferCut

/-- The ramp `r ↦ clamp((a - P r)/W)`. -/
noncomputable def ramp (a P W r : ℝ) : ℝ := max 0 (min 1 ((a - P * r) / W))

theorem ramp_mem (a P W r : ℝ) : 0 ≤ ramp a P W r ∧ ramp a P W r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_lip {a P W : ℝ} (hW : 0 < W) (hP : 0 ≤ P) :
    LipschitzWith (Real.toNNReal (P / W)) (ramp a P W) := by
  have h : LipschitzWith (Real.toNNReal (P / W)) (fun r : ℝ => (a - P * r) / W) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hc : 0 ≤ P / W := by positivity
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc]
    have : (a - P * x) / W - (a - P * y) / W = -(P / W) * (x - y) := by
      field_simp
      ring
    rw [this, abs_mul, abs_neg, abs_of_nonneg hc]
  exact (h.const_min 1).const_max 0

theorem ramp_eq_zero {a P W r : ℝ} (hW : 0 < W) (h : a - P * r ≤ 0) : ramp a P W r = 0 := by
  unfold ramp
  exact max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg h hW.le))

theorem lt_of_ramp_ne_one {a P W r : ℝ} (hW : 0 < W) (h : ramp a P W r ≠ 1) :
    a - P * r < W := by
  by_contra hc
  push Not at hc
  apply h
  unfold ramp
  have : 1 ≤ (a - P * r) / W := (one_le_div hW).mpr hc
  rw [min_eq_left this]
  exact max_eq_right zero_le_one

theorem norm_coe_eq (x : ℝ) (hx : |x| ≤ 1 / 2) : ‖(x : UnitAddCircle)‖ = |x| := by
  exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := x) one_ne_zero).mpr
    (by simpa using hx)

/-- Cutoff on one scale: numerical parameters. -/
theorem cutoff_core (c : ℕ) (s : ℤ) (e : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ cut : ℤ → ℝ, cut ∈ Nils 1 ((2 + Λ) ^ (7 + 2 * c)) ∧
    (∀ y : ℤ, (s : ℝ) - c * 2 ^ e ≤ y → (y : ℝ) ≤ s + 2 ^ e - 1 + c * 2 ^ e →
      (y < s ∨ s + 2 ^ e ≤ y) → cut y = 0) ∧
    (((Finset.Icc s (s + 2 ^ e - 1)).filter fun y => cut y ≠ 1).card : ℝ) ≤
      2 * Real.exp (-Λ) * 2 ^ e := by
  set H : ℝ := 2 ^ e with hH
  have hH1 : 1 ≤ H := one_le_pow₀ (by norm_num)
  have hH0 : 0 < H := by linarith
  set P : ℝ := (2 * c + 2) * H with hP
  have hP0 : 0 < P := by positivity
  set E : ℝ := Real.exp (-Λ) * H with hE
  have hE0 : 0 < E := by positivity
  set W : ℝ := max 1 E with hW
  have hW0 : 0 < W := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hEW : E ≤ W := le_max_right _ _
  set t0 : ℝ := s + (H - 1) / 2 with ht0
  let F : (Fin 1 → UnitAddCircle) → ℝ := fun v => ramp ((H + 1) / 2) P W ‖v 0‖
  have hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1 := fun v => ramp_mem _ _ _ _
  have hL : LipschitzWith (Real.toNNReal (P / W)) F := by
    have h1 : LipschitzWith 1 (fun v : Fin 1 → UnitAddCircle => ‖v 0‖) :=
      by simpa [Function.comp_def] using
        lipschitzWith_one_norm.comp (LipschitzWith.eval (0 : Fin 1))
    have := (ramp_lip (a := (H + 1) / 2) hW0 hP0.le).comp h1
    simpa [F, Function.comp_def] using this
  let α : Fin 1 → UnitAddCircle := fun _ => ((1 / P : ℝ) : UnitAddCircle)
  let β : Fin 1 → UnitAddCircle := fun _ => ((-t0 / P : ℝ) : UnitAddCircle)
  have hmem := torus_mem_Nils 1 α β F (Real.toNNReal (P / W)) hF hL
  set cut : ℤ → ℝ := fun n : ℤ => F (n • α + β) with hcut
  have hval : ∀ y : ℤ, |(y : ℝ) - t0| ≤ P / 2 →
      cut y = ramp ((H + 1) / 2) P W (|(y : ℝ) - t0| / P) := by
    intro y hy
    have h1 : (y • α + β) 0 = (((y : ℝ) - t0) / P : ℝ) := by
      simp only [α, β, Pi.add_apply, Pi.smul_apply]
      rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add]
      congr 1
      rw [zsmul_eq_mul]
      ring
    have h2 : |((y : ℝ) - t0) / P| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
      linarith
    simp only [hcut, F]
    rw [h1, norm_coe_eq _ h2, abs_div, abs_of_pos hP0]
  refine ⟨cut, ?_, ?_, ?_⟩
  · -- complexity
    refine Nils.mono hmem le_rfl ?_
    have hK : ((Real.toNNReal (P / W) : NNReal) : ℝ) ≤ (2 * c + 2) * Real.exp Λ := by
      rw [Real.coe_toNNReal _ (by positivity), div_le_iff₀ hW0]
      have : (2 * c + 2) * Real.exp Λ * W ≥ (2 * c + 2) * Real.exp Λ * E :=
        mul_le_mul_of_nonneg_left hEW (by positivity)
      have h3 : Real.exp Λ * E = H := by
        rw [hE, ← mul_assoc, ← Real.exp_add]; simp
      calc P = (2 * c + 2) * (Real.exp Λ * E) := by rw [h3]
        _ = (2 * c + 2) * Real.exp Λ * E := by ring
        _ ≤ _ := this
    have hexp : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hlog : Real.log (2 + ((Real.toNNReal (P / W) : NNReal) : ℝ)) ≤ 2 * c + 4 + Λ := by
      have hle : 2 + ((Real.toNNReal (P / W) : NNReal) : ℝ) ≤ (2 * c + 4) * Real.exp Λ := by
        nlinarith
      have hpos : 0 < 2 + ((Real.toNNReal (P / W) : NNReal) : ℝ) := by positivity
      calc _ ≤ Real.log ((2 * c + 4) * Real.exp Λ) := Real.log_le_log hpos hle
        _ = Real.log (2 * c + 4) + Λ := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 2 * c + 4 + Λ := by
          have := Real.log_le_sub_one_of_pos (show 0 < 2 * (c : ℝ) + 4 by positivity)
          linarith
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 + Λ by linarith) (7 + 2 * c)
    have hκ : (1 : ℝ) ≤ ((7 + 2 * c : ℕ) : ℝ) := by
      have : 1 ≤ 7 + 2 * c := by omega
      exact_mod_cast this
    have e1 : (1 : ℝ) + (1 + Λ) = 2 + Λ := by ring
    rw [e1] at hbern
    push_cast at hbern hκ ⊢
    nlinarith
  · intro y hy1 hy2 hy3
    have hy : |(y : ℝ) - t0| ≤ P / 2 := by
      rw [abs_le]
      constructor <;> simp only [hP, ht0] <;> nlinarith
    rw [hval y hy]
    apply ramp_eq_zero hW0
    have hP' : P * (|(y : ℝ) - t0| / P) = |(y : ℝ) - t0| := by field_simp
    rw [hP']
    rcases hy3 with h | h
    · have : (y : ℝ) ≤ s - 1 := by exact_mod_cast Int.le_sub_one_iff.mpr h
      rw [abs_of_neg (by simp only [ht0]; linarith)]
      simp only [ht0]; linarith
    · have : (s : ℝ) + H ≤ y := by rw [hH]; exact_mod_cast h
      rw [abs_of_pos (by simp only [ht0]; linarith)]
      simp only [ht0]; linarith
  · have hn : ((⌈W - 1⌉₊ : ℕ) : ℝ) ≤ E := by
      rcases le_total E 1 with h | h
      · have : W = 1 := max_eq_left h
        rw [this]
        simpa using hE0.le
      · have : W = E := max_eq_right h
        rw [this]
        have := Nat.ceil_lt_add_one (show 0 ≤ E - 1 by linarith)
        linarith
    set n : ℕ := ⌈W - 1⌉₊ with hn_def
    have hsub : (Finset.Icc s (s + 2 ^ e - 1)).filter (fun y => cut y ≠ 1) ⊆
        (Finset.range n).image (fun k : ℕ => s + (k : ℤ)) ∪
          (Finset.range n).image (fun k : ℕ => s + 2 ^ e - 1 - (k : ℤ)) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      obtain ⟨⟨hy1, hy2⟩, hne⟩ := hy
      have hy1' : (s : ℝ) ≤ y := by exact_mod_cast hy1
      have hy2' : (y : ℝ) ≤ s + H - 1 := by
        rw [hH]; exact_mod_cast hy2
      have hy : |(y : ℝ) - t0| ≤ P / 2 := by
        rw [abs_le]
        constructor <;> simp only [hP, ht0] <;> nlinarith
      rw [hval y hy] at hne
      have hlt := lt_of_ramp_ne_one hW0 hne
      have hP' : P * (|(y : ℝ) - t0| / P) = |(y : ℝ) - t0| := by field_simp
      rw [hP'] at hlt
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases lt_or_ge (y : ℝ) t0 with h | h
      · left
        rw [abs_of_neg (by linarith)] at hlt
        refine ⟨(y - s).toNat, Finset.mem_range.mpr ?_, by omega⟩
        apply Nat.lt_ceil.mpr
        have : (((y - s).toNat : ℕ) : ℝ) = (y : ℝ) - s := by
          have : (((y - s).toNat : ℕ) : ℤ) = y - s := Int.toNat_of_nonneg (by omega)
          have h' : ((((y - s).toNat : ℕ) : ℤ) : ℝ) = ((y - s : ℤ) : ℝ) := by rw [this]
          push_cast at h'
          exact h'
        rw [this]
        simp only [ht0] at hlt
        linarith
      · right
        rw [abs_of_nonneg (by linarith)] at hlt
        refine ⟨(s + 2 ^ e - 1 - y).toNat, Finset.mem_range.mpr ?_, by omega⟩
        apply Nat.lt_ceil.mpr
        have : (((s + 2 ^ e - 1 - y).toNat : ℕ) : ℝ) = (s : ℝ) + H - 1 - y := by
          have : (((s + 2 ^ e - 1 - y).toNat : ℕ) : ℤ) = s + 2 ^ e - 1 - y :=
            Int.toNat_of_nonneg (by omega)
          have h' : ((((s + 2 ^ e - 1 - y).toNat : ℕ) : ℤ) : ℝ) =
              ((s + 2 ^ e - 1 - y : ℤ) : ℝ) := by rw [this]
          push_cast at h'
          rw [h', hH]
        rw [this]
        simp only [ht0] at hlt
        linarith
    have hcard := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (add_le_add Finset.card_image_le Finset.card_image_le))
    simp only [Finset.card_range] at hcard
    have : (((Finset.Icc s (s + 2 ^ e - 1)).filter fun y => cut y ≠ 1).card : ℝ) ≤ n + n := by
      exact_mod_cast hcard
    nlinarith

end TransferCut

/-- (T1) the cutoff of `avoid#localization-cutoff`. -/
theorem exists_cutoff (b : Fin m → ℤ) : ∃ κ : ℕ, CutoffStatement b κ := by
  refine ⟨7 + 2 * (10 + 10 * Paper.bStar b), fun s e Λ hΛ => ?_⟩
  obtain ⟨cut, h1, h2, h3⟩ := TransferCut.cutoff_core (10 + 10 * Paper.bStar b) s e Λ hΛ
  refine ⟨cut, h1, fun y hy hyA => h2 y ?_ ?_ ?_, h3⟩
  · rw [plusInterval, Finset.mem_Icc] at hy
    have := hy.1
    have h : ((s - (10 + 10 * (Paper.bStar b : ℤ)) * 2 ^ e : ℤ) : ℝ) ≤ y := by exact_mod_cast this
    push_cast at h ⊢
    linarith
  · rw [plusInterval, Finset.mem_Icc] at hy
    have := hy.2
    have h : (y : ℝ) ≤ ((s + 2 ^ e - 1 + (10 + 10 * (Paper.bStar b : ℤ)) * 2 ^ e : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h ⊢
    linarith
  · rw [Finset.mem_Icc] at hyA
    by_contra hc
    push Not at hc
    exact hyA ⟨hc.1, by omega⟩

end MultilinearJumps

end
