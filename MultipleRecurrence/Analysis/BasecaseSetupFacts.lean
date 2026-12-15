module

public import MultipleRecurrence.Analysis.BasecaseSetup
public import MultipleRecurrence.Analysis.BohrRegular
public import MultipleRecurrence.Analysis.Bohr
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Facts about the setting of the stopping estimate
Truncation bounds, `I_B ≤ e^p Φ_B`, the whole-group pair, and `Λ_B` is a probability
(Appendix A, proof of Lemma `basecase`). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MultilinearJumps
namespace BasecaseSetup

variable {N : ℕ} [NeZero N] {C : ℝ}

namespace Facts

lemma avg_mono (S : Finset (ZMod N)) {F G : ZMod N → ℝ} (h : ∀ x, F x ≤ G x) :
    avg S F ≤ avg S G := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma avg_nonneg (S : Finset (ZMod N)) {F : ZMod N → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ avg S F := by
  unfold avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h x)

lemma avg_le_one {S : Finset (ZMod N)} (hS : S.Nonempty) {F : ZMod N → ℝ} (h : ∀ x, F x ≤ 1) :
    avg S F ≤ 1 := by
  unfold avg
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have : ∑ x ∈ S, F x ≤ S.card := by
    calc ∑ x ∈ S, F x ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x _ => h x
      _ = S.card := by simp
  calc (S.card : ℝ)⁻¹ * ∑ x ∈ S, F x ≤ (S.card : ℝ)⁻¹ * S.card :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 := inv_mul_cancel₀ hc.ne'

lemma avg_mul_const (S : Finset (ZMod N)) (F : ZMod N → ℝ) (c : ℝ) :
    avg S (fun x => F x * c) = avg S F * c := by
  unfold avg
  rw [← Finset.sum_mul]; ring

lemma avg_const_mul (S : Finset (ZMod N)) (F : ZMod N → ℝ) (c : ℝ) :
    avg S (fun x => c * F x) = c * avg S F := by
  unfold avg
  rw [← Finset.mul_sum]; ring

lemma cell_nonempty (Ω : Finset (ZMod N)) {ω : ℝ} (hω : 0 < ω) (x : ZMod N) :
    (cell Ω ω x).Nonempty :=
  ⟨x + 0, Finset.mem_image.2 ⟨0, BohrRegular.zero_mem_bohrSet Ω hω.le, rfl⟩⟩

lemma bohrSet_whole {r : ℝ} (hr : 0 ≤ r) : bohrSet N {0} r = Finset.univ := by
  ext x
  simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    forall_eq]
  have : zchar N 0 x = 1 := by simp [zchar]
  simp [this, hr]

lemma cell_whole (x : ZMod N) : cell {0} 1 x = Finset.univ := by
  unfold cell
  rw [bohrSet_whole zero_le_one]
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  exact ⟨y - x, by ring⟩

lemma avg_univ (F : ZMod N → ℝ) :
    avg Finset.univ F = ((Fintype.card (ZMod N) : ℝ))⁻¹ * ∑ x, F x := by
  simp [avg]

lemma sum_conv (F H : ZMod N → ℝ) : ∑ x, conv F H x = (∑ x, F x) * ∑ x, H x := by
  unfold conv
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)

lemma conv_nonneg {F H : ZMod N → ℝ} (hF : ∀ x, 0 ≤ F x) (hH : ∀ x, 0 ≤ H x) (x : ZMod N) :
    0 ≤ conv F H x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hF y) (hH _)

lemma pointMass_nonneg (z x : ZMod N) : 0 ≤ pointMass z x := by
  unfold pointMass; split_ifs <;> norm_num

lemma sum_pointMass (z : ZMod N) : ∑ x, pointMass z x = 1 := by
  simp [pointMass]

lemma unifMeas_nonneg (S : Finset (ZMod N)) (x : ZMod N) : 0 ≤ unifMeas S x := by
  unfold unifMeas; split_ifs <;> positivity

lemma sum_unifMeas {S : Finset (ZMod N)} (hS : S.Nonempty) : ∑ x, unifMeas S x = 1 := by
  unfold unifMeas
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun x => x ∈ S) = S := by ext; simp
  rw [this]
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  simp [Finset.sum_const, hc.ne']

lemma plus_nonempty (P : CellPair C N) : P.plus.Nonempty := by
  refine ⟨0, BohrRegular.zero_mem_bohrSet _ ?_⟩
  have := P.C_pos
  have := P.ω_pos
  have h0 : (0 : ℝ) ≤ 1 / (C * P.Ω.card) := by positivity
  positivity

lemma plus_whole (P : CellPair C N) (hΩ : P.Ω = {0}) (hω : P.ω = 1) : P.plus = Finset.univ := by
  unfold CellPair.plus bohrPlus
  rw [hΩ, hω]
  apply bohrSet_whole
  have := P.C_pos
  have h0 : (0 : ℝ) ≤ 1 / (C * ({0} : Finset (ZMod N)).card) := by positivity
  linarith

end Facts

theorem truncA_le {f g : ZMod N → ℝ} {p ε b : ℝ} (hε : 0 ≤ ε) (hg : ∀ z, 0 ≤ g z)
    (hf : ∀ z, f z ≤ Real.exp p) (z : ZMod N) : truncA f g ε b z ≤ Real.exp p := by
  unfold truncA
  have h1 : 0 ≤ min (g z) (Real.exp b) := le_min (hg z) (Real.exp_pos b).le
  have := hf z
  nlinarith

theorem abs_truncA_le {f g : ZMod N → ℝ} {p ε b : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hp : 2 * p ≤ b) (hp0 : 0 ≤ p) (hf0 : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hf : ∀ z, f z ≤ Real.exp p) (z : ZMod N) : |truncA f g ε b z| ≤ 3 * Real.exp b := by
  have hpb : p ≤ b := by linarith
  have hep : Real.exp p ≤ Real.exp b := Real.exp_le_exp.2 hpb
  have h1 : 0 ≤ min (g z) (Real.exp b) := le_min (hg z) (Real.exp_pos b).le
  have h2 : min (g z) (Real.exp b) ≤ Real.exp b := min_le_right _ _
  have h3 := hf z
  have h4 := hf0 z
  unfold truncA
  rw [abs_le]
  constructor <;> nlinarith

theorem tailG_nonneg (g : ZMod N → ℝ) (b : ℝ) (z : ZMod N) : 0 ≤ tailG g b z := by
  unfold tailG
  linarith [min_le_left (g z) (Real.exp b)]

theorem I_truncation_increases (P : CellPair C N) (f g : ZMod N → ℝ) (ε b : ℝ) (hε : 0 ≤ ε) :
    P.I (fun z => f z - (1 + ε) * g z) ≤ P.I (truncA f g ε b) := by
  unfold CellPair.I
  refine Facts.avg_mono _ fun x => Facts.avg_mono _ fun y => ?_
  have h1 := (P.H₁_mem x).1
  have h2 := (P.H₂_mem y).1
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h1 h2)
  unfold truncA
  have := min_le_left (g (x + y)) (Real.exp b)
  nlinarith

theorem CellPair.I_le_exp_Phi (P : CellPair C N) {a : ZMod N → ℝ} {p : ℝ}
    (ha : ∀ z, a z ≤ Real.exp p) : P.I a ≤ Real.exp p * P.Phi := by
  have hu0 : 0 ≤ P.u := Facts.avg_nonneg _ fun x => (P.H₁_mem x).1
  have hv0 : 0 ≤ P.v := Facts.avg_nonneg _ fun x => (P.H₂_mem x).1
  have hu1 : P.u ≤ 1 := Facts.avg_le_one (Facts.cell_nonempty _ P.ω_pos _) fun x => (P.H₁_mem x).2
  have hv1 : P.v ≤ 1 := Facts.avg_le_one (Facts.cell_nonempty _ P.ω_pos _) fun x => (P.H₂_mem x).2
  have h1 : P.I a ≤ Real.exp p * (P.u * P.v) := by
    unfold CellPair.I
    calc _ ≤ avg P.cell₁ fun x => avg P.cell₂ fun y => P.H₁ x * P.H₂ y * Real.exp p :=
          Facts.avg_mono _ fun x => Facts.avg_mono _ fun y =>
            mul_le_mul_of_nonneg_left (ha _)
              (mul_nonneg (P.H₁_mem x).1 (P.H₂_mem y).1)
      _ = Real.exp p * (P.u * P.v) := by
          have : ∀ x, (avg P.cell₂ fun y => P.H₁ x * P.H₂ y * Real.exp p)
              = P.H₁ x * Real.exp p * P.v := by
            intro x
            have := Facts.avg_mul_const P.cell₂ (fun y => P.H₁ x * P.H₂ y) (Real.exp p)
            rw [this]
            have := Facts.avg_const_mul P.cell₂ P.H₂ (P.H₁ x)
            beta_reduce at this
            rw [this]; unfold CellPair.v; ring
          simp only [this]
          have := Facts.avg_mul_const P.cell₁ (fun x => P.H₁ x * Real.exp p) P.v
          beta_reduce at this
          rw [this]
          have := Facts.avg_mul_const P.cell₁ P.H₁ (Real.exp p)
          rw [this]; unfold CellPair.u; ring
  have h2 : P.u * P.v ≤ P.Phi := by
    unfold CellPair.Phi
    have hx0 : 0 ≤ P.u * P.v := mul_nonneg hu0 hv0
    have hx1 : P.u * P.v ≤ 1 := by nlinarith
    rcases hx0.eq_or_lt with h | h
    · rw [← h]; exact Real.rpow_nonneg le_rfl _
    · calc P.u * P.v = (P.u * P.v) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h hx1 (by unfold CellPair.theta; norm_num)
  have := Real.exp_pos p
  nlinarith

theorem I_whole (P : CellPair C N) (hΩ : P.Ω = {0}) (hω : P.ω = 1) (a : ZMod N → ℝ) :
    P.I a = ((Fintype.card (ZMod N) : ℝ)⁻¹) ^ 2 * ∑ x, ∑ y, P.H₁ x * P.H₂ y * a (x + y) := by
  have h1 : P.cell₁ = Finset.univ := by
    unfold CellPair.cell₁; rw [hΩ, hω]; exact Facts.cell_whole _
  have h2 : P.cell₂ = Finset.univ := by
    unfold CellPair.cell₂; rw [hΩ, hω]; exact Facts.cell_whole _
  unfold CellPair.I
  rw [h1, h2]
  simp only [Facts.avg_univ]
  rw [← Finset.mul_sum, ← mul_assoc, ← sq]

theorem exists_whole (hC : 1 ≤ C) (H₁ H₂ : ZMod N → ℝ) (h₁ : ∀ x, 0 ≤ H₁ x ∧ H₁ x ≤ 1)
    (h₂ : ∀ x, 0 ≤ H₂ x ∧ H₂ x ≤ 1) :
    ∃ P : CellPair C N, P.Ω = {0} ∧ P.ω = 1 ∧ P.H₁ = H₁ ∧ P.H₂ = H₂ := by
  refine ⟨{
    C_pos := by linarith
    Ω := {0}
    ω := 1
    xB := 0
    yB := 0
    H₁ := H₁
    H₂ := H₂
    nonempty := Finset.singleton_nonempty _
    ω_pos := one_pos
    ω_le := le_rfl
    regular := ?_
    H₁_mem := h₁
    H₂_mem := h₂
    H₁_supp := fun x hx => absurd (by rw [Facts.cell_whole]; exact Finset.mem_univ x) hx
    H₂_supp := fun x hx => absurd (by rw [Facts.cell_whole]; exact Finset.mem_univ x) hx },
    rfl, rfl, rfl, rfl⟩
  intro t ht
  have hC0 : 0 < C := by linarith
  have hle : 1 / (C * (({0} : Finset (ZMod N)).card : ℝ)) ≤ 1 := by
    rw [Finset.card_singleton, Nat.cast_one, mul_one]
    exact (div_le_one hC0).2 hC
  have ht1 : 0 ≤ (1 + t) * 1 := by
    have := neg_abs_le t
    linarith
  rw [Facts.bohrSet_whole ht1, Facts.bohrSet_whole zero_le_one]
  have hc : (Finset.univ : Finset (ZMod N)).card ≠ 0 :=
    Finset.card_ne_zero.2 Finset.univ_nonempty
  have : (((Finset.univ : Finset (ZMod N)).card : ℝ)) / (Finset.univ : Finset (ZMod N)).card = 1 :=
    div_self (by exact_mod_cast hc)
  rw [this]
  simp only [sub_self, abs_zero]
  positivity

theorem CellPair.Lam_nonneg (P : CellPair C N) (z : ZMod N) : 0 ≤ P.Lam z := by
  unfold CellPair.Lam
  exact Facts.conv_nonneg (Facts.conv_nonneg (Facts.pointMass_nonneg _)
    (Facts.unifMeas_nonneg _)) (Facts.unifMeas_nonneg _) z

theorem CellPair.sum_Lam (P : CellPair C N) : ∑ z, P.Lam z = 1 := by
  unfold CellPair.Lam
  rw [Facts.sum_conv, Facts.sum_conv, Facts.sum_pointMass,
    Facts.sum_unifMeas (Facts.plus_nonempty P)]
  norm_num

theorem Lam_whole (P : CellPair C N) (hΩ : P.Ω = {0}) (hω : P.ω = 1) (z : ZMod N) :
    P.Lam z = (Fintype.card (ZMod N) : ℝ)⁻¹ := by
  have hp := Facts.plus_whole P hΩ hω
  have hu : unifMeas (P.plus) = fun _ => (Fintype.card (ZMod N) : ℝ)⁻¹ := by
    funext x
    rw [hp]; simp [unifMeas]
  unfold CellPair.Lam
  rw [hu]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [conv, pointMass]
  field_simp

end BasecaseSetup
end MultilinearJumps

end
