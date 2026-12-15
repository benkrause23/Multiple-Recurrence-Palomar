module

public import MultipleRecurrence.Paper.TwoMarksMesh
public import MultipleRecurrence.Paper.TwoMarksCount
public import MultipleRecurrence.Tests.Basic
public import MultipleRecurrence.Tests.Products

/-! # Lemma `twomarks`: normalization of the summands

Paper `sources/Multilinear_Jumps_Standalone.tex`, proof of Lemma `twomarks` (lines 878-880):
the normalized tests
`φ = e^{-q} h` are positive tests of degree at most `m - 1`, and the oscillation scales by
`e^{q |V|}`. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace TwoMarksProof


variable {m : ℕ} {q Λ : ℝ} {κ : ℕ}

/-- The normalized tests `φ_{i,u} = e^{-q} h_{i,u}`. -/
noncomputable def normTest (S : Summands m q Λ κ) (i : Fin m) (u : S.Ω i) (y : ℤ) : ℝ :=
  Real.exp (-q) * S.h i u y

theorem coef_le (S : Summands m q Λ κ) (i : Fin m) (u : S.Ω i) : |S.coef i u| ≤ Real.exp q :=
  (Finset.single_le_sum (f := fun u => |S.coef i u|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ u)).trans (S.coef_sum i)

theorem normTest_eq (S : Summands m q Λ κ) (i : Fin m) (u : S.Ω i) (y : ℤ) :
    normTest S i u y = (Real.exp (-q) * |S.coef i u|) * S.ψ i u y * S.cut y := by
  unfold normTest Summands.h; ring

theorem normTest_nonneg (S : Summands m q Λ κ) (i : Fin m) (u : S.Ω i) (y : ℤ) :
    0 ≤ normTest S i u y := by
  rw [normTest_eq]
  have : 0 ≤ S.ψ i u y := (Nils.mem_Icc (S.ψ_mem i u) y).1
  have : 0 ≤ S.cut y := (Nils.mem_Icc S.cut_mem y).1
  positivity

theorem normTest_le_one (S : Summands m q Λ κ) (i : Fin m) (u : S.Ω i) (y : ℤ) :
    normTest S i u y ≤ 1 := by
  rw [normTest_eq]
  have h1 := Nils.mem_Icc (S.ψ_mem i u) y
  have h2 := Nils.mem_Icc S.cut_mem y
  have hc : Real.exp (-q) * |S.coef i u| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (coef_le S i u) (Real.exp_pos (-q)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have hc0 : 0 ≤ Real.exp (-q) * |S.coef i u| := by positivity
  calc (Real.exp (-q) * |S.coef i u|) * S.ψ i u y * S.cut y
      ≤ 1 * 1 * 1 := by
        apply mul_le_mul (mul_le_mul hc h1.2 h1.1 zero_le_one) h2.2 h2.1 (by positivity)
    _ = 1 := by norm_num

theorem normTest_mem {C3 : ℕ}
    (hC3 : ∀ (s : ℕ) (p : ℝ), 2 ≤ p → ∀ F : Fin 3 → ℤ → ℝ, (∀ i, F i ∈ Nils s p) →
      (fun n => ∏ i, F i n) ∈ Nils s ((2 + p) ^ C3))
    (hm : 2 ≤ m) (S : Summands m q Λ κ) (i : Fin m) (u : S.Ω i) :
    normTest S i u ∈ Nils (m - 1) ((2 + max 2 (max q ((2 + Λ) ^ κ))) ^ C3) := by
  set p1 := max 2 (max q ((2 + Λ) ^ κ)) with hp1
  have hp12 : 2 ≤ p1 := le_max_left _ _
  have hc : (fun _ : ℤ => Real.exp (-q) * |S.coef i u|) ∈ Nils (m - 1) p1 := by
    have h0 : (fun _ : ℤ => Real.exp (-q) * |S.coef i u|) ∈ Nils 0 p1 := by
      rw [Nils_zero_iff hp12]
      refine ⟨Real.exp (-q) * |S.coef i u|, by positivity, ?_, rfl⟩
      have := mul_le_mul_of_nonneg_left (coef_le S i u) (Real.exp_pos (-q)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    exact Nils.mono h0 (Nat.zero_le _) le_rfl
  have hψ : S.ψ i u ∈ Nils (m - 1) p1 :=
    Nils.mono (S.ψ_mem i u) le_rfl ((le_max_left _ _).trans (le_max_right _ _))
  have hcut : S.cut ∈ Nils (m - 1) p1 :=
    Nils.mono S.cut_mem (by omega) ((le_max_right _ _).trans (le_max_right _ _) |>.trans le_rfl)
  have := hC3 (m - 1) p1 hp12 ![fun _ => Real.exp (-q) * |S.coef i u|, S.ψ i u, S.cut]
    (fun j => by fin_cases j <;> simpa using ‹_›)
  convert this using 1
  funext n
  rw [normTest_eq, Fin.prod_univ_three]
  simp


/-- The number of slots selected by a tuple. -/
def supportCard {Ω : Fin m → Type} (τ : LabelTuple Ω) : ℕ :=
  (Finset.univ.filter fun i => (τ i).isSome).card

theorem supportCard_le {Ω : Fin m → Type} (τ : LabelTuple Ω) : supportCard τ ≤ m := by
  unfold supportCard
  calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
    _ = m := by simp

theorem labelProduct_smul {Ω : Fin m → Type} (f : (i : Fin m) → Ω i → ℤ → ℝ) (t : ℝ)
    (c : Fin m → ℤ) (τ : LabelTuple Ω) (N : ℕ) (y : ℤ) :
    labelProduct (fun i u y => t * f i u y) c τ N y =
      t ^ supportCard τ * labelProduct f c τ N y := by
  unfold labelProduct
  have hprod : ∀ n : ℕ, ∏ i, (τ i).elim 1 (fun u => t * f i u (y + c i * n)) =
      t ^ supportCard τ * ∏ i, (τ i).elim 1 (fun u => f i u (y + c i * n)) := by
    intro n
    have : ∀ i, (τ i).elim 1 (fun u => t * f i u (y + c i * n)) =
        (if (τ i).isSome then t else 1) * (τ i).elim 1 (fun u => f i u (y + c i * n)) := by
      intro i
      cases τ i <;> simp
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite]
    simp [supportCard]
  simp_rw [hprod]
  rw [← Finset.mul_sum]
  ring

theorem abs_le_scaleOsc {Ω : Fin m → Type} (S : Finset (Fin m → ℤ))
    (f : (i : Fin m) → Ω i → ℤ → ℝ) (H k : ℕ) (τ : LabelTuple Ω) (y : ℤ) {c : Fin m → ℤ}
    (hc : c ∈ S) {U W : ℕ} (hU : U ∈ scaleSet H k) (hW : W ∈ scaleSet H k) :
    |labelProduct f c τ U y - labelProduct f c τ W y| ≤ scaleOsc S f H τ k y := by
  unfold scaleOsc
  have hmem : (c, (U, W)) ∈ S ×ˢ (scaleSet H k ×ˢ scaleSet H k) := by
    simp only [Finset.mem_product]; exact ⟨hc, hU, hW⟩
  have := Finset.le_sup (f := fun x : (Fin m → ℤ) × ℕ × ℕ =>
    Real.toNNReal |labelProduct f x.1 τ x.2.1 y - labelProduct f x.1 τ x.2.2 y|) hmem
  have h2 := NNReal.coe_le_coe.2 this
  simpa [Real.coe_toNNReal _ (abs_nonneg _)] using h2

theorem scaleOsc_nonneg {Ω : Fin m → Type} (S : Finset (Fin m → ℤ))
    (f : (i : Fin m) → Ω i → ℤ → ℝ) (H k : ℕ) (τ : LabelTuple Ω) (y : ℤ) :
    0 ≤ scaleOsc S f H τ k y := NNReal.coe_nonneg _

theorem scaleOsc_smul_le {Ω : Fin m → Type} (S : Finset (Fin m → ℤ))
    (f : (i : Fin m) → Ω i → ℤ → ℝ) (H k : ℕ) (τ : LabelTuple Ω) (y : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    scaleOsc S (fun i u y => t * f i u y) H τ k y ≤
      t ^ supportCard τ * scaleOsc S f H τ k y := by
  have hB : 0 ≤ t ^ supportCard τ * scaleOsc S f H τ k y :=
    mul_nonneg (pow_nonneg ht _) (scaleOsc_nonneg _ _ _ _ _ _)
  unfold scaleOsc at hB ⊢
  rw [← Real.coe_toNNReal _ hB]
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun x hx => ?_)
  simp only [Finset.mem_product] at hx
  refine Real.toNNReal_le_toNNReal ?_
  rw [labelProduct_smul, labelProduct_smul, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ht _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht _)
  have := abs_le_scaleOsc S f H k τ y hx.1 hx.2.1 hx.2.2
  unfold scaleOsc at this
  exact this

theorem scaleOsc_h_le (S : Summands m q Λ κ) (hq : 0 ≤ q)
    (T : Finset (Fin m → ℤ)) (H k : ℕ) (τ : LabelTuple S.Ω) (y : ℤ) :
    scaleOsc T S.h H τ k y ≤ Real.exp (q * m) * scaleOsc T (normTest S) H τ k y := by
  have hh : S.h = fun i u y => Real.exp q * normTest S i u y := by
    funext i u y
    unfold normTest
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hh]
  refine (scaleOsc_smul_le T (normTest S) H k τ y (Real.exp_pos q).le).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (scaleOsc_nonneg _ _ _ _ _ _)
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have : (supportCard τ : ℝ) ≤ m := by exact_mod_cast supportCard_le τ
  nlinarith


end TwoMarksProof

end MultilinearJumps

end
