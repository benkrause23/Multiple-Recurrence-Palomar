module

public import MultipleRecurrence.Analysis.Smoothing
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Algebra.Order.Chebyshev

/-! # The change of an average under smoothing

If `F` is `ℓ^p`-almost invariant under translations by `X - X`, then replacing `F` by
`F * (m_X * m_{-X})^{*l}` changes its average over any translate of `A₁` by at most
`l η |A₁|^{-1/p}` (source line 1137, smoothing part of Lemma `localap`). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace SmoothingChange

variable {N : ℕ} [NeZero N]

/-- The counting `ℓ^p` norm. -/
noncomputable def nrm (p : ℕ) (h : ZMod N → ℂ) : ℝ :=
  ‖(WithLp.toLp (p : ℝ≥0∞) h : PiLp (p : ℝ≥0∞) (fun _ : ZMod N => ℂ))‖

lemma nrm_nonneg {p : ℕ} (hp : 1 ≤ p) (h : ZMod N → ℂ) : 0 ≤ nrm p h := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  unfold nrm
  exact norm_nonneg _

lemma nrm_pow {p : ℕ} (hp : 1 ≤ p) (h : ZMod N → ℂ) : nrm p h ^ p = ∑ x, ‖h x‖ ^ p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  unfold nrm
  rw [PiLp.norm_eq_sum (by simpa using hp')]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
    one_div, inv_mul_cancel₀ hp'.ne', Real.rpow_one]

lemma nrm_add_le {p : ℕ} (hp : 1 ≤ p) (u v : ZMod N → ℂ) :
    nrm p (u + v) ≤ nrm p u + nrm p v := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  unfold nrm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma nrm_smul {p : ℕ} (hp : 1 ≤ p) (c : ℂ) (u : ZMod N → ℂ) :
    nrm p (c • u) = ‖c‖ * nrm p u := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  unfold nrm
  rw [WithLp.toLp_smul, norm_smul]

lemma nrm_sum_le {p : ℕ} (hp : 1 ≤ p) {ι : Type*} (s : Finset ι) (f : ι → ZMod N → ℂ) :
    nrm p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm p (f i) := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  unfold nrm
  rw [WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma nrm_zero {p : ℕ} (hp : 1 ≤ p) : nrm p (0 : ZMod N → ℂ) = 0 := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  unfold nrm
  simp

lemma nrm_trans {p : ℕ} (hp : 1 ≤ p) (G : ZMod N → ℂ) (c : ZMod N) :
    nrm p (fun x => G (x + c)) = nrm p G := by
  have h1 := nrm_pow hp (fun x => G (x + c))
  have h2 := nrm_pow hp G
  have h3 : ∑ x, ‖G (x + c)‖ ^ p = ∑ x, ‖G x‖ ^ p :=
    Equiv.sum_comp (Equiv.addRight c) (fun x => ‖G x‖ ^ p)
  exact (pow_left_inj₀ (nrm_nonneg hp _) (nrm_nonneg hp _) (n := p) (by omega)).1
    (by rw [h1, h2, h3])

lemma cconv_comm (u v : ZMod N → ℂ) : cconv N u v = cconv N v u := by
  funext x
  unfold cconv
  exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun y => by simp [mul_comm])

lemma cconv_assoc (u v w : ZMod N → ℂ) :
    cconv N (cconv N u v) w = cconv N u (cconv N v w) := by
  funext x
  simp only [cconv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight z) _ _ (fun y => ?_)
  simp only [Equiv.subRight_apply]
  rw [mul_assoc]
  congr 3
  ring

lemma cconv_unifProb (S : Finset (ZMod N)) (G : ZMod N → ℂ) (y : ZMod N) :
    cconv N G (unifProb N S) y = (S.card : ℂ)⁻¹ * ∑ b ∈ S, G (y - b) := by
  unfold cconv
  rw [← Fintype.sum_equiv (Equiv.subLeft y) (fun b => G (y - b) * unifProb N S (y - (y - b)))
    _ (fun x => by simp)]
  simp [unifProb, mul_ite, Finset.sum_ite_mem, Finset.mul_sum, mul_comm]

/-- The averaging operator `G ↦ G * (m_X * m_{-X})`. -/
noncomputable def Pop (X : Finset (ZMod N)) (G : ZMod N → ℂ) : ZMod N → ℂ :=
  ((X.card : ℂ)⁻¹ ^ 2) • ∑ b ∈ X, ∑ b' ∈ X, (fun y => G (y + (b' - b)) : ZMod N → ℂ)

lemma cconv_mu (X : Finset (ZMod N)) (G : ZMod N → ℂ) :
    cconv N G (cconv N (unifProb N X) (unifProb N (X.image Neg.neg))) = Pop X G := by
  rw [← cconv_assoc]
  funext y
  rw [cconv_unifProb, Finset.card_image_of_injective _ neg_injective,
    Finset.sum_image (fun a _ b _ h => neg_injective h)]
  simp only [cconv_unifProb, Pop, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  have : y - -b' - b = y + (b' - b) := by ring
  rw [this]
  ring

omit [NeZero N] in
lemma Pop_sub_eq (X : Finset (ZMod N)) (hX : X.Nonempty) (G H : ZMod N → ℂ) :
    Pop X G - H = ((X.card : ℂ)⁻¹ ^ 2) •
      ∑ b ∈ X, ∑ b' ∈ X, (fun y => G (y + (b' - b)) - H y : ZMod N → ℂ) := by
  have hc : (X.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hX.card_pos.ne'
  have hc2 : ((X.card : ℂ)⁻¹ ^ 2) * ((X.card : ℂ) * (X.card : ℂ)) = 1 := by
    field_simp
  funext y
  simp only [Pop, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linear_combination (H y) * hc2

lemma nrm_Pop_sub_le {p : ℕ} (hp : 1 ≤ p) (X : Finset (ZMod N)) (hX : X.Nonempty)
    (G H : ZMod N → ℂ) (B : ℝ)
    (h : ∀ b ∈ X, ∀ b' ∈ X, nrm p (fun y => G (y + (b' - b)) - H y) ≤ B) :
    nrm p (Pop X G - H) ≤ B := by
  rw [Pop_sub_eq X hX, nrm_smul hp]
  have h1 : nrm p (∑ b ∈ X, ∑ b' ∈ X, (fun y => G (y + (b' - b)) - H y : ZMod N → ℂ)) ≤
      X.card * (X.card * B) := by
    refine (nrm_sum_le hp _ _).trans ?_
    calc _ ≤ ∑ b ∈ X, (X.card * B) := Finset.sum_le_sum fun b hb => by
          refine (nrm_sum_le hp _ _).trans ?_
          calc _ ≤ ∑ b' ∈ X, B := Finset.sum_le_sum fun b' hb' => h b hb b' hb'
            _ = _ := by simp
      _ = _ := by simp
  have hn : ‖((X.card : ℂ)⁻¹ ^ 2)‖ = ((X.card : ℝ)⁻¹) ^ 2 := by simp
  rw [hn]
  have hcR : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  field_simp

lemma nrm_trans_le {p : ℕ} (hp : 1 ≤ p) {F : ZMod N → ℂ} {η : ℝ} (hη : 0 ≤ η) (c : ZMod N)
    (h : ∑ x, ‖F (x + c) - F x‖ ^ p ≤ η ^ p) : nrm p (fun x => F (x + c) - F x) ≤ η := by
  refine le_of_pow_le_pow_left₀ (n := p) (by omega) hη ?_
  rw [nrm_pow hp]
  exact h

lemma cconv_smoothingKernel_zero (F : ZMod N → ℂ) (X : Finset (ZMod N)) :
    cconv N F (smoothingKernel N X 0) = F := by
  funext x
  simp [cconv, smoothingKernel, sub_eq_zero]

lemma cconv_smoothingKernel_succ (F : ZMod N → ℂ) (X : Finset (ZMod N)) (l : ℕ) :
    cconv N F (smoothingKernel N X (l + 1)) = Pop X (cconv N F (smoothingKernel N X l)) := by
  rw [smoothingKernel, cconv_comm (cconv N (unifProb N X) _), ← cconv_assoc, cconv_comm,
    ← cconv_mu]
  rw [cconv_comm (cconv N F _)]

lemma nrm_smoothing_le {p : ℕ} (hp : 1 ≤ p) (X : Finset (ZMod N)) (hX : X.Nonempty)
    (F : ZMod N → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (htrans : ∀ b ∈ X, ∀ b' ∈ X, ∑ x, ‖F (x + (b' - b)) - F x‖ ^ p ≤ η ^ p) (l : ℕ) :
    nrm p (cconv N F (smoothingKernel N X l) - F) ≤ l * η := by
  induction l with
  | zero => simp [cconv_smoothingKernel_zero, nrm_zero hp]
  | succ l ih =>
    rw [cconv_smoothingKernel_succ]
    have := nrm_Pop_sub_le hp X hX (cconv N F (smoothingKernel N X l)) F (l * η + η) (by
      intro b hb b' hb'
      have e : (fun y => cconv N F (smoothingKernel N X l) (y + (b' - b)) - F y) =
          (fun y => (cconv N F (smoothingKernel N X l) - F) (y + (b' - b))) +
            (fun y => F (y + (b' - b)) - F y) := by
        funext y
        simp
      rw [e]
      refine (nrm_add_le hp _ _).trans ?_
      rw [nrm_trans hp (cconv N F (smoothingKernel N X l) - F) (b' - b)]
      exact add_le_add ih (nrm_trans_le hp hη _ (htrans b hb b' hb')))
    push_cast
    linarith

lemma avg_le {p : ℕ} (hp : 1 ≤ p) (A : Finset (ZMod N)) (hA : A.Nonempty) (h : ZMod N → ℂ)
    (s : ZMod N) :
    ‖(A.card : ℂ)⁻¹ * ∑ a ∈ A, h (s + a)‖ ≤ (A.card : ℝ) ^ (-(1 : ℝ) / p) * nrm p h := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  set T : ℝ := ∑ a ∈ A, ‖h (s + a)‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : (A.card : ℝ)⁻¹ * ‖∑ a ∈ A, h (s + a)‖ ≤ (A.card : ℝ)⁻¹ * T :=
    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  refine h1.trans ?_
  have hJ := pow_sum_div_card_le_sum_pow (s := A) (f := fun a => ‖h (s + a)‖)
    (fun _ _ => norm_nonneg _) n
  have hS : ∑ a ∈ A, ‖h (s + a)‖ ^ (n + 1) ≤ nrm (n + 1) h ^ (n + 1) := by
    rw [nrm_pow hp]
    calc ∑ a ∈ A, ‖h (s + a)‖ ^ (n + 1) = ∑ x ∈ A.image (fun a => s + a), ‖h x‖ ^ (n + 1) :=
          (Finset.sum_image (f := fun x => ‖h x‖ ^ (n + 1)) (g := fun a => s + a)
            (fun a _ b _ hab => add_left_cancel hab)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
  have hR0 : 0 ≤ (A.card : ℝ) ^ (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * nrm (n + 1) h :=
    mul_nonneg (by positivity) (nrm_nonneg hp _)
  refine le_of_pow_le_pow_left₀ (n := n + 1) (by omega) hR0 ?_
  have e : -(1 : ℝ) / ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) = -1 := by
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have e2 : ((A.card : ℝ) ^ (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) = (A.card : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, e, Real.rpow_neg_one]
  rw [mul_pow, mul_pow, e2, inv_pow]
  have hcn : (0 : ℝ) < (A.card : ℝ) ^ n := by positivity
  have hJ' : T ^ (n + 1) ≤ (A.card : ℝ) ^ n * nrm (n + 1) h ^ (n + 1) := by
    rw [div_le_iff₀ hcn] at hJ
    calc T ^ (n + 1) ≤ (∑ a ∈ A, ‖h (s + a)‖ ^ (n + 1)) * (A.card : ℝ) ^ n := hJ
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hS hcn.le
  calc ((A.card : ℝ) ^ (n + 1))⁻¹ * T ^ (n + 1) ≤
        ((A.card : ℝ) ^ (n + 1))⁻¹ * ((A.card : ℝ) ^ n * nrm (n + 1) h ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hJ' (by positivity)
    _ = (A.card : ℝ)⁻¹ * nrm (n + 1) h ^ (n + 1) := by
        field_simp
        ring

end SmoothingChange

theorem smoothing_change_le (N : ℕ) [NeZero N] (X A₁ : Finset (ZMod N)) (hX : X.Nonempty)
    (hA₁ : A₁.Nonempty) (F : ZMod N → ℂ) {p : ℕ} (hp : 1 ≤ p) {η : ℝ} (hη : 0 ≤ η)
    (htrans : ∀ b ∈ X, ∀ b' ∈ X, ∑ x, ‖F (x + (b' - b)) - F x‖ ^ p ≤ η ^ p) (l : ℕ)
    (s : ZMod N) :
    ‖(A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, cconv N F (smoothingKernel N X l) (s + a) -
        (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, F (s + a)‖ ≤
      l * η * (A₁.card : ℝ) ^ (-(1 : ℝ) / p) := by
  have h1 := SmoothingChange.avg_le hp A₁ hA₁ (cconv N F (smoothingKernel N X l) - F) s
  have h2 := SmoothingChange.nrm_smoothing_le hp X hX F hη htrans l
  have e : (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, cconv N F (smoothingKernel N X l) (s + a) -
        (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, F (s + a) =
      (A₁.card : ℂ)⁻¹ * ∑ a ∈ A₁, (cconv N F (smoothingKernel N X l) - F) (s + a) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    rfl
  rw [e]
  have hpos : 0 ≤ (A₁.card : ℝ) ^ (-(1 : ℝ) / p) := by positivity
  calc _ ≤ _ := h1
    _ ≤ (A₁.card : ℝ) ^ (-(1 : ℝ) / p) * (l * η) := mul_le_mul_of_nonneg_left h2 hpos
    _ = _ := by ring

end MultilinearJumps

end
