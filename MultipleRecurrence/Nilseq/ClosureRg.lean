module

public import MultipleRecurrence.Nilseq.Basic

/-!
# Closure layer: the coefficient ring `Rg` and its weighted norm

`Rg = ℝ[v₀, v₁, v₂]` is a commutative `ℚ`-algebra.  The Lie algebra `Rg ⊗ L` carries the
coordinates of the polynomial maps of `AMap F` as elements of `Rg`; this file develops the
ring-side API: coefficients, the weighted `ℓ¹` norm `wn A z = ∑ A^α |z_α|` (submultiplicative),
the temporal part `tpart` (monomials with `α₁ + α₂ > 0`) with its Leibniz-type bound, and the
denominator grids.
-/

@[expose] public section

open OAI OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators Pointwise

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MultilinearJumps.Nilseq

namespace ClosureAux

/-- the coefficient ring `ℝ[v₀,v₁,v₂]` (a wrapper, so that all instances are declared here). -/
def Rg : Type := MvPolynomial Var ℝ

noncomputable instance : CommRing Rg := inferInstanceAs (CommRing (MvPolynomial Var ℝ))
noncomputable instance : Algebra ℝ Rg := inferInstanceAs (Algebra ℝ (MvPolynomial Var ℝ))
noncomputable instance : Algebra ℚ Rg := inferInstanceAs (Algebra ℚ (MvPolynomial Var ℝ))
instance : IsScalarTower ℚ ℝ Rg := inferInstanceAs (IsScalarTower ℚ ℝ (MvPolynomial Var ℝ))

namespace Rg

/-- the identification with `MvPolynomial Var ℝ` -/
noncomputable def toMv : Rg ≃ₐ[ℝ] MvPolynomial Var ℝ := AlgEquiv.refl

/-- coefficient of `v^α` -/
noncomputable def coeff (α : MultiIndex) (z : Rg) : ℝ := (toMv z).coeff α

/-- support -/
noncomputable def supp (z : Rg) : Finset MultiIndex := (toMv z).support

/-- the monomial `c v^α` -/
noncomputable def mon (α : MultiIndex) (c : ℝ) : Rg := toMv.symm (MvPolynomial.monomial α c)

/-- the constant `c` -/
noncomputable def const (c : ℝ) : Rg := algebraMap ℝ Rg c

theorem ext {z w : Rg} (h : ∀ α, coeff α z = coeff α w) : z = w :=
  toMv.injective (MvPolynomial.ext _ _ h)

theorem mem_supp {z : Rg} {α : MultiIndex} : α ∈ supp z ↔ coeff α z ≠ 0 :=
  MvPolynomial.mem_support_iff

theorem coeff_eq_zero_of_notMem {z : Rg} {α : MultiIndex} (h : α ∉ supp z) : coeff α z = 0 := by
  by_contra h'
  exact h (mem_supp.mpr h')

@[simp] theorem coeff_add (α : MultiIndex) (z w : Rg) :
    coeff α (z + w) = coeff α z + coeff α w := by
  simp [coeff]

@[simp] theorem coeff_sub (α : MultiIndex) (z w : Rg) :
    coeff α (z - w) = coeff α z - coeff α w := by
  simp [coeff]

@[simp] theorem coeff_zero (α : MultiIndex) : coeff α (0 : Rg) = 0 := by
  simp [coeff]

@[simp] theorem coeff_neg (α : MultiIndex) (z : Rg) : coeff α (-z) = - coeff α z := by
  simp [coeff]

theorem coeff_mul (γ : MultiIndex) (z w : Rg) :
    coeff γ (z * w) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ, coeff x.1 z * coeff x.2 w := by
  classical
  simp only [coeff, map_mul]
  exact MvPolynomial.coeff_mul _ _ _

@[simp] theorem coeff_mon (α β : MultiIndex) (c : ℝ) :
    coeff β (mon α c) = if α = β then c else 0 := by
  classical
  simp only [coeff, mon, AlgEquiv.apply_symm_apply]
  exact MvPolynomial.coeff_monomial β α c

theorem coeff_const (α : MultiIndex) (c : ℝ) : coeff α (const c) = if α = 0 then c else 0 := by
  classical
  have : toMv (const c) = MvPolynomial.C c := AlgEquiv.commutes toMv c
  simp only [coeff, this]
  rw [MvPolynomial.coeff_C]
  by_cases h : α = 0 <;> simp [h, eq_comm]

theorem coeff_const_mul (α : MultiIndex) (c : ℝ) (z : Rg) :
    coeff α (const c * z) = c * coeff α z := by
  have : toMv (const c) = MvPolynomial.C c := AlgEquiv.commutes toMv c
  simp only [coeff, map_mul, this]
  exact MvPolynomial.coeff_C_mul _ _ _

theorem coeff_ratCast_mul (α : MultiIndex) (q : ℚ) (z : Rg) :
    coeff α (algebraMap ℚ Rg q * z) = (q : ℝ) * coeff α z := by
  have h : algebraMap ℚ Rg q = const (q : ℝ) := by
    apply toMv.injective
    rw [show toMv (const (q : ℝ)) = MvPolynomial.C (q : ℝ) from AlgEquiv.commutes toMv _]
    change algebraMap ℚ (MvPolynomial Var ℝ) q = MvPolynomial.C (q : ℝ)
    rw [MvPolynomial.algebraMap_apply]; rfl
  rw [h, coeff_const_mul]

theorem coeff_one (α : MultiIndex) : coeff α (1 : Rg) = if α = 0 then 1 else 0 := by
  have : (1 : Rg) = const 1 := (map_one (algebraMap ℝ Rg)).symm
  rw [this, coeff_const]

theorem coeff_sum {κ : Type*} (S : Finset κ) (f : κ → Rg) (α : MultiIndex) :
    coeff α (∑ k ∈ S, f k) = ∑ k ∈ S, coeff α (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

theorem sum_antidiag_aux (S₁ S₂ : Finset MultiIndex) (F : MultiIndex × MultiIndex → ℝ)
    (hF : ∀ x, x ∉ S₁ ×ˢ S₂ → F x = 0) :
    ∑ γ ∈ S₁ + S₂, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ, F x = ∑ x ∈ S₁ ×ˢ S₂, F x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S₁ ×ˢ S₂) (t := S₁ + S₂) (g := fun x => x.1 + x.2)
    (fun x hx => by
      rw [Finset.mem_product] at hx
      exact Finset.add_mem_add hx.1 hx.2) F]
  apply Finset.sum_congr rfl
  intro γ _
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact hx.2
  · intro x hx hx'
    apply hF
    intro hxp
    apply hx'
    rw [Finset.mem_filter]
    exact ⟨hxp, (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)⟩

/-! ### the weighted norm -/

/-- `wn A z = ∑ A^α |z_α|` -/
noncomputable def wn (A : Var → ℝ) (z : Rg) : ℝ := ∑ α ∈ supp z, monomialScale A α * |coeff α z|

section wn
variable {A : Var → ℝ} (hA : ∀ i, 0 < A i)
include hA

theorem wn_nonneg (z : Rg) : 0 ≤ wn A z :=
  Finset.sum_nonneg fun α _ => mul_nonneg (monomialScale_pos A hA α).le (abs_nonneg _)

theorem wn_eq_sum {z : Rg} {S : Finset MultiIndex} (h : supp z ⊆ S) :
    wn A z = ∑ α ∈ S, monomialScale A α * |coeff α z| := by
  unfold wn
  apply Finset.sum_subset h
  intro α _ hα
  rw [coeff_eq_zero_of_notMem hα]; simp

theorem abs_coeff_le (z : Rg) (α : MultiIndex) : monomialScale A α * |coeff α z| ≤ wn A z := by
  by_cases h : α ∈ supp z
  · exact Finset.single_le_sum (f := fun α => monomialScale A α * |coeff α z|)
      (fun β _ => mul_nonneg (monomialScale_pos A hA β).le (abs_nonneg _)) h
  · rw [coeff_eq_zero_of_notMem h]; simpa using wn_nonneg hA z

theorem abs_coeff_le_div (z : Rg) (α : MultiIndex) : |coeff α z| ≤ wn A z / monomialScale A α := by
  rw [le_div_iff₀ (monomialScale_pos A hA α), mul_comm]
  exact abs_coeff_le hA z α

theorem wn_add_le (z w : Rg) : wn A (z + w) ≤ wn A z + wn A w := by
  classical
  have hsub : supp (z + w) ⊆ supp z ∪ supp w := by
    have := MvPolynomial.support_add (p := toMv z) (q := toMv w)
    simpa [supp, map_add] using this
  rw [wn_eq_sum hA hsub, wn_eq_sum hA (Finset.subset_union_left : supp z ⊆ supp z ∪ supp w),
    wn_eq_sum hA (Finset.subset_union_right : supp w ⊆ supp z ∪ supp w), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro α _
  rw [coeff_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (monomialScale_pos A hA α).le

theorem wn_zero : wn A (0 : Rg) = 0 := by
  unfold wn
  have : supp (0 : Rg) = ∅ := by
    ext α; simp [mem_supp]
  rw [this]; simp

theorem wn_neg (z : Rg) : wn A (-z) = wn A z := by
  have : supp (-z) = supp z := by ext α; simp [mem_supp]
  unfold wn
  rw [this]; simp

theorem wn_sub_le (z w : Rg) : wn A (z - w) ≤ wn A z + wn A w := by
  rw [sub_eq_add_neg]
  have := wn_add_le hA z (-w)
  rwa [wn_neg hA] at this

theorem wn_sum_le {κ : Type*} (S : Finset κ) (f : κ → Rg) :
    wn A (∑ k ∈ S, f k) ≤ ∑ k ∈ S, wn A (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wn_zero hA]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wn_add_le hA _ _).trans (by linarith)

theorem wn_const (c : ℝ) : wn A (const c) = |c| := by
  classical
  by_cases hc : c = 0
  · subst hc
    have : const 0 = (0 : Rg) := map_zero _
    rw [this, wn_zero hA]; simp
  · have hs : supp (const c) ⊆ {0} := by
      intro α hα
      rw [mem_supp, coeff_const] at hα
      by_cases h : α = 0
      · simp [h]
      · simp [h] at hα
    rw [wn_eq_sum hA hs]; simp [coeff_const]

theorem wn_one : wn A (1 : Rg) = 1 := by
  have : (1 : Rg) = const 1 := (map_one (algebraMap ℝ Rg)).symm
  rw [this, wn_const hA]; simp

theorem wn_ratCast_mul (q : ℚ) (z : Rg) : wn A (algebraMap ℚ Rg q * z) = |(q : ℝ)| * wn A z := by
  classical
  have hs : supp (algebraMap ℚ Rg q * z) ⊆ supp z := by
    intro α hα
    rw [mem_supp, coeff_ratCast_mul] at hα
    rw [mem_supp]
    intro h; apply hα; rw [h]; simp
  rw [wn_eq_sum hA hs, wn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_ratCast_mul, abs_mul]; ring

theorem wn_mul_le (z w : Rg) : wn A (z * w) ≤ wn A z * wn A w := by
  have hsub : supp (z * w) ⊆ supp z + supp w := by
    intro γ hγ
    have := MvPolynomial.support_mul (toMv z) (toMv w)
    simp only [supp, map_mul] at hγ ⊢
    exact this hγ
  rw [wn_eq_sum hA hsub]
  obtain ⟨F, hF⟩ : ∃ F : MultiIndex × MultiIndex → ℝ, ∀ x,
      F x = (monomialScale A x.1 * |coeff x.1 z|) * (monomialScale A x.2 * |coeff x.2 w|) :=
    ⟨_, fun _ => rfl⟩
  have hFz : ∀ x, x ∉ supp z ×ˢ supp w → F x = 0 := by
    intro x hx
    rw [Finset.mem_product, not_and_or] at hx
    rcases hx with h | h
    · rw [hF]; simp [coeff_eq_zero_of_notMem h]
    · rw [hF]; simp [coeff_eq_zero_of_notMem h]
  calc ∑ γ ∈ supp z + supp w, monomialScale A γ * |coeff γ (z * w)|
      ≤ ∑ γ ∈ supp z + supp w, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ, F x := by
        apply Finset.sum_le_sum
        intro γ _
        rw [coeff_mul]
        calc monomialScale A γ *
              |∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ, coeff x.1 z * coeff x.2 w|
            ≤ monomialScale A γ *
              ∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ, |coeff x.1 z * coeff x.2 w| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (monomialScale_pos A hA γ).le
          _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ,
                monomialScale A γ * |coeff x.1 z * coeff x.2 w| :=
              Finset.mul_sum _ _ _
          _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ, F x := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
              rw [← hx, hF]
              simp only [monomialScale_add, abs_mul]
              ring
    _ = ∑ x ∈ supp z ×ˢ supp w, F x := sum_antidiag_aux _ _ F hFz
    _ = wn A z * wn A w := by
        rw [Finset.sum_product]
        simp only [hF]
        unfold wn
        rw [Finset.sum_mul_sum]


/-- `wn` only sees absolute values of coefficients and the support -/
theorem wn_le_of_coeff_le {z w : Rg} (h : ∀ α, |coeff α z| ≤ |coeff α w|) : wn A z ≤ wn A w := by
  have hsub : supp z ⊆ supp w := by
    intro α hα
    rw [mem_supp] at hα ⊢
    intro h0
    apply hα
    have := h α
    rw [h0] at this
    simpa using this
  rw [wn_eq_sum hA hsub, wn]
  apply Finset.sum_le_sum
  intro α _
  exact mul_le_mul_of_nonneg_left (h α) (monomialScale_pos A hA α).le

end wn

/-! ### temporal part -/

/-- the temporal part: the monomials with `α₁ + α₂ > 0` -/
noncomputable def tpart (z : Rg) : Rg := ∑ α ∈ (supp z).filter Temporal, mon α (coeff α z)

theorem coeff_tpart (α : MultiIndex) (z : Rg) :
    coeff α (tpart z) = if Temporal α then coeff α z else 0 := by
  classical
  unfold tpart
  rw [coeff_sum]
  simp only [coeff_mon]
  rw [Finset.sum_ite_eq']
  by_cases hT : Temporal α
  · by_cases hs : α ∈ supp z
    · simp [hT, hs]
    · simp [hT, hs, coeff_eq_zero_of_notMem hs]
  · simp [hT]

theorem tpart_add (z w : Rg) : tpart (z + w) = tpart z + tpart w := by
  apply ext; intro α
  simp only [coeff_tpart, coeff_add]
  split_ifs <;> simp

theorem tpart_sum {κ : Type*} (S : Finset κ) (f : κ → Rg) :
    tpart (∑ k ∈ S, f k) = ∑ k ∈ S, tpart (f k) := by
  apply ext; intro α
  rw [coeff_tpart, coeff_sum, coeff_sum]
  simp only [coeff_tpart]
  split_ifs
  · rfl
  · simp

theorem tpart_ratCast_mul (q : ℚ) (z : Rg) :
    tpart (algebraMap ℚ Rg q * z) = algebraMap ℚ Rg q * tpart z := by
  apply ext; intro α
  simp only [coeff_tpart, coeff_ratCast_mul]
  split_ifs <;> simp

/-- elements without temporal monomials -/
def Free (z : Rg) : Prop := ∀ α, Temporal α → coeff α z = 0

theorem free_tpart_eq_zero {z : Rg} (h : Free z) : tpart z = 0 := by
  apply ext; intro α
  rw [coeff_tpart]
  split_ifs with hT
  · exact h α hT
  · simp

theorem free_sub_tpart (z : Rg) : Free (z - tpart z) := by
  intro α hα
  rw [coeff_sub, coeff_tpart]; simp [hα]

theorem free_mul {z w : Rg} (hz : Free z) (hw : Free w) : Free (z * w) := by
  intro γ hγ
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : Temporal x.1 ∨ Temporal x.2 := by
    unfold Temporal at hγ ⊢
    rw [← hx] at hγ
    simp only [Finsupp.add_apply] at hγ
    omega
  rcases this with h | h
  · rw [hz _ h]; simp
  · rw [hw _ h]; simp

theorem free_one : Free (1 : Rg) := by
  intro α hα
  rw [coeff_one]
  have : α ≠ 0 := by
    rintro rfl
    simp [Temporal] at hα
  simp [this]

section nu
variable {A : Var → ℝ} (hA : ∀ i, 0 < A i)
include hA

/-- temporal size -/
noncomputable def nu (A : Var → ℝ) (z : Rg) : ℝ := wn A (tpart z)

theorem nu_nonneg (z : Rg) : 0 ≤ nu A z := wn_nonneg hA _

theorem wn_tpart_le (z : Rg) : wn A (tpart z) ≤ wn A z := by
  apply wn_le_of_coeff_le hA
  intro α
  rw [coeff_tpart]
  split_ifs <;> simp

theorem wn_sub_tpart_le (z : Rg) : wn A (z - tpart z) ≤ wn A z := by
  apply wn_le_of_coeff_le hA
  intro α
  rw [coeff_sub, coeff_tpart]
  split_ifs <;> simp

theorem nu_le_wn (z : Rg) : nu A z ≤ wn A z := wn_tpart_le hA z

theorem nu_one : nu A (1 : Rg) = 0 := by
  rw [nu, free_tpart_eq_zero free_one, wn_zero hA]

theorem nu_mul_le (z w : Rg) : nu A (z * w) ≤ nu A z * wn A w + wn A z * nu A w := by
  have hdecomp : z * w =
      (z - tpart z) * (w - tpart w) + (tpart z * w + (z - tpart z) * tpart w) := by
    ring
  have h1 : tpart ((z - tpart z) * (w - tpart w)) = 0 :=
    free_tpart_eq_zero (free_mul (free_sub_tpart z) (free_sub_tpart w))
  have h2 : tpart (z * w) = tpart (tpart z * w + (z - tpart z) * tpart w) := by
    conv_lhs => rw [hdecomp]
    rw [tpart_add, h1, zero_add]
  unfold nu
  rw [h2]
  calc wn A (tpart (tpart z * w + (z - tpart z) * tpart w))
      ≤ wn A (tpart z * w + (z - tpart z) * tpart w) := wn_tpart_le hA _
    _ ≤ wn A (tpart z * w) + wn A ((z - tpart z) * tpart w) := wn_add_le hA _ _
    _ ≤ wn A (tpart z) * wn A w + wn A (z - tpart z) * wn A (tpart w) :=
        add_le_add (wn_mul_le hA _ _) (wn_mul_le hA _ _)
    _ ≤ wn A (tpart z) * wn A w + wn A z * wn A (tpart w) := by
        gcongr
        · exact wn_nonneg hA _
        · exact wn_sub_tpart_le hA z

theorem nu_ratCast_mul (q : ℚ) (z : Rg) : nu A (algebraMap ℚ Rg q * z) = |(q : ℝ)| * nu A z := by
  unfold nu
  rw [tpart_ratCast_mul, wn_ratCast_mul hA]

theorem nu_sum_le {κ : Type*} (S : Finset κ) (f : κ → Rg) :
    nu A (∑ k ∈ S, f k) ≤ ∑ k ∈ S, nu A (f k) := by
  unfold nu
  rw [tpart_sum]
  exact wn_sum_le hA _ _

/-! ### products of coordinates: size, temporal size -/

/-- `n` factors, each of size `≤ B`, temporal size `≤ V` -/
def Good (B V : ℝ) (n : ℕ) (w : Rg) : Prop :=
  wn A w ≤ B ^ n ∧ nu A w ≤ n * B ^ n * V

variable {B V : ℝ} (hB : 0 ≤ B)
include hB

theorem good_one : Good (A := A) B V 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [wn_one hA]; simp
  · rw [nu_one hA]; simp

theorem good_mul {n n' : ℕ} {w w' : Rg} (hw : Good (A := A) B V n w) (hw' : Good (A := A) B V n' w')
    (hV : 0 ≤ V) : Good (A := A) B V (n + n') (w * w') := by
  refine ⟨?_, ?_⟩
  · calc wn A (w * w') ≤ wn A w * wn A w' := wn_mul_le hA _ _
      _ ≤ B ^ n * B ^ n' := mul_le_mul hw.1 hw'.1 (wn_nonneg hA _) (pow_nonneg hB _)
      _ = B ^ (n + n') := (pow_add _ _ _).symm
  · calc nu A (w * w') ≤ nu A w * wn A w' + wn A w * nu A w' := nu_mul_le hA _ _
      _ ≤ (n * B ^ n * V) * B ^ n' + B ^ n * (n' * B ^ n' * V) := by
          apply add_le_add
          · exact mul_le_mul hw.2 hw'.1 (wn_nonneg hA _) (by positivity)
          · exact mul_le_mul hw.1 hw'.2 (nu_nonneg hA _) (by positivity)
      _ = ((n + n' : ℕ) : ℝ) * B ^ (n + n') * V := by push_cast; rw [pow_add]; ring

theorem good_pow {n : ℕ} {w : Rg} (hw : Good (A := A) B V n w) (hV : 0 ≤ V) (k : ℕ) :
    Good (A := A) B V (k * n) (w ^ k) := by
  induction k with
  | zero => simpa using good_one hA hB
  | succ k ih =>
    have := good_mul hA hB ih hw hV
    rw [pow_succ, add_mul, one_mul]
    exact this

theorem good_prod {σ : Type*} [Fintype σ] (x : σ → Rg) (m : σ → ℕ)
    (hx : ∀ i, Good (A := A) B V 1 (x i)) (hV : 0 ≤ V) :
    Good (A := A) B V (∑ i, m i) (∏ i, x i ^ m i) := by
  classical
  have key : ∀ S : Finset σ, Good (A := A) B V (∑ i ∈ S, m i) (∏ i ∈ S, x i ^ m i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using good_one hA hB
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have := good_mul hA hB (good_pow hA hB (hx a) hV (m a)) ih hV
      simpa using this
  exact key Finset.univ

end nu

/-! ### denominators -/

/-- the integers inside `ℝ` -/
def ZZ : Subring ℝ := (Int.castRingHom ℝ).range

theorem mem_ZZ_iff (x : ℝ) : x ∈ ZZ ↔ ∃ n : ℤ, (n : ℝ) = x := Iff.rfl

/-- `z` has all coefficients in `l⁻¹ ℤ` -/
def Gd (l : ℕ) (z : Rg) : Prop := ∀ α, (l : ℝ) * coeff α z ∈ ZZ

theorem Gd_add {l : ℕ} {z w : Rg} (hz : Gd l z) (hw : Gd l w) : Gd l (z + w) := by
  intro α
  rw [coeff_add, mul_add]
  exact ZZ.add_mem (hz α) (hw α)

theorem Gd_zero (l : ℕ) : Gd l 0 := by
  intro α; simp [ZZ.zero_mem]

theorem Gd_sum {κ : Type*} (S : Finset κ) (f : κ → Rg) {l : ℕ} (h : ∀ k ∈ S, Gd l (f k)) :
    Gd l (∑ k ∈ S, f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Gd_zero l
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact Gd_add (h a (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Gd_mul {l l' : ℕ} {z w : Rg} (hz : Gd l z) (hw : Gd l' w) : Gd (l * l') (z * w) := by
  intro γ
  rw [coeff_mul, Nat.cast_mul, Finset.mul_sum]
  apply ZZ.sum_mem
  intro x _
  have := ZZ.mul_mem (hz x.1) (hw x.2)
  convert this using 1
  ring

theorem Gd_one : Gd 1 (1 : Rg) := by
  intro α
  rw [coeff_one]
  split_ifs
  · simp
  · simp [ZZ.zero_mem]

theorem Gd_pow {l : ℕ} {z : Rg} (hz : Gd l z) (k : ℕ) : Gd (l ^ k) (z ^ k) := by
  induction k with
  | zero => simp [Gd_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Gd_mul ih hz

theorem Gd_mul_nat {l : ℕ} {z : Rg} (hz : Gd l z) (t : ℕ) : Gd (l * t) z := by
  intro α
  have := ZZ.mul_mem (hz α) (natCast_mem ZZ t)
  convert this using 1
  push_cast; ring

theorem Gd_ratCast_mul {l : ℕ} {z : Rg} (hz : Gd l z) (q : ℚ) (D : ℕ)
    (hq : ∃ n : ℤ, (D : ℝ) * (q : ℝ) = n) : Gd (D * l) (algebraMap ℚ Rg q * z) := by
  intro α
  obtain ⟨n, hn⟩ := hq
  rw [coeff_ratCast_mul]
  have := ZZ.mul_mem ((mem_ZZ_iff _).mpr ⟨n, rfl⟩ : (n : ℝ) ∈ ZZ) (hz α)
  convert this using 1
  rw [← hn]; push_cast; ring

/-! ### evaluation of a rational polynomial at coordinates in `Rg` -/

theorem aeval_eq_sum {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ) (x : σ → Rg) :
    MvPolynomial.aeval x P =
      ∑ m ∈ P.support, algebraMap ℚ Rg (P.coeff m) * ∏ i, x i ^ m i := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']

theorem le_of_mem_support {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℚ} {m : σ →₀ ℕ}
    (hm : m ∈ P.support) {s : ℕ} (hdeg : P.totalDegree ≤ s) : ∑ i, m i ≤ s := by
  have hmdegree := (MvPolynomial.le_totalDegree hm).trans hdeg
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdegree

section aeval
variable {A : Var → ℝ} (hA : ∀ i, 0 < A i)
include hA

theorem wn_aeval_le {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ) (x : σ → Rg) {B E : ℝ} {s : ℕ}
    (hB : 1 ≤ B) (hE : ∀ m, |(P.coeff m : ℝ)| ≤ E) (hx : ∀ i, wn A (x i) ≤ B)
    (hdeg : P.totalDegree ≤ s) :
    wn A (MvPolynomial.aeval x P) ≤ P.support.card * E * B ^ s := by
  rw [aeval_eq_sum]
  have hB0 : 0 ≤ B := by linarith
  calc wn A (∑ m ∈ P.support, algebraMap ℚ Rg (P.coeff m) * ∏ i, x i ^ m i)
      ≤ ∑ m ∈ P.support, wn A (algebraMap ℚ Rg (P.coeff m) * ∏ i, x i ^ m i) := wn_sum_le hA _ _
    _ ≤ ∑ _m ∈ P.support, E * B ^ s := by
        apply Finset.sum_le_sum
        intro m hm
        rw [wn_ratCast_mul hA]
        have hg := good_prod (A := A) (B := B) (V := B) hA hB0 x (fun i => m i)
          (fun i => ⟨by simpa using hx i, by
            have h1 := (nu_le_wn hA (x i)).trans (hx i)
            simp only [Nat.cast_one, one_mul, pow_one]
            nlinarith⟩) hB0
        have h1 : wn A (∏ i, x i ^ m i) ≤ B ^ s :=
          hg.1.trans (pow_le_pow_right₀ hB (le_of_mem_support hm hdeg))
        exact mul_le_mul (hE m) h1 (wn_nonneg hA _) ((abs_nonneg _).trans (hE m))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem nu_aeval_le {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ) (x : σ → Rg) {B E V : ℝ} {s : ℕ}
    (hB : 1 ≤ B) (hV : 0 ≤ V) (hE : ∀ m, |(P.coeff m : ℝ)| ≤ E) (hx : ∀ i, wn A (x i) ≤ B)
    (hxv : ∀ i, nu A (x i) ≤ V) (hdeg : P.totalDegree ≤ s) :
    nu A (MvPolynomial.aeval x P) ≤ P.support.card * E * (s * B ^ s * V) := by
  rw [aeval_eq_sum]
  have hB0 : 0 ≤ B := by linarith
  calc nu A (∑ m ∈ P.support, algebraMap ℚ Rg (P.coeff m) * ∏ i, x i ^ m i)
      ≤ ∑ m ∈ P.support, nu A (algebraMap ℚ Rg (P.coeff m) * ∏ i, x i ^ m i) := nu_sum_le hA _ _
    _ ≤ ∑ _m ∈ P.support, E * (s * B ^ s * V) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [nu_ratCast_mul hA]
        have hg := good_prod (A := A) (B := B) (V := V) hA hB0 x (fun i => m i)
          (fun i => ⟨by simpa using hx i, by
            have h1 := hxv i
            simp only [Nat.cast_one, one_mul, pow_one]
            nlinarith⟩) hV
        have hms := le_of_mem_support hm hdeg
        have h1 : nu A (∏ i, x i ^ m i) ≤ s * B ^ s * V := by
          refine hg.2.trans ?_
          have h2 : ((∑ i, m i : ℕ) : ℝ) ≤ s := by exact_mod_cast hms
          have h3 : B ^ (∑ i, m i) ≤ B ^ s := pow_le_pow_right₀ hB hms
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (by positivity)) hV
        exact mul_le_mul (hE m) h1 (nu_nonneg hA _) ((abs_nonneg _).trans (hE m))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end aeval

theorem Gd_aeval {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ) (x : σ → Rg) {l D s : ℕ}
    (hx : ∀ i, Gd l (x i)) (hD : ∀ m, ∃ n : ℤ, (D : ℝ) * (P.coeff m : ℝ) = n)
    (hdeg : P.totalDegree ≤ s) : Gd (D * l ^ s) (MvPolynomial.aeval x P) := by
  rw [aeval_eq_sum]
  apply Gd_sum
  intro m hm
  have hp : Gd (l ^ (∑ i, m i)) (∏ i, x i ^ m i) := by
    classical
    have key : ∀ S : Finset σ, Gd (l ^ (∑ i ∈ S, m i)) (∏ i ∈ S, x i ^ m i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using Gd_one
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add]
        exact Gd_mul (Gd_pow (hx a) (m a)) ih
    exact key Finset.univ
  have hms := le_of_mem_support hm hdeg
  have hp' : Gd (l ^ s) (∏ i, x i ^ m i) := by
    have := Gd_mul_nat hp (l ^ (s - ∑ i, m i))
    rwa [← pow_add, Nat.add_sub_cancel' hms] at this
  exact Gd_ratCast_mul hp' _ D (hD m)

end Rg
end ClosureAux
end MultilinearJumps.Nilseq

end
