module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Bohr sets on a cyclic group

Bohr sets `B(Ω, ω) = {x : |1 - χ(x)| ≤ ω (χ ∈ Ω)}` in `ZMod N`, their additive behaviour
`B_s + B_t ⊆ B_{s+t}`, the lower bound `|B| ≥ (ω/10)^D N` and the doubling bound
`|B_2| ≤ C^D |B|` (Appendix A of the source). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal Real

namespace MultilinearJumps

/-- The character `x ↦ e(kx/N)` of `ZMod N` (source line 1116). -/
noncomputable def zchar (N : ℕ) (k x : ZMod N) : ℂ :=
  Complex.exp (2 * π * Complex.I * ((k.val * x.val : ℕ) : ℂ) / N)

noncomputable def bohrSet (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)) (ω : ℝ) : Finset (ZMod N) :=
  Finset.univ.filter fun x ↦ ∀ k ∈ Ω, ‖1 - zchar N k x‖ ≤ ω

namespace Bohr

variable {N : ℕ} [NeZero N]

/-- `ψ a = e(a / N)`. -/
noncomputable def psi (a : ZMod N) : ℂ :=
  Complex.exp (2 * π * Complex.I * ((a.val : ℕ) : ℂ) / N)

/-- The angle `2π a / N ∈ [0, 2π)`. -/
noncomputable def theta (a : ZMod N) : ℝ := 2 * π * (a.val : ℝ) / N

/-- The signed angle in `(-π, π]`. -/
noncomputable def eta (a : ZMod N) : ℝ := if theta a ≤ π then theta a else theta a - 2 * π

private lemma N_ne : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N

private lemma exp_mod (n : ℕ) :
    Complex.exp (2 * π * Complex.I * (n : ℂ) / N) =
      Complex.exp (2 * π * Complex.I * ((n % N : ℕ) : ℂ) / N) := by
  have h : (n : ℂ) = (N : ℂ) * ((n / N : ℕ) : ℂ) + ((n % N : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod n N).symm
  have h2 : 2 * π * Complex.I * (n : ℂ) / N =
      ((n / N : ℕ) : ℂ) * (2 * π * Complex.I) + 2 * π * Complex.I * ((n % N : ℕ) : ℂ) / N := by
    have h3 : 2 * π * Complex.I * ((N : ℂ) * ((n / N : ℕ) : ℂ)) / N =
        ((n / N : ℕ) : ℂ) * (2 * π * Complex.I) := by
      have := N_ne (N := N)
      field_simp
    rw [h, show 2 * π * Complex.I * ((N : ℂ) * ((n / N : ℕ) : ℂ) + ((n % N : ℕ) : ℂ)) / N =
      2 * π * Complex.I * ((N : ℂ) * ((n / N : ℕ) : ℂ)) / N +
        2 * π * Complex.I * ((n % N : ℕ) : ℂ) / N by ring, h3]
  rw [h2, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

lemma zchar_eq (k x : ZMod N) : zchar N k x = psi (k * x) := by
  unfold zchar psi
  rw [ZMod.val_mul, ← exp_mod]

lemma psi_add (a b : ZMod N) : psi (a + b) = psi a * psi b := by
  unfold psi
  rw [ZMod.val_add, ← exp_mod, ← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [NeZero N] in
lemma psi_eq_exp (a : ZMod N) : psi a = Complex.exp (Complex.I * (theta a : ℝ)) := by
  unfold psi theta
  congr 1
  push_cast
  ring

omit [NeZero N] in
lemma theta_nonneg (a : ZMod N) : 0 ≤ theta a := by
  unfold theta; positivity

lemma theta_lt (a : ZMod N) : theta a < 2 * π := by
  unfold theta
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have : (a.val : ℝ) < N := by exact_mod_cast ZMod.val_lt a
  rw [div_lt_iff₀ hN]
  nlinarith [Real.pi_pos]

omit [NeZero N] in
lemma psi_eq_exp_eta (a : ZMod N) : psi a = Complex.exp (Complex.I * (eta a : ℝ)) := by
  rw [psi_eq_exp]
  unfold eta
  split_ifs
  · rfl
  · rw [show Complex.I * ((theta a - 2 * π : ℝ) : ℂ) =
        Complex.I * (theta a : ℝ) - 2 * π * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

private lemma norm_exp_sub_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * β) - Complex.exp (Complex.I * α)‖ ≤ |β - α| := by
  have h : Complex.exp (Complex.I * β) - Complex.exp (Complex.I * α) =
      Complex.exp (Complex.I * α) * (Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := β - α)

omit [NeZero N] in
lemma norm_psi (a : ZMod N) : ‖psi a‖ = 1 := by
  rw [psi_eq_exp, Complex.norm_exp_I_mul_ofReal]

lemma close_of (u v c : ZMod N) (α β : ℝ) (hu : psi u = Complex.exp (Complex.I * α))
    (hv : psi v = Complex.exp (Complex.I * β)) (h : u = c + v) :
    ‖1 - psi c‖ ≤ |β - α| := by
  have h1 : psi u = psi c * psi v := by rw [h, psi_add]
  have h2 : ‖1 - psi c‖ = ‖psi v - psi u‖ := by
    rw [h1]
    have : psi v - psi c * psi v = psi v * (1 - psi c) := by ring
    rw [this, norm_mul, norm_psi, one_mul]
  rw [h2, hu, hv]
  exact norm_exp_sub_le α β

lemma mem_bohr_of_close (Ω : Finset (ZMod N)) (ω : ℝ) (ang : ZMod N → ℝ)
    (hang : ∀ a, psi a = Complex.exp (Complex.I * ang a)) (x x0 : ZMod N)
    (h : ∀ k ∈ Ω, |ang (k * x0) - ang (k * x)| ≤ ω) : x - x0 ∈ bohrSet N Ω ω := by
  unfold bohrSet
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun k hk ↦ ?_⟩
  rw [zchar_eq]
  exact (close_of (k * x) (k * x0) (k * (x - x0)) _ _ (hang _) (hang _)
    (by ring)).trans (h k hk)

omit [NeZero N] in
lemma card_le_of_shift (B F : Finset (ZMod N)) (x0 : ZMod N) (h : ∀ x ∈ F, x - x0 ∈ B) :
    F.card ≤ B.card :=
  Finset.card_le_card_of_injOn (fun x ↦ x - x0) h (fun _ _ _ _ hxy ↦ sub_left_injective hxy)

lemma floor_close {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ⌊u⌋₊ = ⌊v⌋₊) : |u - v| < 1 := by
  have h1 := Nat.floor_le hu
  have h2 := Nat.lt_floor_add_one u
  have h3 := Nat.floor_le hv
  have h4 := Nat.lt_floor_add_one v
  rw [h] at h1 h2
  rw [abs_lt]; constructor <;> linarith

lemma abs_lt_of_floor {ω u v : ℝ} (hω : 0 < ω) (hu : 0 ≤ u / ω) (hv : 0 ≤ v / ω)
    (h : ⌊u / ω⌋₊ = ⌊v / ω⌋₊) : |u - v| ≤ ω := by
  have := floor_close hu hv h
  rw [← sub_div, abs_div, abs_of_pos hω, div_lt_one hω] at this
  exact this.le

end Bohr

theorem bohrSet_add_subset (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)) {s t : ℝ} :
    ∀ x ∈ bohrSet N Ω s, ∀ y ∈ bohrSet N Ω t, x + y ∈ bohrSet N Ω (s + t) := by
  intro x hx y hy
  unfold bohrSet at hx hy ⊢
  rw [Finset.mem_filter] at hx hy ⊢
  refine ⟨Finset.mem_univ _, fun k hk ↦ ?_⟩
  have hx' := hx.2 k hk
  have hy' := hy.2 k hk
  rw [Bohr.zchar_eq] at hx' hy' ⊢
  rw [mul_add, Bohr.psi_add]
  have h : 1 - Bohr.psi (k * x) * Bohr.psi (k * y) =
      (1 - Bohr.psi (k * x)) + Bohr.psi (k * x) * (1 - Bohr.psi (k * y)) := by ring
  rw [h]
  calc ‖(1 - Bohr.psi (k * x)) + Bohr.psi (k * x) * (1 - Bohr.psi (k * y))‖
      ≤ ‖1 - Bohr.psi (k * x)‖ + ‖Bohr.psi (k * x) * (1 - Bohr.psi (k * y))‖ := norm_add_le _ _
    _ ≤ s + t := by
      rw [norm_mul, Bohr.norm_psi, one_mul]
      exact add_le_add hx' hy'

theorem card_bohrSet_ge (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)) (hΩ : Ω.Nonempty) {ω : ℝ}
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    (ω / 10) ^ Ω.card * N ≤ (bohrSet N Ω ω).card := by
  have _ := hΩ
  classical
  set M : ℕ := ⌈7 / ω⌉₊ with hM
  have h7 : 0 < 7 / ω := by positivity
  have hMpos : 0 < M := Nat.ceil_pos.mpr h7
  have hMle : (M : ℝ) ≤ 8 / ω := by
    have h1 := Nat.ceil_lt_add_one h7.le
    have h2 : 1 ≤ 1 / ω := by rw [le_div_iff₀ hω0]; linarith
    have : (8 : ℝ) / ω = 7 / ω + 1 / ω := by ring
    linarith
  let ρ : ZMod N → (Ω → ℕ) := fun x k ↦ ⌊Bohr.theta (k.1 * x) / ω⌋₊
  let t : Finset (Ω → ℕ) := Fintype.piFinset (fun _ ↦ Finset.range M)
  have htcard : t.card = M ^ Ω.card := by
    simp [t, Fintype.card_piFinset]
  have hmaps : ∀ x ∈ (Finset.univ : Finset (ZMod N)), ρ x ∈ t := by
    intro x _
    simp only [t, Fintype.mem_piFinset, Finset.mem_range, ρ]
    intro k
    rw [Nat.floor_lt (by have := Bohr.theta_nonneg (k.1 * x); positivity)]
    calc Bohr.theta (k.1 * x) / ω < (2 * π) / ω := by
          gcongr; exact Bohr.theta_lt _
      _ ≤ 7 / ω := by gcongr; linarith [Real.pi_lt_d2]
      _ ≤ M := Nat.le_ceil _
  have hMD : (0 : ℝ) < (M : ℝ) ^ Ω.card := by positivity
  have htne : t.Nonempty := by
    refine ⟨fun _ ↦ 0, ?_⟩
    simpa [t, Fintype.mem_piFinset] using fun _ _ ↦ hMpos
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := (Finset.univ : Finset (ZMod N))) (t := t) (f := ρ) (b := (N : ℝ) / (M : ℝ) ^ Ω.card)
    hmaps htne (by
      rw [htcard, nsmul_eq_mul]
      push_cast
      rw [mul_div_cancel₀ _ hMD.ne']
      simp)
  have hfib : ((Finset.univ.filter fun x ↦ ρ x = y).card : ℝ) ≤ (bohrSet N Ω ω).card := by
    have hne : (Finset.univ.filter fun x ↦ ρ x = y).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      rw [hcon] at hy
      have : (0 : ℝ) < (N : ℝ) / (M : ℝ) ^ Ω.card := by
        have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
        positivity
      simp at hy
      linarith
    obtain ⟨x0, hx0⟩ := hne
    rw [Finset.mem_filter] at hx0
    exact_mod_cast Bohr.card_le_of_shift _ _ x0 (fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      refine Bohr.mem_bohr_of_close Ω ω Bohr.theta Bohr.psi_eq_exp x x0 (fun k hk ↦ ?_)
      have := congrFun (hx.2.trans hx0.2.symm) ⟨k, hk⟩
      exact Bohr.abs_lt_of_floor hω0 (by have := Bohr.theta_nonneg (k * x0); positivity)
        (by have := Bohr.theta_nonneg (k * x); positivity) this.symm)
  have hpow : (ω / 10) ^ Ω.card ≤ 1 / (M : ℝ) ^ Ω.card := by
    rw [← one_div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hMpos)]
    have : (M : ℝ) * ω ≤ 8 := by
      have := mul_le_mul_of_nonneg_right hMle hω0.le
      rwa [div_mul_cancel₀ _ hω0.ne'] at this
    linarith
  calc (ω / 10) ^ Ω.card * N ≤ 1 / (M : ℝ) ^ Ω.card * N := by gcongr
    _ = (N : ℝ) / (M : ℝ) ^ Ω.card := by ring
    _ ≤ _ := hy
    _ ≤ _ := hfib

/-- An absolute constant (the number of arcs covering an arc of length `2πω`). -/
noncomputable def bohrDoublingConst : ℝ := 7

theorem card_bohrSet_two_le (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)) (hΩ : Ω.Nonempty) {ω : ℝ}
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    ((bohrSet N Ω (2 * ω)).card : ℝ) ≤ bohrDoublingConst ^ Ω.card * (bohrSet N Ω ω).card := by
  have _ := hΩ
  have _ := hω1
  classical
  set S := bohrSet N Ω (2 * ω) with hS
  let φ : ZMod N → (Ω → ℕ) := fun x k ↦ ⌊(Bohr.eta (k.1 * x) + π * ω) / ω⌋₊
  have hbd : ∀ x ∈ S, ∀ k ∈ Ω, |Bohr.eta (k * x)| ≤ π * ω := by
    intro x hx k hk
    have h1 : ‖1 - Bohr.psi (k * x)‖ ≤ 2 * ω := by
      have := (Finset.mem_filter.mp hx).2 k hk
      rwa [Bohr.zchar_eq] at this
    set a := k * x
    have h2 : ‖1 - Bohr.psi a‖ = 2 * Real.sin (Bohr.theta a / 2) := by
      rw [norm_sub_rev, Bohr.psi_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul]
      have : 0 ≤ Real.sin (Bohr.theta a / 2) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · linarith [Bohr.theta_nonneg a]
        · linarith [Bohr.theta_lt a, Real.pi_pos]
      simp [abs_of_nonneg this]
    rw [h2] at h1
    have hs : Real.sin (Bohr.theta a / 2) ≤ ω := by linarith
    have hθ0 := Bohr.theta_nonneg a
    have hθ1 := Bohr.theta_lt a
    have hpi := Real.pi_pos
    unfold Bohr.eta
    split_ifs with hle
    · rw [abs_of_nonneg hθ0]
      have := Real.mul_le_sin (x := Bohr.theta a / 2) (by linarith) (by linarith)
      have h3 : 2 / π * (Bohr.theta a / 2) ≤ ω := this.trans hs
      rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h3
      nlinarith
    · push Not at hle
      rw [abs_of_neg (by linarith)]
      have h4 : Real.sin (Bohr.theta a / 2) = Real.sin (π - Bohr.theta a / 2) := by
        rw [Real.sin_pi_sub]
      have := Real.mul_le_sin (x := π - Bohr.theta a / 2) (by linarith) (by linarith)
      have h3 : 2 / π * (π - Bohr.theta a / 2) ≤ ω := by rw [← h4] at this; exact this.trans hs
      rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h3
      nlinarith
  let t : Finset (Ω → ℕ) := Fintype.piFinset (fun _ ↦ Finset.range 7)
  have htcard : t.card = 7 ^ Ω.card := by
    simp [t, Fintype.card_piFinset]
  have himg : S.image φ ⊆ t := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [t, Fintype.mem_piFinset, Finset.mem_range, φ]
    intro k
    have hb := abs_le.mp (hbd x hx k.1 k.2)
    rw [Nat.floor_lt (by apply div_nonneg <;> nlinarith [Real.pi_pos])]
    rw [div_lt_iff₀ hω0]
    push_cast
    nlinarith [Real.pi_lt_d2, mul_lt_mul_of_pos_right Real.pi_lt_d2 hω0]
  have hfib : ∀ y ∈ S.image φ, (S.filter fun x ↦ φ x = y).card ≤ (bohrSet N Ω ω).card := by
    intro y hy
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hy
    apply Bohr.card_le_of_shift _ _ x0
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Bohr.mem_bohr_of_close Ω ω Bohr.eta Bohr.psi_eq_exp_eta x x0 (fun k hk ↦ ?_)
    have hfl := congrFun hx.2 ⟨k, hk⟩
    have b1 := abs_le.mp (hbd x hx.1 k hk)
    have b2 := abs_le.mp (hbd x0 hx0 k hk)
    have := Bohr.abs_lt_of_floor (ω := ω) (u := Bohr.eta (k * x0) + π * ω)
      (v := Bohr.eta (k * x) + π * ω) hω0
      (by apply div_nonneg <;> nlinarith [Real.pi_pos])
      (by apply div_nonneg <;> nlinarith [Real.pi_pos]) hfl.symm
    simpa using this
  have key := Finset.card_le_mul_card_image S (bohrSet N Ω ω).card hfib
  have hle : (S.image φ).card ≤ 7 ^ Ω.card := htcard ▸ Finset.card_le_card himg
  calc (S.card : ℝ) ≤ ((bohrSet N Ω ω).card * (S.image φ).card : ℕ) := by exact_mod_cast key
    _ ≤ ((bohrSet N Ω ω).card * 7 ^ Ω.card : ℕ) := by exact_mod_cast Nat.mul_le_mul_left _ hle
    _ = _ := by unfold bohrDoublingConst; push_cast; ring

end MultilinearJumps

end
