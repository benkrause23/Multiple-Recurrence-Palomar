module

public import MultipleRecurrence.Paper.Statements
public import MultipleRecurrence.Paper.EmbedCycle
public import MultipleRecurrence.Paper.AdjCore
public import MultipleRecurrence.Paper.AdjArith
public import MultipleRecurrence.Analysis.Elementary
public import MultipleRecurrence.Tests.Products

/-! # Proposition `adj` from Lemma `cyclicapprox`
Proof of `adj_of_cyclicApprox`: translate the interval into a prime cycle, group the centers by
residue and rounded endpoints, apply Lemma `cyclicapprox` to each group, and multiply by the
congruence test and the ramp. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace AdjProof

/-- The part of Lemma `cyclicapprox` after the choice of the exponent. -/
def CycBody (d : ℕ) (w : ℝ) (C : ℕ) : Prop :=
  ∀ p r ρ : ℝ, 2 ≤ p → 2 ≤ r → 0 < ρ → ρ < 1 →
  ∀ (n : ℕ) [NeZero n], n.Prime → Odd n → Real.exp ((2 + p + r + ρ⁻¹) ^ C) ≤ n →
  ∀ c : Fin d → ℤ, (∀ j, ((c j : ℤ) : ZMod n) ≠ 0) →
    (∀ i j, i ≠ j → ((c i : ℤ) : ZMod n) ≠ ((c j : ℤ) : ZMod n)) →
  ∀ μ χ : ZMod n → ℝ, (∀ x, 0 ≤ μ x ∧ μ x ≤ Real.exp p) → (n : ℝ)⁻¹ * ∑ x, μ x = 1 →
    (∀ x, |χ x| ≤ 1) →
  ∀ u : Fin d → ZMod n → ℝ, (∀ j x, |u j x| ≤ 1) →
  ∃ (K : ℕ) (cf : Fin K → ℝ) (ψ : Fin K → ℤ → ℝ),
    (K : ℝ) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
    (∀ ν, ψ ν ∈ Nils d ((2 + p + r + ρ⁻¹) ^ C)) ∧
    ∑ ν, |cf ν| ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
    avgNorm Finset.univ w
      (fun y : ZMod n => cycD c μ χ u y - ∑ ν, cf ν * ψ ν (y.val : ℤ)) ≤ ρ ∧
    avgNorm Finset.univ r (fun y : ZMod n => ∑ ν, |cf ν| * ψ ν (y.val : ℤ)) ≤
      (2 + ρ⁻¹) ^ C

lemma cyc_apply {k : ℕ} {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)} {C₀ w : ℝ}
    {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} {n : ℕ} [Fact n.Prime]
    (S : Setup b i C₀ lo hi E N n) (hinj : Function.Injective b)
    {C₁ : ℕ} (hC₁ : CycBody k w C₁)
    (χ : ℤ → ℝ) (hχ : ∀ x ∈ E, |χ x| ≤ 1) (u : Fin (k + 1) → ℤ → ℝ)
    (hu : ∀ j, j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1)
    {p r ρ' : ℝ} (hp : 2 ≤ p) (hr : 2 ≤ r) (hρ'0 : 0 < ρ') (hρ'1 : ρ' < 1)
    (hnodd : Odd n) (hexp : Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤ n)
    (hμ : (n : ℝ) / E.card ≤ Real.exp p) (M0 : ℕ) (γ : ℕ × ℕ × ℕ) :
    CycOut n k w r (Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁)) (Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁))
      ((2 + p + r + ρ'⁻¹) ^ C₁) ((2 + ρ'⁻¹) ^ C₁) ρ'
      (cycG n b i C₀ lo hi E N M0 χ u γ) := by
  have hw := embedded_weights_bounds S.hE S.hEI n S.hn
  have := hC₁ p r ρ' hp hr hρ'0 hρ'1 n (Fact.out : n.Prime) hnodd hexp
    (fun j : Fin k => (((cD n b i (i.succAbove j)).val : ℕ) : ℤ))
    (fun j => by
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact cD_ne_zero S hinj (Fin.succAbove_ne i j))
    (fun j j' hjj' h => by
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
      exact hjj' (Fin.succAbove_right_injective (cD_inj S hinj h)))
    (muD n lo E) (chiG n b i C₀ lo hi E N M0 χ γ)
    (fun z => ⟨(hw.1 z).1, (hw.1 z).2.trans hμ⟩) hw.2
    (abs_chiG_le S M0 χ hχ γ)
    (fun j => utD n b i lo hi u (i.succAbove j))
    (fun j z => abs_utD_le u (hu _) (Fin.succAbove_ne i j) z)
  exact this


lemma mk_setup {k : ℕ} {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)} {C₀ : ℝ} {lo hi : ℤ}
    {E : Finset ℤ} {N : ℤ → ℕ} {n bs : ℕ} (hC₀ : 0 < C₀) (hb0 : ∀ j, b j ≠ 0)
    (hE : E.Nonempty) (hEI : E ⊆ Finset.Icc lo hi)
    (hadm : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x))
    (hn : hi - lo + 1 < n) (hbsb : ∀ j, (b j).natAbs ≤ bs) (h2bs : 2 * bs < n) :
    Setup b i C₀ lo hi E N n where
  hC₀ := hC₀
  hb0 := hb0
  hE := hE
  hEI := hEI
  hN := hadm
  hn := hn
  hnb := fun j => by
    have := hbsb j
    rw [Int.abs_eq_natAbs]
    omega
  hnd := fun j j' => by
    have h1 := hbsb j
    have h2 := hbsb j'
    rw [Int.abs_eq_natAbs]
    omega


lemma grp_mem_T {k : ℕ} {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)} {C₀ : ℝ} {lo hi : ℤ}
    {E : Finset ℤ} {N : ℤ → ℕ} (hb0 : ∀ j, b j ≠ 0) {M0 : ℕ} (hM0 : 0 < M0)
    (hadm : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x))
    (hEI : E ⊆ Finset.Icc lo hi) {x : ℤ} (hx : x ∈ E) :
    grpOf (b i) lo (hi - lo + 1) M0 x (N x) ∈
      Finset.range (b i).natAbs ×ˢ Finset.range M0 ×ˢ Finset.range M0 := by
  have hxI := Finset.mem_Icc.mp (hEI hx)
  obtain ⟨hNpos, -, hxN, -⟩ := hadm x hx
  have hx'I := Finset.mem_Icc.mp (hxN i)
  have hH : (0 : ℤ) < hi - lo + 1 := by omega
  have hmin1 : lo ≤ min x (x + b i * N x) := le_min hxI.1 hx'I.1
  have hmin2 : min x (x + b i * N x) ≤ lo + (hi - lo + 1) - 1 := by
    have := min_le_left x (x + b i * N x); omega
  have hmax1 : lo ≤ max x (x + b i * N x) := hxI.1.trans (le_max_left _ _)
  have hmax2 : max x (x + b i * N x) ≤ lo + (hi - lo + 1) - 1 := by
    have := max_le hxI.2 hx'I.2; omega
  obtain ⟨-, -, ha⟩ := grp_bounds hH hM0 hmin1 hmin2
  obtain ⟨-, -, hb⟩ := grp_bounds hH hM0 hmax1 hmax2
  have hB : 0 < (b i).natAbs := Int.natAbs_pos.2 (hb0 i)
  simp only [grpOf, Finset.mem_product, Finset.mem_range]
  refine ⟨?_, ha, hb⟩
  have h1 : 0 ≤ x % ((b i).natAbs : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hB.ne')
  have h2 : x % ((b i).natAbs : ℤ) < (b i).natAbs := Int.emod_lt_of_pos _ (by exact_mod_cast hB)
  generalize x % ((b i).natAbs : ℤ) = z at h1 h2 ⊢
  omega


lemma adj_final {k : ℕ} (hk : 1 ≤ k) {b : Fin (k + 1) → ℤ} (hinj : Function.Injective b)
    {C₀ w : ℝ} (hw1 : 1 < w) (hw2 : w < 2) {C₁ C₃ C : ℕ} (hC₁ : CycBody k w C₁)
    (hC₃ : ∀ (s : ℕ) (p : ℝ), 2 ≤ p → ∀ F : Fin 3 → ℤ → ℝ, (∀ j, F j ∈ Nils s p) →
      (fun y => ∏ j, F j y) ∈ Nils s ((2 + p) ^ C₃))
    {bs : ℕ} {i : Fin (k + 1)} (hbsi : (b i).natAbs ≤ bs) (hC₀1 : 8 ≤ C₀)
    {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} {n : ℕ} [Fact n.Prime]
    (S : Setup b i C₀ lo hi E N n)
    (χ : ℤ → ℝ) (hχ : ∀ x ∈ E, |χ x| ≤ 1) (u : Fin (k + 1) → ℤ → ℝ)
    (hu : ∀ j, j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1)
    {p r ρ ρ' : ℝ} (hp2 : 2 ≤ p) (hr : 2 ≤ r) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ'0 : 0 < ρ') (hρ'1 : ρ' < 1) {M0 : ℕ} (hM0pos : 0 < M0)
    (hM0ge : 64 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ M0)
    (hHge : 16 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ ((hi - lo + 1 : ℤ) : ℝ))
    (hn2 : (n : ℝ) ≤ 2 * ((hi - lo + 1 : ℤ) : ℝ)) (hnodd : Odd n)
    (hexp : Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤ n) (hμ : (n : ℝ) / E.card ≤ Real.exp p)
    {T : Finset (ℕ × ℕ × ℕ)} (hT : ∀ x ∈ E, grpOf (b i) lo (hi - lo + 1) M0 x (N x) ∈ T)
    (hTρ : 4 * C₀ * T.card * ρ' ≤ ρ)
    (hK : (T.card : ℝ) * Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C))
    (hCf : C₀ * T.card * Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤
      Real.exp ((2 + p + r + ρ⁻¹) ^ C))
    (hP : (2 + ((2 + p + r + ρ'⁻¹) ^ C₁ + 5 + bs + 4 * (M0 : ℝ))) ^ C₃ ≤
      (2 + p + r + ρ⁻¹) ^ C)
    (hR : 2 * C₀ * T.card * (2 + ρ'⁻¹) ^ C₁ ≤ (2 + ρ⁻¹) ^ C) :
    ∃ (K : ℕ) (cf : Fin K → ℝ) (ψ : Fin K → ℤ → ℝ),
      (K : ℝ) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
      (∀ ν, ψ ν ∈ Nils k ((2 + p + r + ρ⁻¹) ^ C)) ∧
      ∑ ν, |cf ν| ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
      avgNorm (Finset.Icc lo hi) w (fun y =>
        signedAdjoint b i (Finset.Icc lo hi) E N χ u y - ∑ ν, cf ν * ψ ν y) ≤ ρ ∧
      avgNorm (Finset.Icc lo hi) r (fun y => ∑ ν, |cf ν| * ψ ν y) ≤ (2 + ρ⁻¹) ^ C := by
  have hC₀0 : 0 < C₀ := by linarith
  have ha0 : 0 ≤ (2 + p + r + ρ'⁻¹) ^ C₁ := by positivity
  have hBle : (b i).natAbs ≤ bs := hbsi
  obtain ⟨K, cf, ψ, hK1, hψ, hcf, hw, hr'⟩ := adj_core hk S χ hχ u hu hw1 hw2 hr hρ0 hρ1
    (by linarith) hM0pos hM0ge hHge hn2 T hT hTρ (Kmax := Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁))
    (Cmax := Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁)) (Pmax := (2 + p + r + ρ'⁻¹) ^ C₁)
    (Rmax := (2 + ρ'⁻¹) ^ C₁) (P := (2 + p + r + ρ'⁻¹) ^ C₁ + 5 + bs + 4 * (M0 : ℝ))
    hC₃ (by linarith [(Nat.cast_nonneg bs : (0 : ℝ) ≤ bs), (Nat.cast_nonneg M0 : (0 : ℝ) ≤ M0)])
    (by linarith [(Nat.cast_nonneg bs : (0 : ℝ) ≤ bs)])
    (by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + ((b i).natAbs : ℝ))
      have h2 : ((b i).natAbs : ℝ) ≤ bs := by exact_mod_cast hBle
      rw [Nat.cast_one]
      linarith)
    (by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + 4 * (M0 : ℝ))
      have h2 : (0 : ℝ) ≤ M0 := Nat.cast_nonneg M0
      rw [Nat.cast_one]
      linarith [(Nat.cast_nonneg bs : (0 : ℝ) ≤ bs)])
    (fun γ _ => cyc_apply S hinj hC₁ χ hχ u hu hp2 hr hρ'0 hρ'1 hnodd hexp hμ M0 γ)
  refine ⟨K, cf, ψ, hK1.trans hK, fun ν => ?_, hcf.trans hCf, hw, hr'.trans hR⟩
  exact Nils.mono (hψ ν) le_rfl hP


/-- The numerical conclusions of the exponent lemma, for the data of one application. -/
def ExpFacts (C₀ : ℝ) (bs A₀ C₁ C₃ C : ℕ) : Prop :=
  ∀ (p r ρ ρ' : ℝ) (G M0 : ℕ), 2 ≤ p → 2 ≤ r → 0 < ρ → ρ < 1 →
      (M0 : ℝ) ≤ A₀ * (2 + ρ⁻¹) ^ 2 → (G : ℝ) ≤ bs * (M0 : ℝ) ^ 2 →
      ρ'⁻¹ = 4 * C₀ * G * ρ⁻¹ →
      (2 + p + r + ρ'⁻¹) ^ C₁ ≤ (2 + p + r + ρ⁻¹) ^ C ∧
      (G : ℝ) * Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
      C₀ * G * Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
      (2 + ((2 + p + r + ρ'⁻¹) ^ C₁ + 5 + bs + 4 * (M0 : ℝ))) ^ C₃ ≤ (2 + p + r + ρ⁻¹) ^ C ∧
      2 * C₀ * G * (2 + ρ'⁻¹) ^ C₁ ≤ (2 + ρ⁻¹) ^ C ∧
      16 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ (2 + p + r + ρ⁻¹) ^ C ∧
      2 * (bs : ℝ) + 3 ≤ (2 + p + r + ρ⁻¹) ^ C

lemma mu_le_exp {Hn n : ℕ} {Ec : ℕ} (hE : 0 < Ec) (hn2 : n < 2 * Hn) {p : ℝ}
    (hp : 2 + Real.log ((Hn : ℝ) / Ec) ≤ p) (hH : 0 < Hn) :
    (n : ℝ) / Ec ≤ Real.exp p := by
  have hEr : (0 : ℝ) < Ec := by exact_mod_cast hE
  have hHr : (0 : ℝ) < Hn := by exact_mod_cast hH
  have h1 : Real.exp (2 + Real.log ((Hn : ℝ) / Ec)) = Real.exp 2 * ((Hn : ℝ) / Ec) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h3 : (n : ℝ) ≤ 2 * Hn := by exact_mod_cast hn2.le
  calc (n : ℝ) / Ec ≤ 2 * Hn / Ec := by gcongr
    _ ≤ Real.exp 2 * ((Hn : ℝ) / Ec) := by
        rw [mul_div_assoc']
        gcongr
        linarith
    _ = Real.exp (2 + Real.log ((Hn : ℝ) / Ec)) := h1.symm
    _ ≤ Real.exp p := Real.exp_le_exp.2 hp

lemma grid_params {C₀ ρ : ℝ} (hC₀ : 1 ≤ C₀) (hρ0 : 0 < ρ) {B bs : ℕ} (hB : 0 < B)
    (hBbs : B ≤ bs) :
    ∃ M0 : ℕ, 0 < M0 ∧ (M0 : ℝ) ≤ ⌈64 * C₀ ^ 2⌉₊ * (2 + ρ⁻¹) ^ 2 ∧
      64 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ M0 ∧ 0 < B * (M0 * M0) ∧
      ((B * (M0 * M0) : ℕ) : ℝ) ≤ bs * (M0 : ℝ) ^ 2 := by
  have hρinv : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hA₀pos : 0 < ⌈64 * C₀ ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hceilpos : 0 < ⌈ρ⁻¹⌉₊ := Nat.ceil_pos.2 hρinv
  have hM0pos : 0 < ⌈64 * C₀ ^ 2⌉₊ * ⌈ρ⁻¹⌉₊ ^ 2 := Nat.mul_pos hA₀pos (pow_pos hceilpos 2)
  refine ⟨⌈64 * C₀ ^ 2⌉₊ * ⌈ρ⁻¹⌉₊ ^ 2, hM0pos, ?_, ?_, by positivity, ?_⟩
  · have h1 : (⌈ρ⁻¹⌉₊ : ℝ) ≤ 2 + ρ⁻¹ := by
      have := Nat.ceil_lt_add_one hρinv.le
      linarith
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2)
      (Nat.cast_nonneg _)
  · have h1 : 64 * C₀ ^ 2 ≤ (⌈64 * C₀ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (ρ⁻¹) ^ 2 ≤ (⌈ρ⁻¹⌉₊ : ℝ) ^ 2 :=
      pow_le_pow_left₀ hρinv.le (Nat.le_ceil _) 2
    push_cast
    exact mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
  · push_cast
    have : (B : ℝ) ≤ bs := by exact_mod_cast hBbs
    have h0 : (0 : ℝ) ≤ (⌈64 * C₀ ^ 2⌉₊ * ⌈ρ⁻¹⌉₊ ^ 2 : ℕ) ^ 2 := sq_nonneg _
    push_cast at h0 ⊢
    nlinarith

lemma rho_prime {C₀ ρ : ℝ} (hC₀ : 1 ≤ C₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {G : ℕ} (hG : 0 < G) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < 1 ∧ ρ'⁻¹ = 4 * C₀ * G * ρ⁻¹ ∧ 4 * C₀ * G * ρ' ≤ ρ := by
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hd : 0 < 4 * C₀ * G := by positivity
  refine ⟨ρ / (4 * C₀ * G), by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_one hd]; nlinarith
  · rw [inv_div]; field_simp
  · rw [mul_div_cancel₀ _ hd.ne']

theorem adj_inner {k : ℕ} (hk : 1 ≤ k) {b : Fin (k + 1) → ℤ} (hinj : Function.Injective b)
    (hb0 : ∀ j, b j ≠ 0) {C₀ w : ℝ} (hC₀ : 8 * (Paper.bStar b : ℝ) ≤ C₀)
    (hw1 : 1 < w) (hw2 : w < 2) {C₁ C₃ C : ℕ} (hC₁ : CycBody k w C₁)
    (hC₃ : ∀ (s : ℕ) (p : ℝ), 2 ≤ p → ∀ F : Fin 3 → ℤ → ℝ, (∀ j, F j ∈ Nils s p) →
      (fun y => ∏ j, F j y) ∈ Nils s ((2 + p) ^ C₃))
    (hCexp : ExpFacts C₀ (Paper.bStar b) ⌈64 * C₀ ^ 2⌉₊ C₁ C₃ C)
    (lo hi : ℤ) (E : Finset ℤ) (N : ℤ → ℕ) (i : Fin (k + 1)) (χ : ℤ → ℝ)
    (u : Fin (k + 1) → ℤ → ℝ) (p r ρ : ℝ)
    (hE : E.Nonempty) (hEI : E ⊆ Finset.Icc lo hi)
    (hadm : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x))
    (hχ : ∀ x ∈ E, |χ x| ≤ 1) (hu : ∀ j, j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1)
    (hp : 2 + Real.log (((Finset.Icc lo hi).card : ℝ) / E.card) ≤ p) (hr : 2 ≤ r)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hH : Real.exp ((2 + p + r + ρ⁻¹) ^ C) ≤ (Finset.Icc lo hi).card) :
    ∃ (K : ℕ) (cf : Fin K → ℝ) (ψ : Fin K → ℤ → ℝ),
      (K : ℝ) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
      (∀ ν, ψ ν ∈ Nils k ((2 + p + r + ρ⁻¹) ^ C)) ∧
      ∑ ν, |cf ν| ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) ∧
      avgNorm (Finset.Icc lo hi) w (fun y =>
        signedAdjoint b i (Finset.Icc lo hi) E N χ u y - ∑ ν, cf ν * ψ ν y) ≤ ρ ∧
      avgNorm (Finset.Icc lo hi) r (fun y => ∑ ν, |cf ν| * ψ ν y) ≤ (2 + ρ⁻¹) ^ C := by
  classical
  obtain ⟨bs, hbs⟩ : ∃ bs : ℕ, bs = Paper.bStar b := ⟨_, rfl⟩
  rw [← hbs] at hC₀ hCexp
  have hbsb : ∀ j, (b j).natAbs ≤ bs := fun j => by
    rw [hbs]; exact Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ j)
  have hbs1 : 1 ≤ bs := by
    have h1 := hbsb 0
    have h2 := Int.natAbs_pos.2 (hb0 0)
    omega
  have hC₀1 : 8 ≤ C₀ := by
    have : (1 : ℝ) ≤ bs := by exact_mod_cast hbs1
    linarith
  have hC₀pos : 0 < C₀ := by linarith
  obtain ⟨x0, hx0⟩ := hE
  have hE' : E.Nonempty := ⟨x0, hx0⟩
  obtain ⟨Hn, hHn⟩ : ∃ Hn : ℕ, Hn = (Finset.Icc lo hi).card := ⟨_, rfl⟩
  rw [← hHn] at hp hH
  have hx0I := Finset.mem_Icc.mp (hEI hx0)
  have hHn_int : (hi - lo + 1 : ℤ) = Hn := by
    rw [hHn, Int.card_Icc]; omega
  have hHn_real : ((hi - lo + 1 : ℤ) : ℝ) = Hn := by rw [hHn_int]; simp
  have hEc : (E.card : ℝ) ≤ Hn := by rw [hHn]; exact_mod_cast Finset.card_le_card hEI
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hE'.card_pos
  have hp2 : 2 ≤ p := by
    have : 0 ≤ Real.log ((Hn : ℝ) / E.card) :=
      Real.log_nonneg ((one_le_div hEpos).2 hEc)
    linarith
  -- the grid parameter and the groups
  have hBpos : 0 < (b i).natAbs := Int.natAbs_pos.2 (hb0 i)
  obtain ⟨M0, hM0pos, hM0le, hM0ge, hGpos, hGle⟩ :=
    grid_params (C₀ := C₀) (ρ := ρ) (by linarith) hρ0 hBpos (hbsb i)
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × ℕ × ℕ),
      T = Finset.range (b i).natAbs ×ˢ Finset.range M0 ×ˢ Finset.range M0 := ⟨_, rfl⟩
  have hTcard : T.card = (b i).natAbs * (M0 * M0) := by
    rw [hT, Finset.card_product, Finset.card_product]; simp
  rw [← hTcard] at hGpos hGle
  obtain ⟨ρ', hρ'pos, hρ'1, hρ'inv, hTρ⟩ := rho_prime (by linarith : 1 ≤ C₀) hρ0 hρ1 hGpos
  obtain ⟨hE1, hE2, hE3, hE4, hE5, hE6, hE7⟩ :=
    hCexp p r ρ ρ' T.card M0 hp2 hr hρ0 hρ1 hM0le hGle hρ'inv
  have hqH : (2 + p + r + ρ⁻¹) ^ C ≤ Hn := by
    have := Real.add_one_le_exp ((2 + p + r + ρ⁻¹) ^ C)
    linarith
  have hH2 : 2 * bs + 3 ≤ Hn := by
    have : (2 * (bs : ℝ) + 3) ≤ Hn := hE7.trans hqH
    exact_mod_cast this
  obtain ⟨n, hnp, hn1, hn2⟩ := exists_prime_between Hn (by omega)
  have : Fact n.Prime := ⟨hnp⟩
  have : NeZero n := ⟨hnp.ne_zero⟩
  have hnodd : Odd n := hnp.odd_of_ne_two (by omega)
  have hnint : (hi - lo + 1 : ℤ) < n := by rw [hHn_int]; exact_mod_cast hn1
  have hnr : (n : ℝ) ≤ 2 * ((hi - lo + 1 : ℤ) : ℝ) := by
    rw [hHn_real]; exact_mod_cast hn2.le
  have hS : Setup b i C₀ lo hi E N n :=
    mk_setup hC₀pos hb0 hE' hEI hadm hnint hbsb (by omega)
  have hHge : 16 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ ((hi - lo + 1 : ℤ) : ℝ) := by
    rw [hHn_real]; exact hE6.trans hqH
  have hexp : Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤ n := by
    have h1 : Real.exp ((2 + p + r + ρ'⁻¹) ^ C₁) ≤ Real.exp ((2 + p + r + ρ⁻¹) ^ C) :=
      Real.exp_le_exp.2 hE1
    have h2 : (Hn : ℝ) < n := by exact_mod_cast hn1
    linarith
  have hμ : (n : ℝ) / E.card ≤ Real.exp p :=
    mu_le_exp hE'.card_pos hn2 hp (by omega)
  have hTmem : ∀ x ∈ E, grpOf (b i) lo (hi - lo + 1) M0 x (N x) ∈ T := by
    intro x hx
    rw [hT]
    exact grp_mem_T hb0 hM0pos hadm hEI hx
  exact adj_final hk hinj hw1 hw2 hC₁ hC₃ (hbsb i) hC₀1 hS χ hχ u hu hp2 hr hρ0 hρ1
    hρ'pos hρ'1 hM0pos hM0ge hHge hnr hnodd hexp hμ hTmem hTρ hE2 hE3 hE4 hE5

end AdjProof

theorem adj_of_cyclicApprox {m : ℕ} (b : Fin m → ℤ) (C₀ w : ℝ)
    (h : ∀ d, d ≤ m - 1 → CyclicApproxStatement m d w) : AdjStatement b C₀ w := by
  intro hm hinj hb0 hC₀ hw1 hw2 hconj
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨C₁, hC₁⟩ := h k (by omega) hw1 hw2 hconj (by omega)
  obtain ⟨C₃, hC₃⟩ := exists_Nils_prod 3
  have hbs1 : 1 ≤ Paper.bStar b := by
    have h1 : (b 0).natAbs ≤ Paper.bStar b :=
      Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ 0)
    have h2 := Int.natAbs_pos.2 (hb0 0)
    omega
  have hC₀1 : 1 ≤ C₀ := by
    have : (1 : ℝ) ≤ Paper.bStar b := by exact_mod_cast hbs1
    linarith
  obtain ⟨C, hCexp⟩ := AdjProof.exists_exponent C₀ (Paper.bStar b) ⌈64 * C₀ ^ 2⌉₊ C₁ C₃ hC₀1
  refine ⟨C, ?_⟩
  intro lo hi E N i χ u p r ρ hE hEI hadm hχ hu hp hr hρ0 hρ1 hH
  exact AdjProof.adj_inner hk hinj hb0 hC₀ hw1 hw2 hC₁ hC₃ hCexp lo hi E N i χ u p r ρ hE hEI
    hadm hχ hu hp hr hρ0 hρ1 hH

end MultilinearJumps
