module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MultipleRecurrence.Analysis.Bohr
public import MultipleRecurrence.Analysis.BohrRegular
public import MultipleRecurrence.Analysis.Dissociated
public import MultipleRecurrence.Analysis.LargeCharDecomp
public import MultipleRecurrence.Analysis.CharStable

/-! # The Bohr set of the character selection
Appendix A, Lemma `localap`: a greedy maximal dissociated list of large characters of `m_X`
yields a regular Bohr set `C ⊆ B` on whose difference set every large character is close to `1`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace LargeSpectrumBohr

/-- `k` is a large frequency of `m_X`. -/
def Large (N : ℕ) (X : Finset (ZMod N)) (k : ZMod N) : Prop :=
  (1 : ℝ) / 2 ≤ ‖(X.card : ℂ)⁻¹ * ∑ x ∈ X, (starRingEnd ℂ) (zchar N k x)‖

/-- The list `k` is dissociated at threshold `ρ` for the average over `B`. -/
def Diss (N : ℕ) (B : Finset (ZMod N)) (ρ : ℝ) {ℓ : ℕ} (k : Fin ℓ → ZMod N) : Prop :=
  ∀ ε : Fin ℓ → ℤ, (∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) → ε ≠ 0 →
    ‖(B.card : ℂ)⁻¹ * ∑ x ∈ B, (starRingEnd ℂ) (zchar N (∑ j, ε j • k j) x)‖ < ρ

section chars

variable {N : ℕ} [NeZero N]

lemma zchar_add (a b t : ZMod N) : zchar N (a + b) t = zchar N a t * zchar N b t := by
  rw [Bohr.zchar_eq, Bohr.zchar_eq, Bohr.zchar_eq, add_mul, Bohr.psi_add]

lemma norm_zchar (k t : ZMod N) : ‖zchar N k t‖ = 1 := by
  rw [Bohr.zchar_eq, Bohr.norm_psi]

omit [NeZero N] in
lemma zchar_zero (t : ZMod N) : zchar N 0 t = 1 := by
  simp [zchar]

lemma norm_one_sub_zchar_neg (a t : ZMod N) :
    ‖1 - zchar N (-a) t‖ = ‖1 - zchar N a t‖ := by
  have h : zchar N a t * zchar N (-a) t = 1 := by
    rw [← zchar_add, add_neg_cancel, zchar_zero]
  calc ‖1 - zchar N (-a) t‖ = ‖zchar N a t‖ * ‖1 - zchar N (-a) t‖ := by
        rw [norm_zchar, one_mul]
    _ = ‖zchar N a t - 1‖ := by rw [← norm_mul, mul_sub, mul_one, h]
    _ = _ := norm_sub_rev _ _

lemma zchar_neg_right (k t : ZMod N) : zchar N k (-t) = zchar N (-k) t := by
  rw [Bohr.zchar_eq, Bohr.zchar_eq, mul_neg, neg_mul]

lemma neg_mem_bohrSet {Ω : Finset (ZMod N)} {r : ℝ} {x : ZMod N} (hx : x ∈ bohrSet N Ω r) :
    -x ∈ bohrSet N Ω r := by
  unfold bohrSet at hx ⊢
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _, fun k hk => ?_⟩
  rw [zchar_neg_right, norm_one_sub_zchar_neg]
  exact hx.2 k hk

lemma norm_one_sub_zchar_add (a b t : ZMod N) :
    ‖1 - zchar N (a + b) t‖ ≤ ‖1 - zchar N a t‖ + ‖1 - zchar N b t‖ := by
  have : 1 - zchar N (a + b) t = (1 - zchar N a t) + zchar N a t * (1 - zchar N b t) := by
    rw [zchar_add]; ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_zchar, one_mul]

lemma norm_one_sub_zchar_smul (ε : ℤ) (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (a t : ZMod N) :
    ‖1 - zchar N (ε • a) t‖ ≤ ‖1 - zchar N a t‖ := by
  rcases hε with h | h | h <;> simp [h, zchar_zero, norm_one_sub_zchar_neg]

lemma norm_one_sub_zchar_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod N) (t : ZMod N) :
    ‖1 - zchar N (∑ j ∈ s, f j) t‖ ≤ ∑ j ∈ s, ‖1 - zchar N (f j) t‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zchar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm_one_sub_zchar_add _ _ _).trans (by linarith)

lemma norm_one_sub_zchar_decomp {ℓ : ℕ} (kk ψ : ZMod N) (k : Fin ℓ → ZMod N) (ε : Fin ℓ → ℤ)
    (hε : ∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) (hψ : ψ = kk + ∑ j, ε j • k j) (t : ZMod N) :
    ‖1 - zchar N kk t‖ ≤ ‖1 - zchar N ψ t‖ + ∑ j, ‖1 - zchar N (k j) t‖ := by
  have hkk : kk = ψ + ∑ j, (-ε j) • k j := by
    rw [hψ]
    simp only [neg_smul, Finset.sum_neg_distrib]
    abel
  rw [hkk]
  refine (norm_one_sub_zchar_add _ _ _).trans ?_
  have h1 := norm_one_sub_zchar_sum Finset.univ (fun j => (-ε j) • k j) t
  have h2 : ∑ j, ‖1 - zchar N ((-ε j) • k j) t‖ ≤ ∑ j, ‖1 - zchar N (k j) t‖ :=
    Finset.sum_le_sum fun j _ =>
      norm_one_sub_zchar_smul _ (by rcases hε j with h | h | h <;> simp [h]) _ _
  have h3 : ‖1 - zchar N (ψ + ∑ j, (-ε j) • k j) t‖ = ‖1 - zchar N (kk) t‖ := by
    rw [← hkk]
  linarith

end chars

/-- The greedy step: a maximal admissible list of length `< L₀`. -/
lemma exists_maximal_list (N : ℕ) [NeZero N] (B X : Finset (ZMod N)) (hXB : X ⊆ B)
    (hX : X.Nonempty) (L₀ : ℕ) (hL : 16 * Real.log (2 * B.card / X.card) < L₀) :
    ∃ ℓ : ℕ, ℓ < L₀ ∧ ∃ k : Fin ℓ → ZMod N, (∀ j, Large N X (k j)) ∧
      Diss N B ((2 : ℝ)⁻¹ ^ (2 * L₀)) k ∧
      ∀ kk, Large N X kk →
        ¬ Diss N B ((2 : ℝ)⁻¹ ^ (2 * L₀)) (Fin.snoc k kk : Fin (ℓ + 1) → ZMod N) := by
  classical
  let P : ℕ → Prop := fun n => ∃ k : Fin n → ZMod N, (∀ j, Large N X (k j)) ∧
    Diss N B ((2 : ℝ)⁻¹ ^ (2 * L₀)) k
  have hP0 : P 0 :=
    ⟨Fin.elim0, fun j => j.elim0, fun ε _ hne => absurd (Subsingleton.elim ε 0) hne⟩
  have hPL : ¬ P L₀ := by
    rintro ⟨k, hk, hd⟩
    have := dissociated_list_length N B X hXB hX L₀ k hk hd
    linarith
  have hex : ∃ n, ¬ P n := ⟨L₀, hPL⟩
  have hm_le : Nat.find hex ≤ L₀ := Nat.find_min' hex hPL
  have hm_ne : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this hP0
  obtain ⟨ℓ, hℓ⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hPℓ : P ℓ := by
    have := Nat.find_min hex (show ℓ < Nat.find hex by omega)
    exact not_not.mp this
  have hnot : ¬ P (ℓ + 1) := by
    have := Nat.find_spec hex
    rw [hℓ] at this
    exact this
  obtain ⟨k, hk, hd⟩ := hPℓ
  refine ⟨ℓ, by omega, k, hk, hd, fun kk hkk hdiss => hnot ⟨Fin.snoc k kk, ?_, hdiss⟩⟩
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]; exact hkk
  · simp only [Fin.snoc_castSucc]; exact hk i

lemma key_bound (Creg : ℝ) (hC : 0 < Creg) (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (hΩ : Ω.Nonempty) (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hreg : IsRegularBohr Creg N Ω ω)
    {ρ : ℝ} (hρ : 0 < ρ) (s' : ℝ) (hs0 : 0 < s') (hs1 : s' < 1) {ℓ : ℕ} (k : Fin ℓ → ZMod N)
    (hdiss : Diss N (bohrSet N Ω ω) ρ k) (kk : ZMod N)
    (hnot : ¬ Diss N (bohrSet N Ω ω) ρ (Fin.snoc k kk : Fin (ℓ + 1) → ZMod N))
    (t : ZMod N) (ht : t ∈ bohrSet N Ω (1 / (Creg * Ω.card) * s' * ω)) :
    ‖1 - zchar N kk t‖ ≤ 4 * s' / ρ + ∑ j, ‖1 - zchar N (k j) t‖ := by
  have hsymm : ∀ x ∈ bohrSet N Ω ω, -x ∈ bohrSet N Ω ω := fun x hx => neg_mem_bohrSet hx
  obtain ⟨ε, hε, hge⟩ := large_char_decomp N _ hsymm ℓ k hdiss kk hnot
  have h1 := character_stable_of_large Creg hC N Ω hΩ ω hω0 hω1 hreg
    (kk + ∑ j, ε j • k j) hρ hge s' hs0 hs1 t ht
  have h2 := norm_one_sub_zchar_decomp kk (kk + ∑ j, ε j • k j) k ε hε rfl t
  linarith

lemma log_width_bound (Creg : ℝ) (hC : 0 < Creg) (D Λ δ ρ ω ω₀ ωC : ℝ) (L₀ ℓ : ℕ)
    (hD : 1 ≤ D) (hΛ : 0 < Λ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ)
    (hρlog : Real.log ρ⁻¹ ≤ 2 * L₀) (hℓ : ℓ ≤ L₀) (hL₀ : (L₀ : ℝ) ≤ 100 * Λ + 1)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hω₀ : ω₀ = min (1 / (Creg * D) * (ρ * δ / 16) * ω) (min (δ / (4 * (ℓ + 1))) ω))
    (hωC : ω₀ ≤ 2 * ωC) (hωCpos : 0 < ωC) :
    Real.log (ω / ωC) ≤ (300 + |Real.log Creg|) * (2 + D + Λ + Real.log δ⁻¹) := by
  have hDpos : 0 < D := by linarith
  have hω₀pos : 0 < ω₀ := by
    rw [hω₀]
    refine lt_min (by positivity) (lt_min (by positivity) hω0)
  have h1 : Real.log (ω / ωC) ≤ Real.log (2 * ω / ω₀) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hωCpos hω₀pos]
    nlinarith
  have hlogδ : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ0).mpr hδ1)
  have hA : 0 ≤ |Real.log Creg| := abs_nonneg _
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hL0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
  have hℓR : (ℓ : ℝ) ≤ L₀ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hexp : (300 + |Real.log Creg|) * (2 + D + Λ + Real.log δ⁻¹) =
      600 + 2 * |Real.log Creg| + 300 * D + |Real.log Creg| * D + 300 * Λ +
        |Real.log Creg| * Λ + 300 * Real.log δ⁻¹ + |Real.log Creg| * Real.log δ⁻¹ := by ring
  have hm1 := mul_nonneg hA hDpos.le
  have hm2 := mul_nonneg hA hΛ.le
  have hm3 := mul_nonneg hA hlogδ
  refine h1.trans ?_
  have hcases : ω₀ = 1 / (Creg * D) * (ρ * δ / 16) * ω ∨ ω₀ = δ / (4 * (ℓ + 1)) ∨ ω₀ = ω := by
    rcases min_choice (1 / (Creg * D) * (ρ * δ / 16) * ω) (min (δ / (4 * (ℓ + 1))) ω) with h | h
    · left; rw [hω₀, h]
    · rcases min_choice (δ / (4 * (ℓ + 1))) ω with h' | h'
      · right; left; rw [hω₀, h, h']
      · right; right; rw [hω₀, h, h']
  rcases hcases with h | h | h
  · -- first regime
    have heq : 2 * ω / ω₀ = 32 * Creg * D * ρ⁻¹ * δ⁻¹ := by
      rw [h]; field_simp; ring
    rw [heq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log 32 ≤ 31 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 32 by norm_num); linarith
    have e2 : Real.log Creg ≤ |Real.log Creg| := le_abs_self _
    have e3 : Real.log D ≤ D := by
      have := Real.log_le_sub_one_of_pos hDpos; linarith
    nlinarith
  · have heq : 2 * ω / ω₀ = 8 * (ℓ + 1) * ω * δ⁻¹ := by
      rw [h]; field_simp; ring
    have hle : 2 * ω / ω₀ ≤ 8 * (ℓ + 1) * δ⁻¹ := by
      rw [heq]
      have hpos : (0 : ℝ) ≤ 8 * (ℓ + 1) * δ⁻¹ := by positivity
      calc 8 * ((ℓ : ℝ) + 1) * ω * δ⁻¹ = (8 * ((ℓ : ℝ) + 1) * δ⁻¹) * ω := by ring
        _ ≤ (8 * ((ℓ : ℝ) + 1) * δ⁻¹) * 1 := mul_le_mul_of_nonneg_left hω1 hpos
        _ = _ := mul_one _
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log 8 ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
    have e2 : Real.log ((ℓ : ℝ) + 1) ≤ ℓ := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (ℓ : ℝ) + 1 by positivity); linarith
    nlinarith
  · have heq : 2 * ω / ω₀ = 2 := by
      rw [h]; field_simp
    rw [heq]
    nlinarith

end LargeSpectrumBohr

/-- The character-selection step of Lemma `localap`: a regular Bohr set `C ⊆ B` on whose difference
set every large character of `m_X` is within `δ` of `1`. -/
theorem exists_bohr_for_large_spectrum (Creg : ℝ) (hCreg : 0 < Creg)
    (hdil : ∀ (N : ℕ) [NeZero N] (Ω : Finset (ZMod N)), Ω.Nonempty →
      ∀ ω a : ℝ, 0 < ω → ω ≤ 1 → 0 < a → a ≤ 1 →
        ∃ s ∈ Set.Icc (a / 2) a, IsRegularBohr Creg N Ω (s * ω)) :
    ∃ c₁ : ℝ, ∀ (N : ℕ) [NeZero N] (Ω X : Finset (ZMod N)) (ω δ : ℝ),
      Ω.Nonempty → 0 < ω → ω ≤ 1 → IsRegularBohr Creg N Ω ω →
      X.Nonempty → X ⊆ bohrSet N Ω ω → 0 < δ → δ ≤ 1 →
      ∃ (ΩC : Finset (ZMod N)) (ωC : ℝ), Ω ⊆ ΩC ∧ 0 < ωC ∧ ωC ≤ ω ∧
        IsRegularBohr Creg N ΩC ωC ∧
        (ΩC.card : ℝ) ≤ Ω.card + c₁ * (1 + Real.log (2 * (bohrSet N Ω ω).card / X.card)) ∧
        Real.log (ω / ωC) ≤ c₁ * (2 + Ω.card + Real.log (2 * (bohrSet N Ω ω).card / X.card) +
          Real.log δ⁻¹) ∧
        ∀ k : ZMod N, (1 : ℝ) / 2 ≤
            ‖(X.card : ℂ)⁻¹ * ∑ x ∈ X, (starRingEnd ℂ) (zchar N k x)‖ →
          ∀ t₁ ∈ bohrSet N ΩC ωC, ∀ t₂ ∈ bohrSet N ΩC ωC, ‖1 - zchar N k (t₁ - t₂)‖ ≤ δ := by
  classical
  refine ⟨300 + |Real.log Creg|, ?_⟩
  intro N _ Ω X ω δ hΩ hω0 hω1 hreg hX hXB hδ0 hδ1
  have hΩD : (1 : ℝ) ≤ Ω.card := by exact_mod_cast hΩ.card_pos
  have hXc : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hXBc : (X.card : ℝ) ≤ (bohrSet N Ω ω).card := by
    exact_mod_cast Finset.card_le_card hXB
  set B := bohrSet N Ω ω with hB
  set Λ := Real.log (2 * B.card / X.card) with hΛdef
  have hΛ : 0 < Λ := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hXc]; linarith
  set L₀ : ℕ := ⌈100 * Λ⌉₊ with hL₀def
  have hL₀1 : 100 * Λ ≤ L₀ := Nat.le_ceil _
  have hL₀2 : (L₀ : ℝ) < 100 * Λ + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨ℓ, hℓL, k, hk, hd, hmax⟩ :=
    LargeSpectrumBohr.exists_maximal_list N B X hXB hX L₀ (by linarith)
  set ρ : ℝ := (2 : ℝ)⁻¹ ^ (2 * L₀) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρlog : Real.log ρ⁻¹ ≤ 2 * L₀ := by
    rw [hρdef, inv_pow, inv_inv, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    push_cast
    nlinarith [(Nat.cast_nonneg L₀ : (0 : ℝ) ≤ L₀)]
  set ΩC : Finset (ZMod N) := Ω ∪ Finset.univ.image k with hΩCdef
  have hΩCne : ΩC.Nonempty := hΩ.mono Finset.subset_union_left
  have hkmem : ∀ j, k j ∈ ΩC := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  set s : ℝ := ρ * δ / 16 with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : 2 * s < 1 := by nlinarith
  set ω₀ : ℝ := min (1 / (Creg * Ω.card) * s * ω) (min (δ / (4 * (ℓ + 1))) ω) with hω₀def
  have hω₀pos : 0 < ω₀ := by
    refine lt_min (by positivity) (lt_min (by positivity) hω0)
  have hω₀a : ω₀ ≤ 1 / (Creg * Ω.card) * s * ω := min_le_left _ _
  have hω₀b : ω₀ ≤ δ / (4 * (ℓ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hω₀c : ω₀ ≤ ω := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s₁, hs₁, hreg'⟩ := hdil N ΩC hΩCne ω₀ 1 hω₀pos (hω₀c.trans hω1) one_pos le_rfl
  have hs₁lo : 1 / 2 ≤ s₁ := by simpa using hs₁.1
  have hs₁hi : s₁ ≤ 1 := hs₁.2
  have hωCpos : 0 < s₁ * ω₀ := by positivity
  refine ⟨ΩC, s₁ * ω₀, Finset.subset_union_left, hωCpos, ?_, hreg', ?_, ?_, ?_⟩
  · nlinarith
  · have h1 : ΩC.card ≤ Ω.card + ℓ := by
      calc ΩC.card ≤ Ω.card + (Finset.univ.image k).card := Finset.card_union_le _ _
        _ ≤ Ω.card + ℓ := by
          gcongr
          exact (Finset.card_image_le).trans (by simp)
    have h2 : (ΩC.card : ℝ) ≤ Ω.card + ℓ := by exact_mod_cast h1
    have h3 : (ℓ : ℝ) ≤ L₀ := by exact_mod_cast hℓL.le
    nlinarith [abs_nonneg (Real.log Creg)]
  · exact LargeSpectrumBohr.log_width_bound Creg hCreg Ω.card Λ δ ρ ω ω₀ (s₁ * ω₀) L₀ ℓ hΩD hΛ
      hδ0 hδ1 hρ0 hρlog hℓL.le hL₀2.le hω0 hω1 hω₀def (by nlinarith) hωCpos
  · intro kk hkk t₁ h₁ t₂ h₂
    have ht : t₁ - t₂ ∈ bohrSet N ΩC (2 * ω₀) := by
      rw [sub_eq_add_neg]
      have := bohrSet_add_subset N ΩC t₁ h₁ (-t₂) (LargeSpectrumBohr.neg_mem_bohrSet h₂)
      exact BohrRegular.bohrSet_mono ΩC (by nlinarith) this
    have ht' : t₁ - t₂ ∈ bohrSet N Ω (1 / (Creg * Ω.card) * (2 * s) * ω) := by
      have h3 : t₁ - t₂ ∈ bohrSet N Ω (2 * ω₀) := by
        unfold bohrSet at ht ⊢
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ _, fun q hq => ht.2 q (Finset.mem_union_left _ hq)⟩
      refine BohrRegular.bohrSet_mono Ω ?_ h3
      have : 1 / (Creg * Ω.card) * (2 * s) * ω = 2 * (1 / (Creg * Ω.card) * s * ω) := by ring
      rw [this]; linarith
    have hkey := LargeSpectrumBohr.key_bound Creg hCreg N Ω hΩ ω hω0 hω1 hreg hρ0 (2 * s)
      (by positivity) hs1 k hd kk (hmax kk hkk) (t₁ - t₂) ht'
    have hsum : ∑ j, ‖1 - zchar N (k j) (t₁ - t₂)‖ ≤ ℓ * (2 * ω₀) := by
      calc ∑ j, ‖1 - zchar N (k j) (t₁ - t₂)‖ ≤ ∑ _j : Fin ℓ, 2 * ω₀ :=
            Finset.sum_le_sum fun j _ => by
              unfold bohrSet at ht
              exact (Finset.mem_filter.mp ht).2 (k j) (hkmem j)
        _ = ℓ * (2 * ω₀) := by simp
    have hb : (ℓ : ℝ) * (2 * ω₀) ≤ δ / 2 := by
      have h := hω₀b
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
    have hc : 4 * (2 * s) / ρ = δ / 2 := by
      rw [hsdef]; field_simp; ring
    linarith


end MultilinearJumps

end
