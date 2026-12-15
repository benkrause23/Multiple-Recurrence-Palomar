module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Paper.OneIncreaseDefs

/-! # Lemma 4.1: the successive choice of `ρ_i`
(C5) The numbers `ρ_i = Y^{-e_i}` are chosen successively, each exponent `e_i` dominating the
previous ones. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncNum

/-- The accumulated exponent `∑_{j<i} (e_j + 1)` of the successive choice. -/
private def rhoS (Cadj K : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => rhoS Cadj K i + (K + Cadj * rhoS Cadj K i) + 1

/-- The exponent of `ρ_i⁻¹`. -/
private def rhoE (Cadj K i : ℕ) : ℕ := K + Cadj * rhoS Cadj K i

private lemma rhoS_mono (Cadj K : ℕ) : Monotone (rhoS Cadj K) :=
  monotone_nat_of_le_succ fun i => by simp only [rhoS]; omega

private lemma rhoE_mono (Cadj K : ℕ) : Monotone (rhoE Cadj K) := fun i j h => by
  unfold rhoE; have := rhoS_mono Cadj K h; nlinarith

private lemma rhoS_eq (Cadj K i : ℕ) :
    rhoS Cadj K i = ∑ j ∈ Finset.range i, (rhoE Cadj K j + 1) := by
  induction i with
  | zero => simp [rhoS]
  | succ i ih => rw [Finset.sum_range_succ, ← ih]; simp only [rhoS, rhoE]; omega

private lemma sum_fin_lt {m i : ℕ} (hi : i < m) (f : ℕ → ℕ) :
    ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (· < (⟨i, hi⟩ : Fin m)), f j =
      ∑ j ∈ Finset.range i, f j := by
  refine Finset.sum_nbij (fun j => (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    simpa [Fin.lt_def] using hj
  · intro a _ b _ h; exact Fin.ext h
  · intro k hk
    have hk' : k < i := Finset.mem_range.1 hk
    exact ⟨⟨k, by omega⟩, by simp [Fin.lt_def, hk'], rfl⟩
  · intro _ _; rfl

end OneIncNum

open OneIncNum in
/-- (C5) choice of `ρ_i`, successively. -/
theorem choose_rho (hm : 1 ≤ m) (Cadj D₀ D₁ D₂ : ℕ) :
    ∃ D : ℕ, ∀ (Y a₀ Cst : ℝ) (B : Fin m → ℝ), 2 ≤ Y → 0 < a₀ → a₀⁻¹ ≤ Y ^ D₂ → 1 ≤ Cst →
      Cst ≤ Y ^ D₀ → (∀ j, 1 ≤ B j ∧ B j ≤ Y ^ D₁) →
    ∃ ρ : Fin m → ℝ, (∀ i, 0 < ρ i ∧ ρ i < 1 ∧ (ρ i)⁻¹ ≤ Y ^ D) ∧
      ∀ i, Cst * ρ i * (∏ j ∈ Finset.univ.filter (· < i), (2 + (ρ j)⁻¹) ^ Cadj) *
        ∏ j ∈ Finset.univ.filter (i < ·), B j ≤ a₀ / m := by
  set K : ℕ := D₀ + D₁ * m + D₂ + m with hK
  refine ⟨rhoE Cadj K m, fun Y a₀ Cst B hY ha₀ haY hC hCY hB => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hKm : m ≤ K := by omega
  have hE1 : ∀ j, 1 ≤ rhoE Cadj K j := fun j => by unfold rhoE; omega
  refine ⟨fun i => ((Y ^ rhoE Cadj K i)⁻¹), fun i => ⟨by positivity, ?_, ?_⟩, fun i => ?_⟩
  · rw [inv_lt_one₀ (by positivity)]
    exact one_lt_pow₀ (by linarith) (by have := hE1 i; omega)
  · rw [inv_inv]
    exact pow_le_pow_right₀ hY1 (rhoE_mono Cadj K (by have := i.2; omega))
  · obtain ⟨i, hi⟩ := i
    simp only [inv_inv]
    -- the prefix product
    have hpre : ∏ j ∈ (Finset.univ : Finset (Fin m)).filter (· < (⟨i, hi⟩ : Fin m)),
        (2 + Y ^ rhoE Cadj K j) ^ Cadj ≤ Y ^ (Cadj * rhoS Cadj K i) := by
      calc _ ≤ ∏ j ∈ (Finset.univ : Finset (Fin m)).filter (· < (⟨i, hi⟩ : Fin m)),
            Y ^ (Cadj * (rhoE Cadj K j + 1)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => ?_)
            rw [pow_mul']
            refine pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2 + Y ^ rhoE Cadj K j) ?_ _
            have h1 : (2 : ℝ) ≤ Y ^ rhoE Cadj K j :=
              hY.trans (by simpa using pow_le_pow_right₀ hY1 (hE1 j))
            rw [pow_succ]; nlinarith
        _ = Y ^ (Cadj * rhoS Cadj K i) := by
            rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, rhoS_eq,
              ← sum_fin_lt hi (fun j => rhoE Cadj K j + 1)]
    have hpost : ∏ j ∈ (Finset.univ : Finset (Fin m)).filter (⟨i, hi⟩ < ·), B j ≤
        Y ^ (D₁ * m) := by
      calc _ ≤ ∏ j ∈ (Finset.univ : Finset (Fin m)).filter (⟨i, hi⟩ < ·), Y ^ D₁ :=
            Finset.prod_le_prod₀ (fun j _ => by linarith [(hB j).1]) (fun j _ => (hB j).2)
        _ = (Y ^ D₁) ^ ((Finset.univ : Finset (Fin m)).filter (⟨i, hi⟩ < ·)).card := by
            simp
        _ ≤ (Y ^ D₁) ^ m := by
            refine pow_le_pow_right₀ (one_le_pow₀ hY1) ?_
            calc _ ≤ (Finset.univ : Finset (Fin m)).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ = m := by simp
        _ = _ := by rw [← pow_mul]
    have hprenn : (0 : ℝ) ≤ ∏ j ∈ (Finset.univ : Finset (Fin m)).filter (· < (⟨i, hi⟩ : Fin m)),
        (2 + Y ^ rhoE Cadj K j) ^ Cadj := Finset.prod_nonneg fun _ _ => by positivity
    have hpostnn : (0 : ℝ) ≤ ∏ j ∈ (Finset.univ : Finset (Fin m)).filter (⟨i, hi⟩ < ·), B j :=
      Finset.prod_nonneg fun j _ => by linarith [(hB j).1]
    have hmY : (m : ℝ) ≤ Y ^ m := by
      have h1 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
      exact h1.le.trans (pow_le_pow_left₀ (by norm_num) hY m)
    have hexp : D₀ + Cadj * rhoS Cadj K i + D₁ * m + (D₂ + m) = rhoE Cadj K i := by
      unfold rhoE; omega
    have hmain : Cst * (Y ^ rhoE Cadj K i)⁻¹ *
        (∏ j ∈ (Finset.univ : Finset (Fin m)).filter (· < (⟨i, hi⟩ : Fin m)),
          (2 + Y ^ rhoE Cadj K j) ^ Cadj) *
        ∏ j ∈ (Finset.univ : Finset (Fin m)).filter (⟨i, hi⟩ < ·), B j ≤
        (Y ^ (D₂ + m))⁻¹ := by
      have hP : 0 < Y ^ rhoE Cadj K i := by positivity
      calc _ ≤ Y ^ D₀ * (Y ^ rhoE Cadj K i)⁻¹ * Y ^ (Cadj * rhoS Cadj K i) * Y ^ (D₁ * m) := by
            gcongr
        _ = (Y ^ (D₂ + m))⁻¹ := by
            have : Y ^ D₀ * Y ^ (Cadj * rhoS Cadj K i) * Y ^ (D₁ * m) * Y ^ (D₂ + m) =
                Y ^ rhoE Cadj K i := by
              rw [← pow_add, ← pow_add, ← pow_add, hexp]
            field_simp
            linarith
    refine hmain.trans ?_
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [le_div_iff₀ hmpos]
    have h1 : (Y ^ D₂)⁻¹ ≤ a₀ := by
      rw [inv_le_comm₀ (by positivity) ha₀]; exact haY
    calc (Y ^ (D₂ + m))⁻¹ * m ≤ (Y ^ (D₂ + m))⁻¹ * Y ^ m := by gcongr
      _ = (Y ^ D₂)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ a₀ := h1

end MultilinearJumps

end
