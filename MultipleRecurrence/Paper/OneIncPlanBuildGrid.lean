module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildDefs

/-! # Lemma 4.1, Steps 4-5: transitivity of dyadic intervals

If `A` is a dyadic interval of `P` and `J` one of `A`, then `J` is a dyadic interval of `P`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

namespace OneIncPlanBuild

theorem card_Icc_pow (l : ℤ) (t : ℕ) : (Finset.Icc l (l + 2 ^ t - 1)).card = 2 ^ t := by
  rw [Int.card_Icc]
  have : l + 2 ^ t - 1 + 1 - l = ((2 ^ t : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

theorem isDyadicIn_trans {P A J : Finset ℤ} (hA : Paper.IsDyadicIn P A)
    (hJ : Paper.IsDyadicIn A J) : Paper.IsDyadicIn P J := by
  obtain ⟨s0, K0, kA, jA, hP, hkA, hjA, hAeq⟩ := hA
  obtain ⟨s, K, k, j, hAs, hk, hj, hJeq⟩ := hJ
  have hA1 : A = Finset.Icc (s0 + (jA : ℤ) * 2 ^ kA) ((s0 + (jA : ℤ) * 2 ^ kA) + 2 ^ kA - 1) := by
    rw [hAeq]; congr 1; ring
  have hss : s = s0 + (jA : ℤ) * 2 ^ kA := Subdivision.dyadic_root_eq hAs hA1
  have hKk : K = kA := by
    have h1 : (2 : ℕ) ^ K = 2 ^ kA := by
      rw [← card_Icc_pow s K, ← hAs, hA1, card_Icc_pow]
    exact Nat.pow_right_injective (le_refl 2) h1
  subst hKk
  refine ⟨s0, K0, k, jA * 2 ^ (K - k) + j, hP, by omega, ?_, ?_⟩
  · have h2 : 2 ^ (K0 - k) = 2 ^ (K0 - K) * 2 ^ (K - k) := by
      rw [← pow_add]; congr 1; omega
    calc jA * 2 ^ (K - k) + j < jA * 2 ^ (K - k) + 2 ^ (K - k) := by omega
      _ = (jA + 1) * 2 ^ (K - k) := by ring
      _ ≤ 2 ^ (K0 - K) * 2 ^ (K - k) := Nat.mul_le_mul_right _ hjA
      _ = 2 ^ (K0 - k) := h2.symm
  · have e : (2 : ℤ) ^ K = 2 ^ (K - k) * 2 ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [hJeq, hss]
    push_cast
    congr 1 <;> (rw [e]; ring)

theorem mem_grid_trans {P A J : Finset ℤ} (hA : A ∈ dyadicGrid P) (hJ : J ∈ dyadicGrid A) :
    J ∈ dyadicGrid P := by
  obtain ⟨hAP, hAd⟩ := Subdivision.mem_dyadicGrid.1 hA
  obtain ⟨hJA, hJd⟩ := Subdivision.mem_dyadicGrid.1 hJ
  exact Subdivision.mem_dyadicGrid.2 ⟨hJA.trans hAP, isDyadicIn_trans hAd hJd⟩

end OneIncPlanBuild

end MultilinearJumps

end

