module

public import MultipleRecurrence.Paper.OneIncChainProps

/-! # Lemma 4.1, Step 2: the energy argument

Every visit lowers the energy of the slot it updates; along each root path the energies telescope,
so the total size of all updates of slot `i`, over the whole tree, is at most `C₀² a_i⁻² |P|`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncChain

theorem singleton_mem_grid {P : Finset ℤ} (hP : Paper.IsDyadicRoot P) {y : ℤ} (hy : y ∈ P) :
    ({y} : Finset ℤ) ∈ dyadicGrid P := by
  obtain ⟨s, K, rfl⟩ := hP
  rw [Finset.mem_Icc] at hy
  have h0 : (0 : ℤ) ≤ y - s := by omega
  have h1 : ((y - s).toNat : ℤ) = y - s := Int.toNat_of_nonneg h0
  have h2 : (y - s) < ((2 ^ K : ℕ) : ℤ) := by push_cast; omega
  refine Subdivision.mem_dyadicGrid.2 ⟨by simpa using hy, s, K, 0, (y - s).toNat, rfl,
    Nat.zero_le _, ?_, ?_⟩
  · have : ((y - s).toNat : ℤ) < ((2 ^ K : ℕ) : ℤ) := by rw [h1]; exact h2
    simpa using this
  · rw [h1]
    ext z
    simp only [Finset.mem_singleton, Finset.mem_Icc, pow_zero, mul_one]
    omega

/-- The decrease of the energy of slot `i` at the visit of `J`. -/
theorem Cfg.visit_energy {c : Cfg m} (hs : c.Spec) {J : Finset ℤ} (hJ : J ∈ dyadicGrid c.P)
    (i : Fin m) :
    (cnt (c.V J) i : ℝ) * (c.a i ^ 2 / c.C₀ ^ 2 * J.card) ≤
      ∑ y ∈ J, ((c.v i y - model c.b c.lam (c.Uin J) i y) ^ 2 -
        (c.v i y - model c.b c.lam (c.U J) i y) ^ 2) := by
  by_cases hst : c.stpin J
  · have hV := Cfg.V_stopped J hst
    have hU : c.U J = c.Uin J := by rw [c.U_eq, hV, List.append_nil]
    rw [hV, hU]
    simp [cnt]
  · obtain ⟨hV, ⟨-, -, -, h4⟩, hmod⟩ := c.V_visit hs hJ hst
    rw [Finset.sum_sub_distrib, hmod, hV]
    exact h4 i

/-- Telescoping of the energy at a point along the ancestors of `J`. -/
theorem Cfg.telescope {c : Cfg m} (hs : c.Spec) (i : Fin m) (y : ℤ) {J : Finset ℤ}
    (hJ : J ∈ dyadicGrid c.P) :
    ∑ D ∈ anc c.P J, ((c.v i y - model c.b c.lam (c.Uin D) i y) ^ 2 -
        (c.v i y - model c.b c.lam (c.U D) i y) ^ 2) =
      c.v i y ^ 2 - (c.v i y - model c.b c.lam (c.U J) i y) ^ 2 := by
  refine tree_ind hs.root (fun J => ∑ D ∈ anc c.P J,
      ((c.v i y - model c.b c.lam (c.Uin D) i y) ^ 2 -
        (c.v i y - model c.b c.lam (c.U D) i y) ^ 2) =
      c.v i y ^ 2 - (c.v i y - model c.b c.lam (c.U J) i y) ^ 2) ?_ ?_ J hJ
  · rw [anc_root hs.root, Finset.sum_singleton, c.Uin_root, model_nil]
    simp
  · intro J K hc ih
    rw [anc_cov hs.root hc, Finset.sum_insert hc.not_mem_anc, ih, c.Uin_cov hs.root hc]
    ring

/-- The total size of the updates of slot `i`, over the whole tree. -/
theorem Cfg.size_sum {c : Cfg m} (hs : c.Spec) (hv : ∀ i, ∀ y ∈ c.P, |c.v i y| ≤ 1) (i : Fin m) :
    ∑ D ∈ dyadicGrid c.P, (cnt (c.V D) i : ℝ) * (D.card : ℝ) ≤
      c.C₀ ^ 2 / c.a i ^ 2 * c.P.card := by
  have hai := hs.ha i
  have hC := hs.hC
  have hw : 0 < c.a i ^ 2 / c.C₀ ^ 2 := by positivity
  have h1 : ∑ D ∈ dyadicGrid c.P, (cnt (c.V D) i : ℝ) * (c.a i ^ 2 / c.C₀ ^ 2 * D.card) ≤
      ∑ D ∈ dyadicGrid c.P, ∑ y ∈ D, ((c.v i y - model c.b c.lam (c.Uin D) i y) ^ 2 -
        (c.v i y - model c.b c.lam (c.U D) i y) ^ 2) :=
    Finset.sum_le_sum fun D hD => c.visit_energy hs hD i
  have h2 : ∑ D ∈ dyadicGrid c.P, ∑ y ∈ D, ((c.v i y - model c.b c.lam (c.Uin D) i y) ^ 2 -
        (c.v i y - model c.b c.lam (c.U D) i y) ^ 2) =
      ∑ y ∈ c.P, ∑ D ∈ anc c.P {y}, ((c.v i y - model c.b c.lam (c.Uin D) i y) ^ 2 -
        (c.v i y - model c.b c.lam (c.U D) i y) ^ 2) := by
    refine Finset.sum_comm' fun D y => ?_
    rw [mem_anc, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨hD, hy⟩
      exact ⟨⟨hD, hy⟩, grid_subset hD hy⟩
    · rintro ⟨⟨hD, hy⟩, -⟩
      exact ⟨hD, hy⟩
  have h3 : ∑ y ∈ c.P, ∑ D ∈ anc c.P {y}, ((c.v i y - model c.b c.lam (c.Uin D) i y) ^ 2 -
        (c.v i y - model c.b c.lam (c.U D) i y) ^ 2) ≤ ∑ y ∈ c.P, (1 : ℝ) := by
    refine Finset.sum_le_sum fun y hy => ?_
    rw [c.telescope hs i y (singleton_mem_grid hs.root hy)]
    have := hv i y hy
    have h4 : c.v i y ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (c.v i y)]
    nlinarith [sq_nonneg (c.v i y - model c.b c.lam (c.U {y}) i y)]
  have h4 : ∑ D ∈ dyadicGrid c.P, (cnt (c.V D) i : ℝ) * (c.a i ^ 2 / c.C₀ ^ 2 * D.card) =
      c.a i ^ 2 / c.C₀ ^ 2 * ∑ D ∈ dyadicGrid c.P, (cnt (c.V D) i : ℝ) * (D.card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => by ring
  rw [h4, h2] at h1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h5 := h1.trans h3
  have h7 : c.C₀ ^ 2 / c.a i ^ 2 * (c.a i ^ 2 / c.C₀ ^ 2) = 1 := by field_simp
  calc ∑ D ∈ dyadicGrid c.P, (cnt (c.V D) i : ℝ) * (D.card : ℝ)
      = c.C₀ ^ 2 / c.a i ^ 2 * (c.a i ^ 2 / c.C₀ ^ 2 *
          ∑ D ∈ dyadicGrid c.P, (cnt (c.V D) i : ℝ) * (D.card : ℝ)) := by
        rw [← mul_assoc, h7, one_mul]
    _ ≤ c.C₀ ^ 2 / c.a i ^ 2 * c.P.card :=
        mul_le_mul_of_nonneg_left h5 (by positivity)

end OneIncChain

end MultilinearJumps

end
