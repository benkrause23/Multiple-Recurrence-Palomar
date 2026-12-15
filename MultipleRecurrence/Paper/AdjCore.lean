module

public import MultipleRecurrence.Paper.AdjCycle
public import MultipleRecurrence.Paper.AdjNorm

/-! # Assembling the approximants of the groups (Proposition `adj`)
Given the cyclic approximations of the dual functions of all groups, produce the single family
of tests approximating the signed adjoint on the interval. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace AdjProof

variable {k : ℕ}

lemma sum_family {T : Finset (ℕ × ℕ × ℕ)} {K : ℕ × ℕ × ℕ → ℕ}
    (e : (Σ γ : T, Fin (K γ)) ≃ Fin (Fintype.card (Σ γ : T, Fin (K γ))))
    (f : (γ : ℕ × ℕ × ℕ) → Fin (K γ) → ℝ) :
    ∑ ν : Fin (Fintype.card (Σ γ : T, Fin (K γ))), f (e.symm ν).1.1 (e.symm ν).2 =
      ∑ γ ∈ T, ∑ ν : Fin (K γ), f γ ν := by
  rw [Equiv.sum_comp e.symm (fun x : (Σ γ : T, Fin (K γ)) => f x.1.1 x.2), Fintype.sum_sigma]
  exact Finset.sum_coe_sort T (fun γ => ∑ ν : Fin (K γ), f γ ν)

lemma card_family (T : Finset (ℕ × ℕ × ℕ)) (K : ℕ × ℕ × ℕ → ℕ) :
    Fintype.card (Σ γ : T, Fin (K γ)) = ∑ γ ∈ T, K γ := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort T K

lemma val_embD {n : ℕ} [NeZero n] {lo hi : ℤ} (hn : hi - lo + 1 < n) {y : ℤ}
    (hy : y ∈ Finset.Icc lo hi) : (((embD n lo y).val : ℕ) : ℤ) = y - lo := by
  have := Finset.mem_Icc.mp hy
  have h := EmbedCycle.val_emb (lo := lo) (hi := hi) n hn this.1 this.2
  unfold embD
  rw [h]
  omega


/-- The conclusion of Lemma `cyclicapprox` for the dual function of one group. -/
def CycOut (n : ℕ) [NeZero n] (k : ℕ) (w r : ℝ) (Kmax Cmax Pmax Rmax ρ' : ℝ)
    (D : ZMod n → ℝ) : Prop :=
  ∃ (K : ℕ) (cf : Fin K → ℝ) (ψ : Fin K → ℤ → ℝ),
    (K : ℝ) ≤ Kmax ∧ (∀ ν, ψ ν ∈ Nils k Pmax) ∧ ∑ ν, |cf ν| ≤ Cmax ∧
    avgNorm Finset.univ w (fun y : ZMod n => D y - ∑ ν, cf ν * ψ ν (y.val : ℤ)) ≤ ρ' ∧
    avgNorm Finset.univ r (fun y : ZMod n => ∑ ν, |cf ν| * ψ ν (y.val : ℤ)) ≤ Rmax

theorem adj_core (hk : 1 ≤ k) {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)} {C₀ : ℝ}
    {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} {n : ℕ} [Fact n.Prime]
    (S : Setup b i C₀ lo hi E N n)
    (χ : ℤ → ℝ) (hχ : ∀ x ∈ E, |χ x| ≤ 1) (u : Fin (k + 1) → ℤ → ℝ)
    (hu : ∀ j, j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1)
    {w r ρ ρ' : ℝ} (hw1 : 1 < w) (hw2 : w < 2) (hr : 2 ≤ r) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC₀ : 1 ≤ C₀) {M0 : ℕ} (hM0 : 0 < M0)
    (hM : 64 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ M0)
    (hH : 16 * C₀ ^ 2 * (ρ⁻¹) ^ 2 ≤ ((hi - lo + 1 : ℤ) : ℝ))
    (hn2 : (n : ℝ) ≤ 2 * ((hi - lo + 1 : ℤ) : ℝ))
    (T : Finset (ℕ × ℕ × ℕ)) (hT : ∀ x ∈ E, grpOf (b i) lo (hi - lo + 1) M0 x (N x) ∈ T)
    (hTρ : 4 * C₀ * T.card * ρ' ≤ ρ)
    {Kmax Cmax Pmax Rmax P : ℝ} {C₃ : ℕ}
    (hC₃ : ∀ (s : ℕ) (p : ℝ), 2 ≤ p → ∀ F : Fin 3 → ℤ → ℝ, (∀ j, F j ∈ Nils s p) →
      (fun y => ∏ j, F j y) ∈ Nils s ((2 + p) ^ C₃))
    (hP2 : 2 ≤ P) (hPm : Pmax ≤ P)
    (hPc : 2 + ((1 : ℕ) : ℝ) + Real.log (2 + ((b i).natAbs : ℝ)) ≤ P)
    (hPr : 2 + ((1 : ℕ) : ℝ) + Real.log (2 + 4 * (M0 : ℝ)) ≤ P)
    (hcyc : ∀ γ ∈ T, CycOut n k w r Kmax Cmax Pmax Rmax ρ'
      (cycG n b i C₀ lo hi E N M0 χ u γ)) :
    ∃ (K : ℕ) (cf : Fin K → ℝ) (ψ : Fin K → ℤ → ℝ),
      (K : ℝ) ≤ T.card * Kmax ∧ (∀ ν, ψ ν ∈ Nils k ((2 + P) ^ C₃)) ∧
      ∑ ν, |cf ν| ≤ C₀ * T.card * Cmax ∧
      avgNorm (Finset.Icc lo hi) w (fun y =>
        signedAdjoint b i (Finset.Icc lo hi) E N χ u y - ∑ ν, cf ν * ψ ν y) ≤ ρ ∧
      avgNorm (Finset.Icc lo hi) r (fun y => ∑ ν, |cf ν| * ψ ν y) ≤ 2 * C₀ * T.card * Rmax := by
  classical
  obtain ⟨x0, hx0⟩ := S.hE
  have hx0I := Finset.mem_Icc.mp (S.hEI hx0)
  have hHpos : (0 : ℤ) < hi - lo + 1 := by omega
  have hHr : (0 : ℝ) < ((hi - lo + 1 : ℤ) : ℝ) := by exact_mod_cast hHpos
  have hcardI : ((Finset.Icc lo hi).card : ℝ) = ((hi - lo + 1 : ℤ) : ℝ) := by
    rw [Int.card_Icc]
    have : (((hi + 1 - lo).toNat : ℕ) : ℤ) = hi - lo + 1 := by omega
    have h2 : ((((hi + 1 - lo).toNat : ℕ) : ℤ) : ℝ) = ((hi - lo + 1 : ℤ) : ℝ) := by
      rw [this]
    rw [← h2]; norm_cast
  have hnI : (n : ℝ) ≤ 2 * (Finset.Icc lo hi).card := by rw [hcardI]; exact hn2
  choose! K cf ψ hK hψ hcf hwn hrn using hcyc
  let ι := Σ γ : T, Fin (K γ)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let H : ℤ := hi - lo + 1
  have hI : ∀ y ∈ Finset.Icc lo hi, lo ≤ y ∧ y ≤ hi := fun y hy => Finset.mem_Icc.mp hy
  refine ⟨Fintype.card ι, fun ν => C₀ * cf (e.symm ν).1.1 (e.symm ν).2,
    fun ν y => ψ (e.symm ν).1.1 (e.symm ν).2 (y - lo) *
      grpTest (b i) lo (hi - lo + 1) M0 (e.symm ν).1.1 y, ?_, ?_, ?_, ?_, ?_⟩
  · -- number of terms
    rw [card_family T K]
    push_cast
    calc ∑ γ ∈ T, (K γ : ℝ) ≤ ∑ γ ∈ T, Kmax := Finset.sum_le_sum fun γ hγ => hK γ hγ
      _ = T.card * Kmax := by simp
  · -- tests
    intro ν
    have hγ : (e.symm ν).1.1 ∈ T := (e.symm ν).1.2
    set γ := (e.symm ν).1.1 with hγdef
    have hB : 0 < (b i).natAbs := Int.natAbs_pos.2 (S.hb0 i)
    have h1 : (fun y => ψ γ (e.symm ν).2 (y - lo)) ∈ Nils k Pmax := by
      have := Nils.translate (hψ γ hγ (e.symm ν).2) (-lo)
      simpa only [sub_eq_add_neg] using this
    have h2 : congT (b i).natAbs γ.1 ∈ Nils k P := by
      refine Nils.mono (congT_mem_Nils hB γ.1) hk ?_
      exact hPc
    have h3 : rampT lo (hi - lo + 1) M0 γ.2.1 γ.2.2 ∈ Nils k P := by
      refine Nils.mono (rampT_mem_Nils lo (hi - lo + 1) hM0 γ.2.1 γ.2.2) hk ?_
      exact hPr
    have h4 := hC₃ k P hP2 ![fun y => ψ γ (e.symm ν).2 (y - lo), congT (b i).natAbs γ.1,
      rampT lo (hi - lo + 1) M0 γ.2.1 γ.2.2] (by
        intro j
        fin_cases j
        · exact Nils.mono h1 le_rfl hPm
        · exact h2
        · exact h3)
    convert h4 using 1
    funext y
    simp [Fin.prod_univ_three, grpTest, mul_assoc]
    rfl
  · -- coefficients
    have h : ∀ ν : Fin (Fintype.card ι), |C₀ * cf (e.symm ν).1.1 (e.symm ν).2| =
        C₀ * |cf (e.symm ν).1.1 (e.symm ν).2| := fun ν => by
      rw [abs_mul, abs_of_pos (by linarith)]
    simp only [h]
    rw [← Finset.mul_sum, sum_family e (fun γ ν => |cf γ ν|)]
    have : ∑ γ ∈ T, ∑ ν : Fin (K γ), |cf γ ν| ≤ T.card * Cmax := by
      calc _ ≤ ∑ γ ∈ T, Cmax := Finset.sum_le_sum fun γ hγ => hcf γ hγ
        _ = T.card * Cmax := by simp
    calc C₀ * _ ≤ C₀ * (T.card * Cmax) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = C₀ * T.card * Cmax := by ring
  · -- the L^w bound
    have hinj : Set.InjOn (embD n lo) (Finset.Icc lo hi : Set ℤ) := by
      intro x hx y hy hxy
      have h1 := val_embD S.hn (Finset.mem_coe.mp hx)
      have h2 := val_embD S.hn (Finset.mem_coe.mp hy)
      rw [hxy] at h1
      omega
    have hsumψ : ∀ y ∈ Finset.Icc lo hi,
        ∑ ν : Fin (Fintype.card ι), (C₀ * cf (e.symm ν).1.1 (e.symm ν).2) *
          (ψ (e.symm ν).1.1 (e.symm ν).2 (y - lo) *
            grpTest (b i) lo (hi - lo + 1) M0 (e.symm ν).1.1 y) =
        ∑ γ ∈ T, grpTest (b i) lo (hi - lo + 1) M0 γ y *
          (C₀ * ∑ ν : Fin (K γ), cf γ ν * ψ γ ν ((embD n lo y).val : ℤ)) := by
      intro y hy
      rw [sum_family e (fun γ ν => (C₀ * cf γ ν) *
        (ψ γ ν (y - lo) * grpTest (b i) lo (hi - lo + 1) M0 γ y))]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [val_embD S.hn hy]
      ring
    have key : ∀ y ∈ Finset.Icc lo hi,
        signedAdjoint b i (Finset.Icc lo hi) E N χ u y -
          ∑ ν : Fin (Fintype.card ι), (C₀ * cf (e.symm ν).1.1 (e.symm ν).2) *
            (ψ (e.symm ν).1.1 (e.symm ν).2 (y - lo) *
              grpTest (b i) lo (hi - lo + 1) M0 (e.symm ν).1.1 y) =
        adjErr n b i C₀ lo hi E N M0 χ u T y + ∑ γ ∈ T,
          grpTest (b i) lo (hi - lo + 1) M0 γ y *
            (C₀ * (cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y) -
              ∑ ν : Fin (K γ), cf γ ν * ψ γ ν ((embD n lo y).val : ℤ))) := by
      intro y hy
      rw [hsumψ y hy]
      unfold adjErr
      have : ∑ γ ∈ T, grpTest (b i) lo (hi - lo + 1) M0 γ y *
          (C₀ * (cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y) -
            ∑ ν : Fin (K γ), cf γ ν * ψ γ ν ((embD n lo y).val : ℤ))) =
          ∑ γ ∈ T, grpTest (b i) lo (hi - lo + 1) M0 γ y *
            (C₀ * cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y)) -
          ∑ γ ∈ T, grpTest (b i) lo (hi - lo + 1) M0 γ y *
            (C₀ * ∑ ν : Fin (K γ), cf γ ν * ψ γ ν ((embD n lo y).val : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun γ _ => ?_
        ring
      rw [this]; ring
    rw [avgNorm_congr' _ _ key]
    obtain ⟨hpt, hsum1⟩ := adjErr_bounds S χ hχ u hu hM0 T hT
    have hA : avgNorm (Finset.Icc lo hi) w (adjErr n b i C₀ lo hi E N M0 χ u T) ≤ ρ / 2 :=
      avgNorm_le_of_l1 _ _ hw1 hw2 hC₀ hρ hρ1 hM0 hcardI hHr hpt hsum1 hM hH
    refine (Elementary.avgNorm_add_le _ hw1.le _ _).trans ?_
    have hB : avgNorm (Finset.Icc lo hi) w (fun y => ∑ γ ∈ T,
        grpTest (b i) lo (hi - lo + 1) M0 γ y *
          (C₀ * (cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y) -
            ∑ ν : Fin (K γ), cf γ ν * ψ γ ν ((embD n lo y).val : ℤ)))) ≤ ρ / 2 := by
      refine (avgNorm_sum_le _ hw1.le T _).trans ?_
      have hterm : ∀ γ ∈ T, avgNorm (Finset.Icc lo hi) w (fun y =>
          grpTest (b i) lo (hi - lo + 1) M0 γ y *
            (C₀ * (cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y) -
              ∑ ν : Fin (K γ), cf γ ν * ψ γ ν ((embD n lo y).val : ℤ)))) ≤ C₀ * (2 * ρ') := by
        intro γ hγ
        have h1 := avgNorm_mono' (Finset.Icc lo hi) (by linarith : 0 < w)
          (f := fun y => grpTest (b i) lo (hi - lo + 1) M0 γ y *
            (C₀ * (cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y) -
              ∑ ν : Fin (K γ), cf γ ν * ψ γ ν ((embD n lo y).val : ℤ))))
          (g := fun y => C₀ * (cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y) -
              ∑ ν : Fin (K γ), cf γ ν * ψ γ ν ((embD n lo y).val : ℤ))) (by
            intro y _
            rw [abs_mul]
            have := grpTest_mem (b i) lo (hi - lo + 1) M0 γ y
            rw [abs_of_nonneg this.1]
            calc _ ≤ 1 * |C₀ * (cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y) -
                ∑ ν : Fin (K γ), cf γ ν * ψ γ ν ((embD n lo y).val : ℤ))| :=
                  mul_le_mul_of_nonneg_right this.2 (abs_nonneg _)
              _ = _ := one_mul _)
        refine h1.trans ?_
        rw [Elementary.avgNorm_smul _ (by linarith : 0 < w), abs_of_pos (by linarith : 0 < C₀)]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine (avgNorm_comp_le (Finset.Icc lo hi) (embD n lo) hinj hnI hw1.le
          (fun z => cycG n b i C₀ lo hi E N M0 χ u γ z -
            ∑ ν : Fin (K γ), cf γ ν * ψ γ ν (z.val : ℤ))).trans ?_
        have := hwn γ hγ
        linarith
      calc _ ≤ ∑ γ ∈ T, C₀ * (2 * ρ') := Finset.sum_le_sum hterm
        _ = T.card * (C₀ * (2 * ρ')) := by simp
        _ ≤ ρ / 2 := by nlinarith
    linarith
  · -- the majorant
    have hinj : Set.InjOn (embD n lo) (Finset.Icc lo hi : Set ℤ) := by
      intro x hx y hy hxy
      have h1 := val_embD S.hn (Finset.mem_coe.mp hx)
      have h2 := val_embD S.hn (Finset.mem_coe.mp hy)
      rw [hxy] at h1
      omega
    have habs : ∀ ν : Fin (Fintype.card ι), |C₀ * cf (e.symm ν).1.1 (e.symm ν).2| =
        C₀ * |cf (e.symm ν).1.1 (e.symm ν).2| := fun ν => by
      rw [abs_mul, abs_of_pos (by linarith)]
    have key : ∀ y ∈ Finset.Icc lo hi,
        ∑ ν : Fin (Fintype.card ι), |C₀ * cf (e.symm ν).1.1 (e.symm ν).2| *
          (ψ (e.symm ν).1.1 (e.symm ν).2 (y - lo) *
            grpTest (b i) lo (hi - lo + 1) M0 (e.symm ν).1.1 y) =
        ∑ γ ∈ T, C₀ * (grpTest (b i) lo (hi - lo + 1) M0 γ y *
          ∑ ν : Fin (K γ), |cf γ ν| * ψ γ ν ((embD n lo y).val : ℤ)) := by
      intro y hy
      simp only [habs]
      rw [sum_family e (fun γ ν => (C₀ * |cf γ ν|) *
        (ψ γ ν (y - lo) * grpTest (b i) lo (hi - lo + 1) M0 γ y))]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [val_embD S.hn hy]
      ring
    rw [avgNorm_congr' _ _ key]
    refine (avgNorm_sum_le _ (by linarith) T _).trans ?_
    have hterm : ∀ γ ∈ T, avgNorm (Finset.Icc lo hi) r (fun y =>
        C₀ * (grpTest (b i) lo (hi - lo + 1) M0 γ y *
          ∑ ν : Fin (K γ), |cf γ ν| * ψ γ ν ((embD n lo y).val : ℤ))) ≤ C₀ * (2 * Rmax) := by
      intro γ hγ
      rw [Elementary.avgNorm_smul _ (by linarith : 0 < r), abs_of_pos (by linarith : 0 < C₀)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h1 := avgNorm_mono' (Finset.Icc lo hi) (by linarith : 0 < r)
        (f := fun y => grpTest (b i) lo (hi - lo + 1) M0 γ y *
          ∑ ν : Fin (K γ), |cf γ ν| * ψ γ ν ((embD n lo y).val : ℤ))
        (g := fun y => ∑ ν : Fin (K γ), |cf γ ν| * ψ γ ν ((embD n lo y).val : ℤ)) (by
          intro y _
          rw [abs_mul]
          have := grpTest_mem (b i) lo (hi - lo + 1) M0 γ y
          rw [abs_of_nonneg this.1]
          calc _ ≤ 1 * |∑ ν : Fin (K γ), |cf γ ν| * ψ γ ν ((embD n lo y).val : ℤ)| :=
                mul_le_mul_of_nonneg_right this.2 (abs_nonneg _)
            _ = _ := one_mul _)
      refine h1.trans ?_
      refine (avgNorm_comp_le (Finset.Icc lo hi) (embD n lo) hinj hnI (by linarith)
        (fun z => ∑ ν : Fin (K γ), |cf γ ν| * ψ γ ν (z.val : ℤ))).trans ?_
      have := hrn γ hγ
      linarith
    calc _ ≤ ∑ γ ∈ T, C₀ * (2 * Rmax) := Finset.sum_le_sum hterm
      _ = 2 * C₀ * T.card * Rmax := by simp; ring

end AdjProof

end MultilinearJumps

end
