module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MultipleRecurrence.Paper.OneIncreaseDefs
public import MultipleRecurrence.Tests.Basic

/-! # Lemma 4.1, Step 3: building `TestSums` from the approximations of the updates
Given for each update a finite family of coefficients and positive tests, the sum over the updates
of a slot (with multiplicity), each multiplied by its step size, is a `TestSums`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

lemma sum_get {α : Type*} (l : List α) (f : α → ℝ) :
    ∑ k : Fin l.length, f (l.get k) = (l.map f).sum := by
  have := Fin.sum_univ_getElem (l.map f)
  simp

/-- The test sums `∑_{U ∈ L i} lam i ∑_ν cf U ν ψ U ν`. -/
noncomputable def mkTS {q : ℝ} (lam : Fin m → ℝ) (L : Fin m → List (Update m))
    (Kf : Update m → ℕ) (cf : (U : Update m) → Fin (Kf U) → ℝ)
    (ψ : (U : Update m) → Fin (Kf U) → ℤ → ℝ)
    (hψ : ∀ i, ∀ U ∈ L i, ∀ ν, ψ U ν ∈ Nils (m - 1) q)
    (hcard : ∀ i, ((L i).map fun U => (Kf U : ℝ)).sum ≤ Real.exp q)
    (hcoef : ∀ i, ((L i).map fun U => |lam i| * ∑ ν, |cf U ν|).sum ≤ Real.exp q) :
    TestSums m q where
  Ω i := Σ k : Fin (L i).length, Fin (Kf ((L i).get k))
  fin i := inferInstance
  coef i x := lam i * cf ((L i).get x.1) x.2
  ψ i x := ψ ((L i).get x.1) x.2
  ψ_mem i x := hψ i _ (List.get_mem _ _) _
  card_le i := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    push_cast
    rw [sum_get (L i) (fun U => (Kf U : ℝ))]
    exact hcard i
  coef_sum i := by
    simp only [Fintype.sum_sigma, abs_mul]
    have : ∀ k : Fin (L i).length, ∑ ν : Fin (Kf ((L i).get k)),
        |lam i| * |cf ((L i).get k) ν| = |lam i| * ∑ ν, |cf ((L i).get k) ν| := fun k => by
      rw [Finset.mul_sum]
    simp only [this]
    rw [sum_get (L i) (fun U => |lam i| * ∑ ν, |cf U ν|)]
    exact hcoef i

theorem mkTS_W {q : ℝ} (lam : Fin m → ℝ) (L : Fin m → List (Update m))
    (Kf : Update m → ℕ) (cf : (U : Update m) → Fin (Kf U) → ℝ)
    (ψ : (U : Update m) → Fin (Kf U) → ℤ → ℝ) (hψ hcard hcoef) (i : Fin m) (y : ℤ) :
    (mkTS (q := q) lam L Kf cf ψ hψ hcard hcoef).W i y =
      ((L i).map fun U => lam i * ∑ ν, cf U ν * ψ U ν y).sum := by
  unfold TestSums.W mkTS
  simp only [Fintype.sum_sigma]
  have : ∀ k : Fin (L i).length, ∑ ν : Fin (Kf ((L i).get k)),
      lam i * cf ((L i).get k) ν * ψ ((L i).get k) ν y =
        lam i * ∑ ν, cf ((L i).get k) ν * ψ ((L i).get k) ν y := fun k => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  simp only [this]
  exact sum_get (L i) (fun U => lam i * ∑ ν, cf U ν * ψ U ν y)

theorem mkTS_H {q : ℝ} (lam : Fin m → ℝ) (L : Fin m → List (Update m))
    (Kf : Update m → ℕ) (cf : (U : Update m) → Fin (Kf U) → ℝ)
    (ψ : (U : Update m) → Fin (Kf U) → ℤ → ℝ) (hψ hcard hcoef) (i : Fin m) (y : ℤ) :
    (mkTS (q := q) lam L Kf cf ψ hψ hcard hcoef).H i y =
      ((L i).map fun U => |lam i| * ∑ ν, |cf U ν| * ψ U ν y).sum := by
  unfold TestSums.H mkTS
  simp only [Fintype.sum_sigma, abs_mul]
  have : ∀ k : Fin (L i).length, ∑ ν : Fin (Kf ((L i).get k)),
      |lam i| * |cf ((L i).get k) ν| * ψ ((L i).get k) ν y =
        |lam i| * ∑ ν, |cf ((L i).get k) ν| * ψ ((L i).get k) ν y := fun k => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  simp only [this]
  exact sum_get (L i) (fun U => |lam i| * ∑ ν, |cf U ν| * ψ U ν y)

/-- Test sums at a larger parameter. -/
noncomputable def tsMono {q q' : ℝ} (T : TestSums m q) (h : q ≤ q') : TestSums m q' where
  Ω := T.Ω
  fin := T.fin
  coef := T.coef
  ψ := T.ψ
  ψ_mem i u := Nils.mono (T.ψ_mem i u) le_rfl h
  card_le i := (T.card_le i).trans (Real.exp_le_exp.2 h)
  coef_sum i := (T.coef_sum i).trans (Real.exp_le_exp.2 h)

theorem tsMono_W {q q' : ℝ} (T : TestSums m q) (h : q ≤ q') (i : Fin m) (y : ℤ) :
    (tsMono T h).W i y = T.W i y := rfl

theorem tsMono_H {q q' : ℝ} (T : TestSums m q) (h : q ≤ q') (i : Fin m) (y : ℤ) :
    (tsMono T h).H i y = T.H i y := rfl

/-- The pointwise majorant: `|W| ≤ H`, since the tests are nonnegative. -/
theorem abs_W_le_H {q : ℝ} (T : TestSums m q) (i : Fin m) (y : ℤ) :
    |T.W i y| ≤ T.H i y := by
  unfold TestSums.W TestSums.H
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [abs_mul, abs_of_nonneg (Nils.mem_Icc (T.ψ_mem i u) y).1]

end OneIncModel

end MultilinearJumps

end
