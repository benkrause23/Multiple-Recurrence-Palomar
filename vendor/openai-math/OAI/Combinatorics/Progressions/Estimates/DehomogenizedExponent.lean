-- Originally from github.com/openai/math (commit 0a7d702b), Apache License 2.0: see vendor/openai-math/LICENSE.
-- Modified for the multiple-recurrence formalization (ported to Lean/Mathlib v4.35.0 and to the Lean module
-- system); the changes are listed in vendor/openai-math/NOTICE.md.
module

public import Mathlib.Data.Finsupp.Option
public import OAI.Combinatorics.Progressions.Polynomial.AdaptedPolynomialSubstitution
public import OAI.Combinatorics.Progressions.Polynomial.HomogenizingMonomial

@[expose] public section

namespace OAI

section

namespace Erdos3

theorem some_degree_le {K : Type*} [Fintype K] (d : Option K →₀ ℕ) :
    d.some.degree ≤ d.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp only [Finsupp.some_apply]
  omega

theorem dehomogenize_monomial {K R : Type*} [CommRing R]
    (d : Option K →₀ ℕ) (c : R) :
    MvPolynomial.aeval dehomogenizingSubstitution (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d.some c := by
  rw [MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_option_index d _ (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [dehomogenizingSubstitution, one_pow, one_mul, MvPolynomial.algebraMap_eq]
  exact MvPolynomial.monomial_eq.symm

theorem VectorPolynomial.dehomogenize_monomial {K R W : Type*}
    [CommRing R] [AddCommGroup W] [Module R W]
    (d : Option K →₀ ℕ) (w : W) :
    VectorPolynomial.substitute dehomogenizingSubstitution (VectorPolynomial.monomial (R := R) d w) =
      VectorPolynomial.monomial (R := R) d.some w := by
  simp only [VectorPolynomial.monomial, VectorPolynomial.substitute_tmul, Erdos3.dehomogenize_monomial]

end Erdos3

end

end OAI
