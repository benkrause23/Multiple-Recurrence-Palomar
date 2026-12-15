# Vendored code: OpenAI's Lean library for "Quasipolynomial bounds for arithmetic progressions"

This folder contains a modified copy of part of the Lean library published with the preprint
"Quasipolynomial bounds for arithmetic progressions" (OpenAI, 23 September 2026), cited as [AP] in this project.

- **Upstream:** <https://github.com/openai/math>, folder `lean/OAI/Combinatorics/Progressions`,
  commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (12 December 2026).
- **License:** Apache License 2.0, reproduced unchanged in [`LICENSE`](LICENSE). Upstream ships no `NOTICE` file.
- **What is included:** the 2,101 modules that make up the import closure of the cyclic quantitative Gowers inverse
  theorem `OAI.Erdos3.exists_cyclicNativeInverse_positive`
  (`OAI/Combinatorics/Progressions/Estimates/AxisCompression.lean`). Module names, namespaces and declaration names
  are unchanged.

## Changes made by this project

Every file in this folder has been modified. Each carries a comment at its top saying so and pointing here.

1. **Port from Lean v4.34.1 / Mathlib `d13f23b7` to Lean v4.35.0 / Mathlib v4.35.0** (2026-12-14).
   Twenty files were adapted to Mathlib API changes (renamed lemmas and type classes, changed signatures of
   smoothness lemmas, universe handling of measurable spaces on function types). No theorem statement was changed.
   One compatibility file was added: `OAI/Combinatorics/Progressions/Probability/PMFUniformCompat.lean`, defining
   `OAI.uniformOfFintype` through `PMF.ofFintype`. The complete diff against upstream is
   `docs/ap-port/port-diff.patch`. Files changed in this step:
   - `Estimates/BooleanSelectedDerivativeBound.lean`, `Estimates/CanonicalCoefficientCoverLift.lean`,
     `Estimates/CoefficientDeckImageCongruence.lean`, `Estimates/ExtractedInitialState.lean`,
     `Estimates/MixedArrayReference.lean`, `Estimates/MixedBooleanSiteValues.lean`,
     `Estimates/ProductCutoffLipschitz.lean`, `Estimates/ReducedRelativeCoefficientBounds.lean`
   - `Geometry/LieCoordinateSmooth.lean`, `Geometry/RealFastCoefficientCoordinates.lean`
   - `Lattices/UniformResidueSmallPeriod.lean`, `Linear/FiniteKernelRestriction.lean`,
     `Nilpotent/BCHLatticeImageGap.lean`
   - `Polynomial/PolynomialPrimitive.lean`, `Polynomial/PolynomialSmooth.lean`
   - `Probability/CoefficientDeckDensityLawCongruence.lean`,
     `Probability/RestrictedComplexChartDensityComparison.lean`, `Probability/UniformImageLawCongruence.lean`,
     `Probability/UniformSelectedCoefficientProductLaw.lean`
   - `Sampling/CanonicalSamplerTuple.lean`

   (paths relative to `OAI/Combinatorics/Progressions/`).
2. **Conversion to the Lean module system** (2026-12-15), applied mechanically to every file: a `module` header,
   every `import` turned into `public import`, and `@[expose] public section` after the imports. The modification
   comment described above was added at the same time.
3. **Restored imports** (2026-12-15). A non-module file sees every module in the transitive closure of its imports;
   a module sees only what is reachable through `public import`. Where Mathlib imports a module privately, a
   converted file would lose access to declarations it used before. For 241 files, a block of `public import` lines
   (5,123 in all, after the comment `-- Module-system port: the public imports below restore ...`) restores exactly
   the mathematical modules (Mathlib and Batteries, excluding tactic, linter and metaprogramming implementations)
   that the file saw before the conversion. The block was computed by [`tools/restore.py`](tools/restore.py); its
   output is [`tools/restore-report.json`](tools/restore-report.json). The conversion script is
   [`tools/convert.py`](tools/convert.py).
4. **Further repairs required by the module system**: listed below as they are made.

### Further module-system repairs

An exposed public definition may not refer to a `private` declaration of its own file. Two helpers were made public
(the keyword `private` removed; no other change; neither name occurs anywhere else in the upstream library):

- `Lattices/PhysicalSubboxResidueSlice.lean`: `physicalResidueCoordinateEquiv` and `physicalResidueCoordinateEquiv_val`
  (used by the public definition `ofPhysicalResidueEquiv`).
- `Polynomial/RealPolynomialChartSubstitution.lean`: `lieHomOfLinearMap` (used by the public definition
  `realChartSubstituteLie`).

One instance search became slower under the module system and exceeded the default budget:

- `Probability/ScaledArrayLaw.lean`, in `mixedArray_quotient_density`: the instance `SigmaFinite μ` (from
  `IsProbabilityMeasure μ` on a lattice quotient) is now supplied explicitly by the line
  `have : SigmaFinite μ := @IsFiniteMeasure.toSigmaFinite _ _ μ inferInstance` before
  `rw [integral_fintype_prod_eq_prod]`. Proof-only change.

Inline `by` proofs inside an exposed definition become private auxiliary lemmas under the module system; a
downstream module whose kernel check unfolds that definition then fails with "unknown constant
`_private…_proof_N`". Repaired by naming the proof:

- `Geometry/FastCoefficientDerivativeCoordinates.lean`: new public lemma `fastCoefficient_unit_weight_pos`
  (`∀ _ : σ, 0 < (1 : ℕ)`), used in place of the 15 occurrences of `(fun _ => 1) (by simp)` after it (in the
  `variable` block, `fastCoefficientDirectionCoordinates` and the three lemmas that follow). Needed by
  `Estimates/UnnormalizedCommonSymbolFactorization.lean`.

## Kernel replay (2026-12-15)

Every one of the 2,101 converted modules was replayed with `leanchecker` (Lean v4.35.0) against the project's Mathlib:
2,101 OK, 0 failed. Log: `docs/ap-port/kernel-replay-vendored.log`.
