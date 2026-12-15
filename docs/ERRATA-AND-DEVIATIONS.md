# Source correspondence

The formal claim is [Theorem 1.1](../sources/Multilinear_Jumps_Standalone.tex#L79-L106). The [statement](../Challenge.lean) combines the jump estimate, almost-everywhere convergence and variation estimate with the positive-slope extension. See [the recorded interpretation](RULINGS.md) and [source hashes](../sources/SHA256SUMS).

| Source | Scope | Reported errata | Encoding conventions |
| --- | --- | ---: | ---: |
| Multiple Recurrence and Almost Sure Convergence | Theorem 1.1 | 0 | 5 |
| Two properties of polynomial nilsequences | Separation used in the proof | 0 | 0 |

Counts describe the recorded comparison for this release. They do not certify the entire manuscripts. The supplement has no separate Comparator target. Upstream library changes are listed in the [port notice](../vendor/openai-math/NOTICE.md).

1. The space lives in an arbitrary Lean universe. The theorem is polymorphic in that universe.
2. A function of the real exponent supplies the variation constants. Only arguments above the threshold occur in the conclusion.
3. Both cases use the same constants. One can combine separate bounds by increasing the upper constants and decreasing the exponent.
4. The sequences have a value at zero. The definitions require positive indices, and convergence ignores any finite initial segment.
5. In the invertible case, the map is a measurable equivalence with measurable inverse. In particular, the statement does not cover a map invertible only modulo null sets in that case. With positive slopes, the second case uses ordinary forward iteration.

## Proof details

The source review identified two points in the manuscript and one in the supplement where readers may want to see the argument in full. These leave the statement of Theorem 1.1 unchanged.

- [Proposition 2.2](../sources/Multilinear_Jumps_Standalone.tex#L153) specifies the length of each surviving entry. [Fate.result](../MultipleRecurrence/Paper/Basic.lean#L115-L118) retains the original entry or assigns the maximal length of the new host.
- [Appendix A](../sources/Multilinear_Jumps_Standalone.tex#L1120) sketches a covering argument. [exists_regular_dilate](../MultipleRecurrence/Analysis/BohrRegular.lean#L295) supplies the argument for a regular Bohr dilate.
- [The supplement](../sources/Nilsequence_Properties.tex#L231) constructs a representative by successive projection. [exists_unique_tau](../MultipleRecurrence/Nilseq/TauExists.lean#L321) establishes existence and uniqueness, and [tau_slow](../MultipleRecurrence/Nilseq/TauQuant.lean#L393) controls slowness.
