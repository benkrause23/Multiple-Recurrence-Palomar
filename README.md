# Multiple Recurrence and Almost Sure Convergence

**Abstract.** We establish pointwise convergence of multiple ergodic averages in analogy with the norm convergence results of Host-Kra and Ziegler.

A Lean 4 + Mathlib formalization of Theorem 1.1 in Ben Krause’s
[*Multiple Recurrence and Almost Sure Convergence*](sources/Multilinear_Jumps_Standalone.pdf).

**Manuscript author** · Ben Krause<br>
**Responsible maintainer** · Ben Krause

## Theorem 1.1

Fix $m \ge 2$ distinct nonzero integers $b_1,\ldots,b_m$ and write $b=(b_1,\ldots,b_m)$.
Let $T$ be a measure-preserving bimeasurable bijection of a probability space $(X,\mathcal F,\mu)$.
Let $f_1,\ldots,f_m$ be measurable complex-valued functions on $X$ with $|f_i|\le 1$.

For each $y\in X$, consider the sequence $Z(y)=(Z_N(y))_{N\ge 1}$ of multilinear averages

$$
Z_N(y) = \frac{1}{N}\sum_{n=1}^{N}\prod_{i=1}^{m} f_i\bigl(T^{b_i n}y\bigr).
$$

There exist constants $C$ and $0\lt c\le 1$, depending only on $b$, with the following properties.

### 1. Jump inequality

For every $0\lt\lambda\le 2$ and every integer $k\ge 1$,

$$
\mu\Bigl(\bigl\lbrace y\in X \colon J_\lambda(Z(y))\ge k \bigr\rbrace\Bigr)
\le \frac{C}{\lambda k^{c}}.
$$

Here $J_\lambda(Z(y))\ge k$ means that there are positive integers
$u_1\lt v_1\le u_2\lt v_2\le\cdots\le u_k\lt v_k$
such that $|Z_{v_j}(y)-Z_{u_j}(y)|\gt\lambda$ for each $j$.
Consecutive jumps may share an endpoint.

### 2. Almost-everywhere convergence

The averages $Z_N(y)$ converge as $N\to\infty$ for $\mu$-almost every $y\in X$.

### 3. Variation bound

For every $r\gt 2/c$, there is a constant $C_{b,r}$ depending only on $b$ and $r$ such that

$$
\bigl\lVert V^r(Z)\bigr\rVert_{L^2(X,\mu)} \le C_{b,r}.
$$

### 4. Positive slopes

If all $b_i$ are positive, the same three conclusions hold for every
measure-preserving map $T\colon X\to X$, even when $T$ is noninvertible.

## Main Lean declarations

Import [MultipleRecurrence](MultipleRecurrence.lean) to use
`MultilinearJumps.multilinear_jump_inequality`. Its [proof](Solution.lean)
combines three intermediate results, all in the `MultilinearJumps` namespace.

- [`multilinear_jump_inequality_of_oneIncreaseStatement`](MultipleRecurrence/Paper/OneIncreaseStatement.lean) derives the theorem from the one-increase estimate.
- [`oneIncrease_of_separation`](MultipleRecurrence/Paper/TopConditional.lean) reduces that estimate to separation of scales.
- [`Nilseq.n_sep`](MultipleRecurrence/Nilseq/NSepMain.lean) proves separation using the companion supplement and inverse theory.

[Challenge.lean](Challenge.lean) states the independent specification with one
deliberate `sorry`. The proof imports its own [matching definitions](MultipleRecurrence/Defs.lean)
and never imports the Challenge.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or newer.
The repository pins Lean and Mathlib 4.35.0. Keep the committed Lake manifest.

```sh
lake exe cache get
lake build
python3 -B scripts/test_proof_policy.py
python3 -B scripts/check_proof_policy.py
```

To inspect the four axiom reports directly, run

```sh
lake env lean Verification.lean
```

See the [verification report](verification-report.md) for the scope of these
checks, local Comparator instructions and verification status.

## Navigation

- [Theorem statement](Challenge.lean) and [solution](Solution.lean)
- [Semantic comparison with the manuscript](semantic-audit.md)
- [Local verification report](verification-report.md) and [axiom audit](Verification.lean)
- [Manuscript](sources/Multilinear_Jumps_Standalone.pdf) and [supplement](sources/Nilsequence_Properties.pdf)
- [Palomar metadata](formalization.yaml) and [Comparator configuration](comparator.json)
- [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md)

## How the manuscript and formalization were produced

**Manuscript byline** · Ben Krause

**Mathematical development and writing.** Over several months, Ben Krause developed
notes on how to distinguish averages from singular series, which spectral information
to use, and how to limit the argument to tools that apply in the full generality of
the theorem. ChatGPT 6.3 worked out the full proof from these principles and wrote
the manuscript.

**Lean formalization.** Anastasios Fragkos ran the formalization using Claude Code.
Krause’s contribution to the formalization was limited to discussion. Claude Opus 5.5
coordinated the proof, and Claude Sonnet 5.5 agents drafted statements, developed
individual lemmas and audited the formalization. Codex assisted with release preparation,
metadata and verification scripts. The [Palomar metadata](formalization.yaml) records
the methods used at each stage.

## Related formalizations and acknowledgements

Anastasios Fragkos used Scott Armstrong’s
[LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills)
to produce the formalization.

- **OpenAI.** The proof builds on the [Lean formalization of *Quasipolynomial bounds for arithmetic progressions*](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions).
  We ported the cyclic quantitative Gowers inverse theorem and its dependencies to Lean 4.35.0.
  The [two-site expansion](MultipleRecurrence/Recovery/ExpansionMain.lean) also adapts OpenAI’s positive shift basis argument.
  The [port notice](vendor/openai-math/NOTICE.md) records the upstream revision and changes.
- **Mathlib contributors.** The development uses [Mathlib 4.35.0](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) for measure theory, ergodic theory, analysis and algebra.

## License

The project’s original code is licensed under [Apache-2.0](LICENSE).
The vendored OpenAI code retains its [Apache-2.0 license](vendor/openai-math/LICENSE).

**Manuscript and supplement.** Copyright © 2026 Ben Krause. All rights reserved.
Permission is granted to the Palomar Registry to reproduce, publicly archive, and
redistribute unmodified copies of the manuscript and supplement for noncommercial
verification, review, and preservation purposes. This permission covers the TeX and
PDF files in [sources](sources/), including automated review and permanent archiving.

The [module checker](scripts/check_lean_modules.py) is an unchanged copy of
[Scott Armstrong’s original helper](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/ad66167fc8997111c3e227a50bdbca622ce69d20/skills/lean-project-architecture/scripts/check_lean_modules.py)
from *LeanAutoformalizationSkills*, © 2026 Scott Armstrong, licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
