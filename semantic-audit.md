# Semantic correspondence with the manuscript

The [source statement](sources/Multilinear_Jumps_Standalone.tex#L79-L106)
and [Lean specification](Challenge.lean) give the same four conclusions in a single theorem.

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

## Correspondence with Lean

| Manuscript | Lean representation | Scope |
| --- | --- | --- |
| Jump estimate | `jumpCount` and `ENNReal.ofReal` | The jump threshold is strict. The event includes exactly $k$ jumps and all larger counts, including infinity. |
| Almost-everywhere convergence | `Tendsto` at `atTop` | For almost every point there exists a complex limit. The limit may depend on the point. |
| Variation estimate | `eLpNorm` of `rVariation` at exponent 2 | Variation uses all finite strictly increasing sequences of positive indices. |
| Positive slopes | `multilinearAverageIter` | Forward iterates suffice when every slope is positive. The first case uses `multilinearAverage` with integer powers. |

## Lean-level representation conventions

The constants are chosen after the slopes and before the space, map and functions.
The same constants work in both cases. The function `Cr` is evaluated only above
the variation threshold. The integer-power case uses an actual measurable
equivalence with measurable inverse. Invertibility modulo null sets alone does
not supply this structure.

## Other manuscript-facing declarations

| Step | Lean entry point |
| --- | --- |
| Define averages, jump count and variation | [Defs](MultipleRecurrence/Defs.lean) |
| Derive the theorem from the one-increase estimate | [OneIncreaseStatement](MultipleRecurrence/Paper/OneIncreaseStatement.lean) |
| Reduce that estimate to separation of scales | [TopConditional](MultipleRecurrence/Paper/TopConditional.lean) |
| Prove separation using the supplement and inverse theory | [NSepMain](MultipleRecurrence/Nilseq/NSepMain.lean) |

The [vendored library](vendor/openai-math/NOTICE.md) supplies the quantitative Gowers inverse theorem from OpenAI’s *Quasipolynomial bounds for arithmetic progressions*. The port contains 2,101 modules. Its [historical replay log](docs/ap-port/kernel-replay-vendored.log) covers that library alone.

## Errata and deviations

[Source correspondence](docs/ERRATA-AND-DEVIATIONS.md) records the five formalization conventions and scope of review. [Statement approval](docs/RULINGS.md) and [frozen hashes](docs/frozen-manifest.json) describe the Challenge.

## Verification boundary

[Comparator](comparator.json) targets the single joint theorem. The three intermediate declarations in [Verification.lean](Verification.lean) receive separate axiom checks. See the [verification report](verification-report.md) for the evidence and remaining checks.
