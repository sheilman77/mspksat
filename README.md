# Mechanistic Estimation for k-SAT

This Lean 4 project covers the $k$-SAT results in Sections 1–6 of *Mechanistic Estimation for $k$-SAT* by Steven Heilman and Greta Panova (manuscript v3). The estimator reads a bounded-width CNF and a precision budget. It uses the clause structure to bound the error on every input. The speed of exact counting enters only the work estimates.

Read the ten statements in [Challenge.lean](Challenge.lean) and their proofs in [Solution.lean](Solution.lean). [Precision.lean](Precision.lean) proves the real-parameter version of Theorem 1.2. [Full.lean](Full.lean) proves the uniform bound, its width-three refinement and the joint-score result. [TableCost.lean](TableCost.lean) makes the precision factor independent of the table arity.

## Repository layout and submission

The project uses Lean and Mathlib v4.37.0. Extract the files directly into the repository root. Keep the two new modules, `Precision.lean` and `TableCost.lean`, alongside `Challenge.lean`, `Solution.lean` and `lakefile.toml`. The root also contains the pinned manifest, license and submission metadata. Keep the optional GitHub Actions workflow under `.github/workflows/`.

For [Palomar](https://palomar-registry.org/how-to-submit), use the public repository and the full SHA of the pushed commit. The default project directory is the repository root. The two default paths are `comparator.json` and `formalization.yaml`. A revision to a registered result also uses its existing Palomar ID.

## Build and verify

With Elan, Git and Python 3 installed, run the following in the repository root.

```sh
python3 scripts/cache.py
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The helper requests the Mathlib cache for the 22 modules directly imported by the project and their dependencies. The build checks the proof, tests, audit and statement template. For a build confined to the proof, audit and tests, use `lake build Solution Audit Examples ExtendedExamples`. To use the theorems from another Lean file, write `import Solution`.

The independent [Challenge.lean](Challenge.lean) imports Mathlib and states the ten targets with intentional `sorry` placeholders. The proof modules have no such placeholders. [Audit.lean](Audit.lean) rejects dependencies on the challenge and checks all local theory modules, including generated and private theorems. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For an independent comparison, start in a separate clean copy without a `.lake` directory. Use an ordinary Linux account with Bubblewrap. The default configuration runs Lean's own checker. For a comparison with both Lean and the bundled `con-ron`, use the second configuration in a fresh copy.

```sh
lake comparator
```

```sh
lake comparator --config verification/two-kernels.json
```

See [VERIFICATION.txt](VERIFICATION.txt) for the local results and limitations. The existing [workflow](.github/workflows/palomar-preflight.yml) requests a mechanical preflight on the `palomar` branch or by manual dispatch. Registration is separate.

## The ten comparison targets

Every name below belongs to `MSPSubmission`. [formalization.yaml](formalization.yaml) records the correspondence, and [comparator.json](comparator.json) fixes the list.

| Source | Target | Proof |
|---|---|---|
| §1, Theorem 1.2, real precision and exponent | `precision_main` | [MSP.Fast.precision_main](Precision.lean) |
| §2, Lemma 2.1, sunflower extraction | `sunflower` | [MSP.StrongSearch.extract_spec](MSP.lean) and [MSPSubmission.sunflower](Solution.lean) |
| §§2–4, Theorem 4.1 and Corollary 4.2 | `main_result` | [MSP.matching_sampling](MSP.lean) |
| §4, fixed-exponent work | `conditional_work` | [MSP.strong_work](MSP.lean) |
| §5, a single estimator for all budgets | `uniform` | [MSP.Fast.uniform](Full.lean) |
| §5, sharper width-three bound | `width_three` | [MSP.Fast.width_three](Full.lean) |
| §5, exact counting from any of three guarantees | `exact_count` | [MSP.Reverse.reduction_work](Reverse.lean) |
| §5, forward implication with qualitative query costs | `qualitative` | [MSP.Race.uniform_width](Race.lean) |
| §6, Proposition 6.1, error and exactness | `joint_accuracy` | [MSP.Fast.joint_accuracy](Full.lean) |
| §6, Proposition 6.1, work | `joint_work` | [MSP.Fast.joint_all](TableCost.lean) |

## Theorem 1.2

Write $p$ for the satisfying fraction. At $B=\lceil 1/\varepsilon^2\rceil$, the uniform estimator satisfies

$$
0\le a\le p,\qquad p-a\le \varepsilon^2,\qquad (a-p)^2\le \varepsilon^2p(1-p)
$$

for every $\varepsilon>0$. For $0<\varepsilon\le1$ and any real $\eta>0$, the work is bounded by $C(1+|F|)\varepsilon^{-2\eta}$ under the exact-query price hypothesis below. The proof chooses an integer $r$ with $r\eta\ge1$ and uses $B\le2/\varepsilon^2$. The algorithm's parameters are independent of $\eta$. The extra unit handles empty inputs. For nonempty inputs, $1+|F|\le 2|F|$.

## Sections 2–4

A CNF is a finite set of clauses on indexed variables. Assignments are uniform. For width at most $k\ge 1$, budget $B\ge 1$ and satisfying fraction $p$, the estimator gives a dyadic rational $a$ with

$$
0\le a\le p,\qquad p-a\le 1/B,\qquad (p-a)^2\le p(1-p)/B.
$$

For each fixed integer $t\ge1$, the original parameters give $L^{2t}\le CB$ for the number $L$ of leaves, exactly $2L-1$ recursive calls, and at most $C(1+\lfloor\log_2 B\rfloor)$ clauses and active variables combined in any exact query.

[MSPModel.lean](MSPModel.lean) defines the selector, normalization, packing and recursive evaluator. [MSP.lean](MSP.lean) proves the signed sunflower lemma, greedy cover, pruning estimate, marked-clause bounds and tree estimates. In Lemma 2.1, the selector first restricts to width-$j$ clauses containing the chosen variable. Only these clauses vote on its sign. The returned core contains that variable, and all $h$ nonempty petals have disjoint variable sets that avoid the core. The recursive estimator keeps unit clauses. The fixed-exponent work statement uses a subexponential price envelope.

## Section 5

**Uniformity.** The proof chooses the two integers $d,A$ once for the width, before the formula, budget and exact-counting price. [UniformModel.lean](UniformModel.lean) computes a dyadic petal parameter $D$ from the bit length of the budget. It keeps $D$ fixed while doubling $K=1,2,4,\ldots$. This differs slightly from the manuscript's choice of $D$ anew at each cutoff. The test accepts the first cutoff at which

$$
\#\{\text{discarded leaves}\}(1-2^{-k})^K\le (2^kB)^{-1}.
$$

[Discard.lean](Discard.lean) proves the error certificate. [Uniform.lean](Uniform.lean) proves that the same estimator has $0\le p-a\le 1/(2^k B)$ and $(p-a)^2\le p(1-p)/B$, that a cutoff passes by $K=O_k(\log(2B))$ and that the returned cutoff is the first success. Only the final traversal needs exact counts. [Actual.lean](Actual.lean) bounds the charge of this stopped computation by the sum used in the theorem and handles polynomial precision overhead per visit.

Under the quantitative price hypothesis below, the charge is at most $(1+|F|)g(B)$ for one function $g$ satisfying

$$
\forall t\ge1\ \exists C_t\ge1\ \forall B\ge1,\qquad g(B)^t\le C_t B.
$$

This is the integer form of the subpower bound. [TreeRate.lean](TreeRate.lean), [Scale.lean](Scale.lean), [Rates.lean](Rates.lean) and [Subpower.lean](Subpower.lean) prove the underlying estimates. [Race.lean](Race.lean) gives a separate qualitative argument using an abstract round-robin schedule with a fallback. It needs only a subexponential bound at the actual query size.

**Width three.** [Triple.lean](Triple.lean) prioritizes binary clauses and uses $D^2$ petals for a ternary singleton core and $D$ for a two-literal core. It proves path bounds of $33DK$ for depth and $\lfloor192K/D\rfloor$ for exceptional choices, and a query-size bound of $2048D^3K$. [Sharp.lean](Sharp.lean) clears the fractional powers. With $x=\lfloor\log_2 B\rfloor+4+A$, $u=\lfloor\log_2 x\rfloor$ and $v=1+\lfloor\log_2 u\rfloor$, the charge is at most $(1+|F|)2^{j(B)}$ where

$$
j(B)^8 u\le C x^8 v^6.
$$

Taking eighth roots gives the manuscript's $O(x(\log\log x)^{3/4}/(\log x)^{1/8})$ exponent for large $x$, up to the change of logarithm base.

**Reverse implication.** [Reverse.lean](Reverse.lean) uses $r$ occurring variables. It recovers the exact satisfying count with one estimate, at $B=2^{r+1}$ for a lower estimate, $2^{r+2}$ for a two-sided estimate, or $2^{2r+2}$ for squared error bounded by $p(1-p)/B$. The one-sided case rounds up. The others round to the nearest integer. The estimator's subpower price becomes subexponential in $r$ with the input factor preserved.

## Section 6

For $Y=H(F_1,\ldots,F_t)$ on the same random assignment, the formulas may be arbitrarily dependent. The proof gives

$$
(a-\mathbb E Y)^2\le \operatorname{Var}(Y)/B.
$$

[JointModel.lean](JointModel.lean) builds the $2^t$ intersection estimates at budget $3^t(B+1)$. [Joint.lean](Joint.lean) proves inclusion–exclusion, counts the $3^t$ signed terms, and shows that the discarded probability is at most $1/(B+1)$. A sum-of-squares argument handles the mixture bound even when no mass is lost. The answer is exact when the score is constant on the realized patterns. The proof connects the mean and variance to uniform assignment averages.

The score table is part of the input. The definition `MSP.Joint.inputSize` is $s=1+\sum_i |F_i|+2^t$. The scan of the formulas uses just $1+\sum_i |F_i|$. The theorem `joint_work` bounds total work by $s C_t g(B)$, where $g$ is chosen **before** $t$. To see why, let $w$ be the single-formula precision factor. Use

$$
g(B)=\max\bigl(1,\max_{1\le u\le B^2} w(u)\bigr).
$$

When $B\ge 2\cdot 3^t$, the precision $3^t(B+1)$ fits in this range. The smaller budgets can be absorbed into $C_t$. A bound for $w(u)^{2r}$ implies the required bound for $g(B)^r$. This argument appears in [TableCost.lean](TableCost.lean).

The theorem allows arbitrary real scores in exact arithmetic. `MSP.Joint.rationalEstimate` evaluates rational scores, and `MSP.Joint.rationalEstimate_cast` proves agreement with the real expression. [JointWork.lean](JointWork.lean) composes the work bound for fixed $t$.

## What the work bounds measure

The reference exact counter `MSP.exactCube` enumerates assignments. `MSP.Fast.run_with_counter` proves that any correct exact counter can replace it. Accuracy, the stopping rule and zero-variance exactness are independent of the counter's speed.

The quantitative work proofs use [MSP.Fast.ClausePrice](PriceInput.lean). For a width-$k$ query of $m$ clauses and price $w$, the hypothesis is

$$
w^{1+\lfloor\sqrt{\lfloor\log_2 m\rfloor}\rfloor}\le 2^{c(m+1)}
$$

with the natural-number convention $\log_2 0=0$. This is the clause-count part of the external exact-counting input used by the paper. The development proves the implications of that input. It does not prove the external counting theorem.

The model charges clause-subset records per recursive call, exact queries, precision bookkeeping and fixed-table arithmetic. The reverse reduction charges the estimator call. It does not give a bit-level cost proof for Lean's finite sets, sorting, rational arithmetic or the reference evaluator. The width-dependent existence proofs can yield very large constants. The [original](Examples.lean), [width-three](FastExamples.lean) and [extended](ExtendedExamples.lean) tests use small explicit parameters.

The formalization is maintained by Steven Heilman. The manuscript authors are Steven Heilman and Greta Panova. OpenAI GPT-6 in Codex assisted with the Lean development, checks and packaging. The project uses the [Apache License 2.0](LICENSE).
