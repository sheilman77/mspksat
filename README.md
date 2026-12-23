# Mechanistic Estimation for k-SAT

A Lean 4 formalization of the **variable-disjoint sunflower argument** in Sections 2–4 of *Mechanistic Estimation for k-SAT*. The main theorem is [`MSP.matching_sampling`](MSP.lean#L3425). All mathematical proofs are in [MSP.lean](MSP.lean), which imports only Mathlib.

## What is proved

Let $p$ be the fraction of assignments satisfying a width-at-most-$k$ CNF under independent uniform bits. For every fixed $k,t\ge 1$, the proof gives parameters independent of the input formula and the sampling budget. For every integer $B\ge 1$, the deterministic estimator returns a dyadic rational $a$ satisfying

$$
0\le a\le p,\qquad p-a\le \frac{1}{B},\qquad
(p-a)^2\le \frac{p(1-p)}{B}.
$$

The last expression is the variance of the mean of $B$ independent samples. Choosing $B=\lceil\varepsilon^{-2}\rceil$ gives the sampling guarantee in Corollary 4.2. If the recursion has $L$ leaves, it makes exactly $2L-1$ calls and $L^{2t}\le CB$ for a constant $C$ depending on $k,t$. Every exact query contains at most $C(1+\lfloor\log_2 B\rfloor)$ clauses and active variables combined.

## Build and check

With [Elan](https://github.com/leanprover/elan) and Git installed, run these commands in the directory containing [lakefile.toml](lakefile.toml).

```sh
lake update
lake exe cache get
lake build
```

The project pins Lean and Mathlib to **v4.21.0**. The default build checks the proof and two independent modules.

- [Audit.lean](Audit.lean) reports the axioms of the main results and checks every theorem declared in the proof module, including private and generated helpers. The verified build checked 450 declarations. The allowlist contains only `propext`, `Classical.choice`, and `Quot.sound`.
- [Examples.lean](Examples.lean) exercises the strict sunflower threshold, the pruning rule, exceptional cases and all 256 families of nonempty clean clauses on two variables.

To repeat just the audit after building, run `lake env lean Audit.lean`. To use the proof in another Lean file in this project, write `import MSP`.

## From the manuscript to Lean

| Manuscript | Lean definitions and theorems |
|---|---|
| Lemma 2.1, the signed sunflower threshold | [`strong_exists`](MSP.lean#L377), [`StrongSearch.extract_spec`](MSP.lean#L1743), [`petal_avoids_core`](MSP.lean#L287) |
| Algorithm 3.2, packing and pruning | [`greedy_cover`](MSP.lean#L247), [`mass_prune`](MSP.lean#L1108) |
| Algorithm 3.2, selection and recursion | [`pickStrong`](MSP.lean#L1793), [`solveAux`](MSP.lean#L2497), [`estimate`](MSP.lean#L3113) |
| Theorem 4.1, marked clauses and false branches | [`StrongHistory.insertions`](MSP.lean#L2114), [`StrongHistory.false_choices`](MSP.lean#L2129), [`StrongHistory.selected_step`](MSP.lean#L2153) |
| Theorem 4.1, path count, precision and dyadic output | [`path_rate`](MSP.lean#L2315), [`cutoff`](MSP.lean#L2417), [`solve_dyadic_bounded`](MSP.lean#L2808) |
| Theorem 4.1 and Corollary 4.2, estimation guarantees | [`matching_sampling`](MSP.lean#L3425) |
| Theorem 4.1, conditional work estimate | [`WorkMSP`](MSP.lean#L3367), [`strong_work`](MSP.lean#L3447) |

The selector uses the least eligible width $j$, the strict threshold $2^j(j-1)!h_j^{j-1}$, and petals on pairwise disjoint variable sets. The history lemmas verify the manuscript's $C_jK$ bound on insertions and $Db_j\le K$ bound on false branches. In the code, the insertion array at index $i$ counts clauses of width $i+1$. The general tree estimate counts signs separately, allowing the looser $2C_jK$ bound, and counts paths by integer weights. This preserves the selector and the stated error rates.

## Scope of the running-time result

The accuracy and tree bounds are unconditional. The [work estimate](MSP.lean#L3447) counts subset records at each call and adds an explicit price for each exact query. Assuming a [subexponential upper bound](MSP.lean#L3022) on query prices, it proves $W^t\le d(|F|+1)^tB$, where $|F|$ counts clauses. Choosing $1/t\le\eta$ yields the fixed-exponent work bound in this model.

Theorem 3.1 on the speed of exact counting remains external. The reference code enumerates active assignments at exact leaves. [`replace_exact`](MSP.lean#L3224) justifies substitution of any correct exact counter. Machine-level scanning, sorting and arithmetic costs and the later uniform running-time refinement are outside this formalization.
