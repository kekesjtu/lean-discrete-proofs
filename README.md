# Sierpiński graph medians and partial hypercombs in Lean 4

Two results in discrete mathematics, with proofs from the graph and subset definitions. The files were developed with OpenAI Codex. They carry **no claim of priority**. See the [literature review](PRIOR_WORK.md) for the precise distinction between these extensions and earlier results.

这份工程只收录两项推广。第一项给出底数至少为 4 的有限 Sierpiński 图的全部中位点。第二项证明一类允许缺齿、边大小可变的超梳，其强独立集计数严格对数凹。原问题、已知特例与检索范围见[文献核对](PRIOR_WORK.md)。

## The two statements

**1. Medians of uncontracted Sierpiński graphs.** For every $p\ge 4$ and $n\ge 2$, exactly the $p(p-1)$ words $ij^{n-1}$ with $i\ne j$ minimize the sum of graph distances to all vertices. The graph has one vertex per word over an alphabet of size $p$. Its $p$ first-letter copies are joined by the edges $ij^{n-1}\sim ji^{n-1}$. Computing the sum at these candidates was known. The issue here is excluding every other word.

**2. Nonuniform partial hypercombs.** Take a spine $v_0,\ldots,v_n$ with $n\ge 1$. Each consecutive pair forms an edge together with $b_i\ge 1$ private vertices. Each $v_i$ may have one tooth with $a_i$ private vertices. Set $a_i=0$ to omit the tooth. All extra vertices are distinct. A strong independent set meets every edge in at most one vertex.

Write $c_k$ for the number of such sets of size $k$ and $D$ for the number of spine edges plus the number of present teeth. The support is exactly $0,\ldots,D$. For every $1\le k<D$,

$$c_{k-1}c_{k+1}<c_k^2.$$

The sequence is unimodal. Every complex root $z$ of the generating polynomial satisfies $2\operatorname{Re}z<-|z|$. The root and coefficient bounds also hold in the recurrence for independently varying **real** parameters $a_i\ge 0$ and $b_i\ge 1$.

## Where to start

[Statements.lean](Statements.lean) contains the final statements in terms of an ordinary finite sum and explicit rank bounds. [Proofs.md](Proofs.md) explains the arguments.

| Lean declaration | What it verifies |
|---|---|
| [`SGraph.graph_statement`](HigherBases.lean) | A shortest-path distance exists, and the parameterization of all minimizers is injective and exhaustive for any such distance. |
| [`SGraph.minimum`](HigherBases.lean) | Sharp lower bound on total distance with all equality cases. |
| [`SGraph.median_by_sum`](Statements.lean) | Minimization over all vertices, written with a standard finite sum. Here the order is `n+2`. |
| [`CombProof.polynomial_formula`](Hypercombs.lean) | The two-state recurrence counts the finite subsets. |
| [`CombProof.comb_sector` and `comb_strict`](Hypercombs.lean) | Root location and strict coefficient inequalities for real weights. |
| [`CombProof.partial_statement`](Statements.lean) | Root location, unimodality, exact support and strict inequalities for integer block sizes. |

## Reproduce the verification

With Git, elan and Lake available, run the following commands in this directory. The first run needs the dependencies and Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean --run Audit.lean
```

The toolchain is Lean 4.19.0. [lake-manifest.json](lake-manifest.json) pins Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records its dependencies. The build treats warnings as errors.

[Audit.lean](Audit.lean) imports the dependencies of each project module at trust level zero, replays its kernel declarations, requires the listed theorems, and checks transitive axiom dependencies for **every theorem**. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Compiler-generated unsafe or partial runtime declarations are skipped, with an explicit failure if any such declaration is a theorem. The audit covers the project sources. Its trusted base includes Lean and the imported libraries. Literature status and the correspondence with a paper's prose require separate review.
