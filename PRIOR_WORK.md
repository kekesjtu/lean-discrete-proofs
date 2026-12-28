# Scope and related work

**Review date** — 28 December 2026 (UTC). The two statements in this repository are explicit extensions. No earlier proof with the same full scope was located in the material checked. This finding is provisional. Preprints, repository files and journal papers were considered regardless of peer-review status. Unindexed, unpublished and differently phrased results may have been missed.

## 1. Sierpiński graphs with at least four symbols

[Klavžar and Zemljič, *On distances in Sierpiński graphs: almost-extreme vertices and metric dimension*](https://doi.org/10.2298/AADM130109001K), Theorem 11, computes the total distance at almost-extreme vertices. [Balakrishnan, Changat, Hinz and Lekha, *The median of Sierpiński graphs*](https://doi.org/10.1016/j.dam.2021.02.005), Theorem 3.3, quotes that value. The formula itself is prior work. The question addressed here is whether the value is globally minimal and whether these are **all** the minimizers, for every $p\ge4$ and $n\ge2$.

Conjecture (0) in §6.1 of the latter paper concerns **three symbols**. Section 6.4.2 ends with a claim of proof. We exclude that problem. The [contracted triangle graphs](https://arxiv.org/abs/2408.12783) and the [continuous gasket](https://arxiv.org/abs/2612.39088) have different metric spaces. The correction term for a shortcut and the idea of strengthening a comparison inequality were motivated in part by the continuous work.

### Matching the graph and objective

* `W p n` has one word for each choice of $n$ symbols. `prependEquiv` splits off the first letter, and `card_words` proves the cardinality $p^n$.
* `Adj.lift` copies an edge below a prefix. `Adj.bridge` joins the facing corners of two distinct copies. These are the only constructors. There are no edge contractions.
* `Shortest` asserts both a walk of the indicated length and a lower bound for all walks. `d_shortest` supplies a witness. `distance_unique` makes the minimization independent of the computational formula.
* `total_eq_sum` identifies recursive enumeration with the sum over the full finite type. The distance from a word to itself is zero. Dividing by $p^n-1$ to average over the other vertices preserves every comparison.
* `median_by_sum` is an equivalence. `graph_statement` also proves the number and injectivity of the candidate words. Its index `n+2` covers every order starting at two.

## 2. Nonuniform partial hypercombs

[Galvin and Sharpe, *Independent set sequence of some linear hypertrees*](https://academicweb.nd.edu/~dgalvin1/pdf/journal/linear-hyperpaths_J.pdf#page=7), Theorem 1.7, Corollary 1.8, Note 1.9 and Question 1.10(4), discuss uniform linear hypercombs with all teeth present. The journal version records an error in the earlier full proof. A [September preprint](https://aixiv.science/abs/aixiv.260910.000002) treats all sufficiently large lengths for each fixed pair of positive weights.

**The uniform question has a public proof.** Knowledge Sense, [*Zeros of the independence polynomials of uniform linear hypercombs*](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Zeros-of-the-Independence-Polynomials-of-Uniform-Linear-Hypercombs-October-9-2026/README.md), dated 9 October 2026, proves the sector bound and strict log-concavity for every length and every uniformity at least three. We checked the [manuscript](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Zeros-of-the-Independence-Polynomials-of-Uniform-Linear-Hypercombs-October-9-2026/build/source/uniform_hypercombs.tex) and [Lean theorem statements](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Zeros-of-the-Independence-Polynomials-of-Uniform-Linear-Hypercombs-October-9-2026/lean/MainTheorems/Hypercomb/Classification.lean). The bundled Lean statement `uniform_hypercomb` includes the sector bound, weak log-concavity and a peak. The strict corollary is explicit in the manuscript. No priority is claimed for that case or for passing from a sector bound to log-concavity.

[Baylar, *Real-Rootedness via Pendant Extensions and Clique Graphs*](https://arxiv.org/pdf/2612.40931#page=17), Corollary 6.2 and §7, discuss selective attachments. The real-rootedness criterion requires final hyperedge-degree at most two. In the family here a tooth at an internal spine vertex raises its degree to three. An [independent recurrence for nonuniform attachments](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/nonuniform-pendant-transform/README.md) provides counting formulas and expressly leaves coefficient unimodality aside.

### Matching the family and quantifiers

* `family a₀ l` starts at $v_0$ with $a_0$ private tooth vertices. The list is processed from tail to head. Each pair $(b_i,a_i)$ adds the next spine edge and terminal vertex. Disjoint blocks of points are represented by different components of a product.
* `extend` checks the two new edge constraints separately. With $a_i=0$ the tooth constraint is automatic. `number` is the cardinality of the valid choices of a fixed size. `polynomial_formula` derives the recurrence rather than assuming it.
* `partial_statement` assumes a nonempty spine and $b_i\ge1$ at every step. It gives the exact support, an actual peak and **all** internal strict inequalities. `edgeCount` counts spine edges and present teeth. `comb_sector` and `comb_strict` separately cover arbitrary real parameter lists in the indicated ranges.
* The all-teeth uniform choice is $b_i=\ell-2$ and $a_i=\ell-1$ for all $i$. The extension here permits changes at each step, including zero tooth weights. For example, two spine edges with private counts $1,3$ and tooth counts $0,2,0$ are allowed. There is no conclusion for arbitrary linear hypertrees, arbitrary numbers of teeth at a vertex, or arbitrarily small positive spine weights.

## Search scope

We inspected journal articles, author-hosted copies, arXiv and aiXiv preprints, and public GitHub manuscripts and Lean declarations. Discovery used web and scholarly searches including SciSpace, OpenAlex citation lists and GitHub code search. Examples of queries and cross-checks follow.

| Topic | Queries and checks |
|---|---|
| Graphs | `Sierpiński graphs` and `Sierpinski graphs` with `median`, `minimum total distance`, `proximity`, `almost-extreme` and `higher bases`. Checked §6 and the end of the 2022 article, and citations indexed for [that article](https://openalex.org/W3132636963). |
| Hypercombs | `partial hypercombs`, `nonuniform hypercomb`, `hypercomb Galvin Sharpe`, `hypercomb log-concavity`, `spine`, `teeth`, `unimodality` and `strong independence polynomial`. Compared [citation records for the preprint](https://openalex.org/W4403786350) and the linked GitHub sources. |
| Adjacent questions | Checked pendant extensions, clique-cover products, graph coronas and the distinction between simultaneous and selective attachments. The separate uniform pendant-extension problem overlaps a [public argument for real-rooted inputs](https://github.com/Matthew-Eucaristo/math-problems/blob/4f921c39127bb347a210658e1dc5337595db5ef0/problems/pendant-log-concavity/README.md) and is excluded. |

This review compares the scopes of existing statements. The Lean verification commands in this project check this repository alone. They do not certify third-party proofs or establish priority.
