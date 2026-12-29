# Scope and related work

**Review dates** — 28 December 2026 (UTC) for the two graph results and 29 December 2026 (UTC) for the graded walk identity. No earlier statement with the same full scope was located in the material checked. This finding is provisional. Preprints, repository files and journal papers were considered regardless of peer-review status. Unindexed, unpublished and differently phrased results may have been missed.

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

## 3. Graded return determinants

**Scope of the comparison.** The [walk calculation](GradedWalks.md) specifies a coefficient and an exponent for each pair of time lists for a product of two graded rectangular matrices. It isolates a particular contribution to a known expansion. The linear-grade specialization gives the degree $k(k-1)(4k+1)/3+2k^2s$ and the product of unshifted and one-row-shifted corner minors. For totally nonnegative inputs the same explicit term is a uniform lower bound over larger finite sections. The statements include the degenerate case in which that coefficient vanishes.

### Closest general results

* [Alan D. Sokal, *Total positivity of some polynomial matrices that enumerate labeled trees and forests, I*, §§2.2–2.3](https://discovery.ucl.ac.uk/id/eprint/10144793/1/Sokal2022_Article_TotalPositivityOfSomePolynomia.pdf) is the closest source found. Proposition 2.8 expands output minors using production minors. Lemma 2.12 and Corollary 2.13 give the factorization and expansion of zeroth-column Hankel minors. Theorem 2.14 gives total nonnegativity under the corresponding input hypothesis. Apply the method to finite sections of a product, and use Cauchy–Binet once more for that product. The resulting expansion already supplies the framework for this project. We make no claim on that method, the factorization, or qualitative total nonnegativity.
* The extra calculation selects the unique cheapest **sets of indices** through that expansion. All permutations within a selected set are retained in a determinant. This matters for signed or singular inputs. We get explicit border factors for gaps in both time lists, and a remainder divisible by two more powers over any commutative ring. Neither a valuation on the ring nor a unit leading coefficient is assumed. The displayed cubic exponent and the nondegenerate section-independent bound were not located as stated in the sources checked. They may be consequences that other authors regard as routine once the production-matrix expansion is available.
* [Gaubert and Niv, *Tropical totally positive matrices*](https://arxiv.org/abs/1606.00238) studies optimization of weights and valuations in total positivity. In the present determinant the least cost assignment within a square graded submatrix need not be unique. All permutations can have the same cost. The conclusion tracks the signed sum in those minors.

### Classical ingredients and applications

* The relation between finite Hankel rank and rationality is classical. See [Kostenko, *Hankel Operators and Applications*, Theorem 1.2.1](https://users.fmf.uni-lj.si/kostenko/teach/HankelNotes.pdf). The Lean proof uses just the implication obtained by clearing a polynomial denominator. Nonrationality here follows from a quantitative lower bound on every shifted block, independent of the size of a truncation.
* The positivity of generalized Vandermonde determinants and of appropriate moment matrices is classical. See [Belton, Guillot, Khare and Putinar, *Moment-sequence transforms*](https://arxiv.org/abs/1610.05740). Positive Gaussian quadrature and the location of its nodes are treated in [DLMF §3.5(v)](https://dlmf.nist.gov/3.5#v) and [§18.2(vi)](https://dlmf.nist.gov/18.2#vi). The hypothesis `PositiveRules` specifies finite identities. Existence of the rules for a particular continuous measure is outside the formalization.
* The odd residue classes $4i+1,4j+3$ are motivated by square-lattice multipole expansions. [Godin, *The effective conductivity of a periodic lattice of circular inclusions*](https://arxiv.org/abs/1201.1419) treats the lattice expansion, including the square case. The discrete theorem in `MomentInputs.lean` is conditional on positive quadrature identities and a factorial growth bound. The references to physical expansions do not assert a formal proof of their analytic hypotheses.

### Searches and checks

Searches used public web results, scholarly indexes including SciSpace, arXiv full-text search and GitHub code search. Query families included `production matrix zeroth column Hankel minors`, `leading term graded matrix Krylov moment determinant`, `valuation shifted Hankel determinants Cauchy Binet`, `total positivity output matrices weighted paths` and `square array circular inclusions poles nonrational`. Searches in Lean sources paired `Hankel` with `Krylov`, `production matrix`, `Cauchy-Binet` and `minor`.

| Related Lean work inspected | Scope distinguished in this review |
|---|---|
| [Cauchy–Binet in the Hex determinant project](https://leanprover.github.io/hex/docs/HexDeterminant/CauchyBinet.html) | The identity itself is classical and has existing Lean proofs. The local proof supplies ordered finite indices for this toolchain. |
| [Pair-minimal polynomials and Hankel matrices](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/LinearAlgebra/Matrix/PairMinpolyHankel.lean) | Matrix moments and linear recurrence structure. |
| [Finite atomic Hankel factorization](https://github.com/nickgou-nuke/info-geometry-lean/blob/73513a3e99bd421f234506da4eb17d75121ac39b/src/Omega/Conclusion/NonarchHankelCauchyBinetVandermonde.lean) | Products of evaluation matrices for a finite atomic sequence. |
| [Shifted Hankel determinants for A005773](https://github.com/google-deepmind/formal-papers-2026/blob/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2610.00775/Papers/arxiv_2610_00775/HankelDeterminants.lean) | A specified enumerative sequence. |
| [Continuous Narayana moment factorization](https://github.com/the-omega-institute/trureturing/blob/9a52e14e7845080f54ab06f03e886bb66d053de5/D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.lean) | Jacobi matrices and a particular family of path weights. |

These comparisons concern mathematical statements and publicly indexed code. They do not certify novelty, provide a textual similarity percentage, or perform an audit of third-party code. The formal claim here is limited to the checked declarations listed in [Audit.lean](Audit.lean).
