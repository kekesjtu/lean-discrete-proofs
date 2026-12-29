# Guide to the proofs

The matrix arguments have a [separate guide to graded walks](GradedWalks.md), including the shifted determinant formula and the passage to infinite sections.

The notation here normalizes some integer sums to averages. [HigherBases.lean](HigherBases.lean) keeps the sums integral. [Hypercombs.lean](Hypercombs.lean) uses real polynomials and complex evaluations. [Statements.lean](Statements.lean) relates the conclusions to the underlying finite sets.

## Medians for $p\ge4$

Let $u$ have length $m$, let $M=2^m$ and $N=M-1$, and put

$$h_r(u)=\sum_{s=1}^m 2^{m-s}\mathbf 1_{u_s=r}.$$

The coordinates sum to $N$. Distance to the corner $r^m$ is $N-h_r(u)$. Within a first-letter copy the distance is unchanged. Across distinct copies, from $iu$ to $jv$, compare a direct crossing with a detour through a third copy $k$. Their respective lengths are

$$2N+1-h_j(u)-h_i(v),\qquad 3N+2-h_k(u)-h_k(v).$$

The minimum is realized by concatenating corner walks. The Lean proof also shows that the distance estimate increases by at most one along each edge, giving a lower bound for every walk. See `d_edge`, `d_walk` and `d_shortest`.

### Summing the savings

For a uniform word $V$ of length $m$ and fixed distinct $r,s$, define $D_m=h_r(V)-h_s(V)$ and

$$q_m(t)=\mathbb E\max(0,D_m+t-M).$$

In Lean, `cost p m t` is $p^m q_m(t)$ for integral $t$. In a cross-copy distance at most one detour saves a positive amount. Two positive savings would require two coordinate sums together to exceed $2M$, although the total available is $2N$. This lets us sum the savings separately. Pairing the two orientations gives

$$S_i(u)=\sum_{j<k,\ j,k\ne i}q_m(|h_j(u)-h_k(u)|).$$

Write $F_m$ for the mean distance to a uniform word, $E_m=(p-1)N/p$ for its value at a corner, and $g_m=F_m-E_m+q_m(N)$. Summing direct costs and subtracting the savings gives `gap_step` in normalized form,

$$p\,g_{m+1}(iu)=g_m(u)+h_i(u)+(p-3)q_m(N)-S_i(u).$$

Here are the estimates used below. Splitting off the leading digit adds $M,0,-M$ to $D_m$ with multiplicities $1,p-2,1$. By symmetry, for $0\le t\le M$,

$$p\,q_{m+1}(t)=q_m(t),\qquad p\,q_{m+1}(M+t)=t+q_m(M-t)+(p-2)q_m(t).$$

The function $q_m$ vanishes up to $1$, is positive above $1$, and is convex. On $[0,M]$ it is $1/2$-Lipschitz by symmetry. For $m\ge1$, putting $\rho=(p-2)/p$ gives

$$q_m(N)=\frac{M-\rho^m}{p+2}-\frac{1-\rho^m}{2}\le\frac{N-1}{p+2}.$$

Indeed the expected positive part of $D_m$ is $(M-\rho^m)/(p+2)$ by the digit recurrence, and the probability of zero is $\rho^m$ because the leading nonzero digit cannot be cancelled. Convexity now gives $q_m(t)\le(t-1)/(p+2)$ for $1\le t\le N$. See `chord`.

### Why all other vertices lose

Set $A=\max_r h_r(u)$ and $s_m(u)=g_m(u)-q_m(2A-N)$. For $m\ge1$ the leading letter gives $A\ge M/2$. We show $p\,s_{m+1}(iu)\ge s_m(u)$, with equality only if $u$ is constant. Write $a=h_i(u)$ and $q=q_m$. The new largest coordinate is $M+a$.

* If $a<A$, put $c=N-A-a$. Concentrating the remaining mass $c$ in one coordinate maximizes a convex sum of pairwise differences with $q$ applied. Thus
  $$S_i(u)\le q(A-c)+(p-3)(q(A)+q(c))\le q(2A-N)+a/2+(p-3)q(N).$$
  The increase $p\,s_{m+1}(iu)-s_m(u)$ is at least $a/2-q(1+2a)\ge(1/2-2/(p+2))a$. Equality requires $a=0$ and $c=0$. In fact $p-3>0$, and $q(A)+q(c)<q(A+c)$ for positive integers $A,c$ by the contribution of $D_m=N$.
* If $a=A$, put $R=N-a$ and $d=a-R$. Then $S_i(u)\le(p-2)q(R)$ by the same concentration bound. Since $1+2a=M+d$, the increase is at least
  $$R-q(1+2R)-(p-2)q(R)+(p-3)(q(N)-q(d))\ge 2R/(p+2).$$
  Equality requires $R=0$.

The one-letter case has zero slack. Induction gives $g_m\ge0$. For order at least two, a zero forces the suffix to be constant. A corner has positive gap, while $ij^{n-1}$ with $i\ne j$ has zero gap by the recurrence. This proves the classification. The key declarations are `lead`, `trail`, `slack_growth`, `almost` and `zero_class`.

## Partial hypercombs

The two states $A,B$ record sets omitting or containing the current last spine vertex. Initially $A=1+a_0z$ and $B=z$. For a new edge with $b$ private vertices and a tooth with $a$ private vertices,

$$A'=(1+az)((1+bz)A+B),\qquad B'=zA.$$

If the new spine vertex is selected, the previous vertex and the two new private blocks must be empty. Otherwise the tooth can contribute one vertex, and the spine block can contribute one exactly when the old terminal vertex is unselected. This derives the recurrence from the two edge tests. The desired polynomial is $A+B$.

### A single estimate for every step

Real coefficients and constant term one reduce the exclusion of zeros to $z\ne0$ in the upper half-plane with $2\operatorname{Re} z\ge-|z|$. Write $z=w^2$, $w=x+iy$, $x>0$, $y\ge0$, $y^2\le3x^2$. Put $L=7+2i$, $U=1+aw^2$ and $K=L^2/U$. The following three bounds hold for $a\ge0$ and $b\ge1$.

1. $45\operatorname{Re}U+28\operatorname{Im}U\ge45$, using $45(x^2-y^2)+56xy=(7x-4y)(6x+11y)+(3x^2-y^2)+3xy\ge0$. Hence $U\ne0$. We get $|K|-\operatorname{Re}K\le(53|U|-45)/|U|^2<18$ since $18t^2-53t+45>0$.
2. $|U|^2\operatorname{Re}(Lw/U)=7x-2y+a|w|^2(7x+2y)>0$.
3. $\operatorname{Re}((L/w)(1+bw^2))$ is at least $(7x+2y)/(x^2+y^2)+7x-2y>6$ by the arithmetic-geometric mean inequality and $40x^2>13y^2$.

Maintain $A\ne0$, $A+B\ne0$ and $\operatorname{Re}((L/w)B/A)>-3$. The first two estimates start the induction. Put $R=(L/w)(1+bw^2+B/A)$, so $\operatorname{Re}R>3$. Then $A'=UA(w/L)R$ and $A'+B'=UA(w/L)(R+Lw/U)$ are nonzero. The updated ratio is $K/R$, with

$$2\operatorname{Re}R\operatorname{Re}(K/R)=\operatorname{Re}K+\operatorname{Re}(\overline R K/R)\ge\operatorname{Re}K-|K|>-18.$$

This preserves the invariant with independently varying weights. The Lean proof uses `transfer_inv` and `comb_sector`.

### Coefficients and exact support

Negative real roots give positive linear factors. A conjugate pair gives a quadratic with coefficients $|z|^2,-2\operatorname{Re}z,1$. The sector bound makes the middle coefficient squared strictly larger than the product of its neighbors. Convolution preserves strict log-concavity on positive interval supports. In the two-row minor expansion for the convolution, all terms are nonnegative. Choosing an in-support split of the index gives a strictly positive product of adjacent minors. See `sector_good` and `comb_strict`.

For a nonempty spine every vertex belongs to at least one edge, so a strong independent set has at most as many vertices as there are edges. Choosing a private vertex in every edge attains this bound. The explicit witnesses and upper bound are `choosePrivate` and `selectionBound`. Together with positivity and the first non-increasing pair of coefficients, these give `partial_statement`.
