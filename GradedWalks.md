# The first term of a graded return determinant

[Proof guide](Proofs.md) · [Related results](PRIOR_WORK.md) · [Kernel replay](Audit.lean)

Consider a walk alternating between two ordered populations. A two-step return has matrix $L=HH^{\mathsf T}$. How early can a determinant of the return moments become nonzero when visiting a large index is expensive? A single moment can repeat the cheapest index at every step. A determinant forces distinct indices at each cut. This changes the first possible degree from a linear count to a cubic one.

这里研究带分次权重的交替游走。行列式消去了同一截面重复使用指标的项。对线性分次，首个可能非零的次数是显式三次式，系数只用原矩阵的左上角子式和向下平移一行的子式。一般形式允许两个矩形矩阵不同，行、列取样时刻也可以分别跳阶。若输入子式非负，同一首项还给出与截断规模无关的下界，可用于排除无限返回序列的有理生成函数。

## 1. An explicit identity

Let $B$ be an $m\times n$ matrix over **any commutative ring**, with $m>0$. Index rows and columns from zero. Given any ring element $x$, set

$$
H_{ij}=x^{i+j+1}B_{ij},\qquad L=HH^{\mathsf T},\qquad \mu_j=(L^j)_{00}.
$$

For $0\le k\le\min(m,n)$ and $s\ge0$, define

$$
D_{k,s}=\det[\mu_{s+i+j}]_{0\le i,j<k},\quad
U_r=\det[B_{ij}]_{0\le i,j<r},\quad
V_r=\det[B_{i+1,j}]_{0\le i,j<r}.
$$

Only $V_r$ for $r<k$ are needed. Empty products and determinants are one. Put

$$
E_{k,s}=\frac{k(k-1)(4k+1)}{3}+2k^2s,\qquad
A_{k,s}=U_k^{2s}\left(\prod_{r=0}^{k-1}U_rV_r\right)^2.
$$

[`shifted_factorization`](HankelLead.lean) gives an element $z$ of the ring with

$$
\boxed{D_{k,s}=x^{E_{k,s}}(A_{k,s}+x^2z).}
$$

The fraction defining $E$ is exact integer division. In particular there is no division by 3 in the coefficient ring. [`shifted_coefficients`](HankelLead.lean) replaces $x$ by a polynomial indeterminate and proves the coefficient at $E$ is $A$, all lower coefficients vanish and the coefficient at $E+1$ vanishes. **Call $E$ the order only if $A\ne0$.** Neither nonsingularity nor positivity is needed for the identity.

For $k=2,s=0$ the determinant starts at degree 6 with coefficient $(B_{00}B_{10})^2$. For $k=3,s=1$ the degree is 44, and the coefficient is $(U_3 U_1 V_1 U_2 V_2)^2$. Both expressions stay the same when rows and columns are appended outside the indicated corner.

## 2. Independent gradings and skipped times

[`Steps.hankel_term`](GradedWalks.lean) works with rectangular arrays $C$ of size $m\times n$ and $D$ of size $n\times m$. Choose strictly increasing $a,b\colon\mathbb N\to\mathbb N$ with $a(0)=0$, and nonnegative integers $c,d$. Now use

$$
P_{ij}=x^{a(i)+b(j)+c}C_{ij},\qquad Q_{ji}=x^{b(j)+a(i)+d}D_{ji},\qquad L=PQ.
$$

A list $g=(g_0,\ldots,g_{k-1})$ of nonnegative gaps encodes the times $t_i(g)=i+\sum_{j=0}^i g_j$. Two lists $g,h$ give the minor with entries $\mu_{t_i(g)+t_j(h)}$. Write $A_r=\sum_{j<r}a(j)$ and $B_r=\sum_{j<r}b(j)$, using $B_r$ here for a sum of grades. Define

$$
w_r=r(c+d)+2(A_r+B_r),\quad
S_r=U_r(C)U_r(D),\quad J_r=V_r(C)U_r(D).
$$

For empty lists take $d_T=0$ and $F_T=1$, where $T$ denotes these two layers. For a nonempty list of length $k$, with tail $g'$, use the recursion

$$
d_T(g)=d_T(g')+w_{k-1}+g_0w_k,\qquad
F_T(g)=S_k^{g_0}J_{k-1}F_T(g').
$$

The reverse system $T^*$ exchanges $(C,D)$ for $(D^{\mathsf T},C^{\mathsf T})$ and swaps $c,d$. The same identity as in §1 holds with

$$
E=d_{T^*}(g)+d_T(h)+2A_k,\qquad A=F_{T^*}(g)F_T(h).
$$

In particular the general theorem keeps track of the two different shifted borders. Transposing one of the two original matrices without reversing the step order would give the wrong factors.

### Why the recursion works

1. Suppose every maximal minor of a tall $k$-column matrix $Y$, on rows $I$, is divisible by $x^{q+\sum_{i\in I}b(i)}$. Suppose also that the first $k$ rows attain a specified coefficient $v$ at that exponent with a remainder two powers higher. [`Front.through`](GradedWalks.lean) applies [Cauchy–Binet](Binet.lean) to $PY$.
2. A choice of inner rows $I$ pays $\sum_{i\in I} b(i)$ from each factor. The unique cheapest choice is $0,\ldots,k-1$. All other choices therefore cost at least **two** extra degrees. With output rows $J$, the first coefficient is $\det C[J,0\!:\!k]\,v$. The new common offset is $q+kc+2B_k$. Two layers give $w_k$.
3. The walk columns are $L^{t_i}e_0$. Inserting the time-zero column $e_0$ removes row zero on expansion. The other selected rows begin at one, which produces $V_{k-1}(C)$. Each skipped time acts on all $k$ columns and contributes $S_k$.
4. Pair the two walk matrices, using the transposed return on the left. One last Cauchy–Binet step contributes $2A_k$. With linear grades and $c=d=1$, $w_r=2r^2$. For consecutive times, the exponent is $4\sum_{r<k}r^2+2\sum_{r<k}r+2k^2s$, giving §1.

## 3. From a coefficient to a pointwise lower bound

For real inputs with every ordered minor nonnegative and $x\ge0$, [`Good.minor_bound` and `block_bound`](PositiveWalks.lean) give $D\ge x^E A$. This inequality needs its own argument. A sign condition on a leading coefficient alone would say nothing about the rest of a polynomial at a fixed positive $x$. Here each Cauchy–Binet sum has nonnegative summands, so the specified choice can be kept at every cut.

Let $B$ now be an infinite real array. Assume all its finite square sections are totally nonnegative, and $U_r,V_r>0$ for all $r$. For $x>0$, suppose the scaled entries satisfy

$$
0\le x^{i+j+1}B_{ij}\le M q^{i+j},\qquad M\ge0,\quad 0\le q<1.
$$

[`moments_converge`](ReturnSeries.lean) proves that for every fixed $j$ the finite return moments increase to a finite limit. In particular they are bounded by $(M^2/(1-q)^2)^j$. The determinant bound uses only the first $k$ rows and columns, so [`limit_bound`](InfiniteWalks.lean) passes it to the limit by continuity. Every shifted block has positive determinant.

[`no_window`](InfiniteWalks.lean) says a nonzero filter of length $k$ cannot annihilate $k$ successive outputs, at **any** starting index. Clearing a polynomial denominator would give just such a filter, by reversing the coefficients of that denominator. [`return_series_nonrational`](ReturnSeries.lean) proves directly in the formal power series ring that $Q\sum_{j\ge0}\mu_j z^j\ne P$ for all real polynomials $P,Q$ with $Q\ne0$.

## 4. A sufficient condition on the input moments

[`MomentInputs.lean`](MomentInputs.lean) calls a sequence $m_r$ admissible for positive quadrature if for every order $n$ it has a representation

$$
m_j=\sum_{\ell=0}^{n-1} w_\ell t_\ell^j\qquad(0\le j<2n),\qquad
0<t_0<\cdots<t_{n-1},\quad w_\ell>0 .
$$

The nodes and weights may depend on $n$. The generalized Vandermonde determinant is positive. The proof subtracts consecutive columns with the multiplier chosen to eliminate the first node. After factoring positive node differences, the new exponents range over disjoint intervals $[p_i,p_{i+1})$. Induction and Cauchy–Binet prove positivity for arbitrary Hankel minors of the input moments. Independent positive scales on the two sides preserve the signs.

In particular let $a=4i+1$, $b=4j+3$ and

$$
B_{ij}=\frac{\sqrt a}{a!}\frac{\sqrt b}{b!}m_{i+j}.
$$

If these input moments have positive quadratures and $m_r\le A(4r+3)!$ for a fixed $A\ge0$, [`odd_nonrational`](MomentInputs.lean) proves nonrationality for every $0<x<1/16$. Indeed $\sqrt{ab}\le a+b$ and the binomial bound give $B_{ij}\le A\,16^{i+j+1}$. Thus one may take $q=16x$ and $M=16Ax$. All these implications, including the envelope, are checked in Lean.

The statements concern discrete arrays and formal series. No identification with a continuum boundary problem, quadrature existence theorem for a given measure, or numerical error estimate is part of the formal claim. For the distinction between the specific formulas and classical results see the [scope review](PRIOR_WORK.md).
