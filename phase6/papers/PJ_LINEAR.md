# Affine feasibility and two-sided features for directed literal programs

审查稿 · Working paper　[PJ · 有向文字程序的仿射可行性](../units/PJ.md) · [版本与勘误 · Edition notes](../EDITION.md)

**PJ. Review draft.** This paper presents the earlier affine deductions. Evidence C unless otherwise specified. These are representation and comparison statements. No general state lower bound is claimed. No Lean proof of PJ.

## 1. Directed programs without a time index

Consider a finite directed graph with S states, a start s and target t, and any finite number e of parallel edges. The enabled condition of an edge is a Boolean literal or a constant. A word is accepted if there is a finite enabled path to t. We count states, irrespective of e. Write $M(z)$ for the weighted adjacency matrix, with the destination as row, the source as column, and one independent weight per edge. Sum over enabled edges, writing each positive or negative literal as $z_i$ or $1-z_i$. Thus
$$
 M(z)=M_0+\sum_i z_i M_i,\quad C_z=I-M(z),\quad
 g_z=e_t^{\mathsf T}C_z^{-1}e_s .
$$

**PJ1.** Over the rational function field in all edge weights over any base field, $C_z$ is invertible for every Boolean input z and $g_z\ne0$ exactly on accepted inputs. The same is achievable over any infinite field by choosing scalar weights once, or over a field of cardinality $q>2^{n+1}S$ for n input bits.

**Proof.** The determinant has constant term 1. In formal power series in the edge weights the inverse is $\sum_{j\ge0}M(z)^j$. With no accepting path its specified entry vanishes. Otherwise a shortest successful path is simple. Its monomial occurs in the least nonzero degree and with coefficient 1. Indeed, the directed edges of a simple path determine the traversal order starting from s. Parallel edges have separate variables. The case $s=t$ is given by the constant term. Multiplying all determinants and the accepted-input numerators from the adjugate gives a nonzero polynomial of total degree below $2^{n+1}S$. On a grid with more points in each coordinate than this degree it cannot vanish everywhere, by induction using the one-variable root bound. Over the rationals one can also use the common weight $1/(2e+2)$ on every edge. The resulting convergent geometric series has nonnegative entries and every enabled path has strictly positive weight. $\square$

**PJ2.** Partition the input bits between two parties X and Y. Over any of the valid fields above there are local affine subspaces of ambient dimension $2S+1$ with a unique intersection point for acceptance and empty intersection for rejection. There are also local linear subspaces in that dimension whose intersection is one-dimensional exactly for rejection and zero-dimensional for acceptance.

Write $M=A_X+B_Y$ by assigning constant edges to one party. In variables $(z,w,\lambda)$ impose
$$
 w=A_Xz,\qquad z-w-B_Y z=\lambda e_s.
$$
The equations are local. Before normalization the solution is the line with $z=\lambda C^{-1}e_s$ and $w=A_Xz$. Impose $z_t=1$ for the acceptance statement, or $z_t=0$ for the rejection statement. In the latter case also imposing $\lambda=1$ makes the representation affine with a unique point on rejection. Merely homogenizing the acceptance equation with a fresh variable would leave an unintended nonzero solution on rejection. The raw first suggestion to that effect is withdrawn.

For ordinary projective dimension, use the convention that the graph edge means a nonzero intersection. Over $K=\mathbb F_q$, any such representation in dimension d has communication rank at most $1+q^d$ over K. Sum the rank-one matrices indicating membership by both parties of each of the $q^d$ individual vectors. The result is 1 on zero-dimensional intersections and 0 on all others in K. Subtract from the all-ones matrix. The argument needs no promise on the dimension of nonzero intersections. By [Cy5](../source/CYCLES.md) the rejection function for the specified partition of the directed n-vertex connectivity problem has rank at least $(n-2)!$. Hence its projective dimension is $\Omega(n\log n)$ for any fixed finite field, with field-dependent constant, while the infinite-field representation above has dimension at most $2n+1$. The input has $\Theta(n^2)$ bits. This comparison does not imply superlinear growth in the number of input bits, and the field dependence is essential.

## 2. A common feature dimension

Restrict to a nonconstant Boolean function f on n bits. Use x for a negative word and y for a positive one. Define $b_K(f)$ as the least d allowing rows $u_x$ and columns $v_y$ of lengths at most d on their respective sides, and common rectangular matrices $D_i$ with
$$
  u_x\left(\sum_i(y_i-x_i)D_i\right)v_y=1
       \quad\text{for every such pair }(x,y).
 \tag{1}
$$
Both lengths are fixed over all examples but may differ from one another. Define $m_K(f)$ as the least maximum of the two matrix dimensions of a system
$$
 (P_0+\sum_i z_i P_i)v=t
 \tag{2}
$$
over K with fixed t, consistent exactly on the positive inputs. This notation is local. In particular it does not denote the total rank cost of a decomposition into input rectangles.

**PJ3.** In the fields of PJ1, $b_K(f)\le S$. Moreover for every field
$$
 b_K(f)=\min\{m_K(f),m_K(1-f)\},\qquad
 |m_K(f)-m_K(1-f)|\le1 .
$$

For the first assertion use $u_x=e_t^{\mathsf T}C_x^{-1}$, $v_y=C_y^{-1}e_s/g_y$, $D_i=M_i$. The inverse difference identity gives (1) because $g_x=0$. This removes the time expansion in the related [Xc4 calculation](../source/XOR_CUTS.md).

A solution to (2) for each positive and a separating row annihilating $P(x)$ but taking value 1 on t for each negative give (1) with $D_i=P_i$. The separating rows exist by completing a basis for the column space. The condition for an input to be negative is itself consistency of
$$
 P(z)^{\mathsf T}u=0,\qquad t^{\mathsf T}u=1,
$$
which increases the maximum dimension by at most one. Transposition and negation of the $D_i$ swap f and $1-f$ in (1). This proves one direction and the difference bound.

Conversely compress the rows of features into a spanning basis of their row span, and the columns into a basis of their column span, absorbing the two basis matrices into every $D_i$. Thus the matrix U with rows $u_x$ has full column rank and V with columns $v_y$ has full row rank. Put
$$
 T_y=(\sum_i y_iD_i)v_y,\quad W_x=u_x(\sum_i x_iD_i),\quad
 UT-WV=\mathbf1_X\mathbf1_Y^{\mathsf T}.
$$
At least one of $\mathbf1_X\in\operatorname{col}U$ and $\mathbf1_Y^{\mathsf T}\in\operatorname{row}V$ holds. Otherwise multiply the identity by a row annihilating U and a column annihilating V, normalized to take value 1 on the two constant vectors. This gives $0=1$.

In the first case write $Ut=\mathbf1_X$. Then $WV=U(T-t\mathbf1_Y^{\mathsf T})$. Multiply by a right inverse of V to get $W=UL$. Full column rank gives $T-LV=t\mathbf1_Y^{\mathsf T}$. Therefore $P(z)=\sum z_iD_i-L$ has a solution $v_y$ at each positive and is separated from t by $u_x$ at each negative. In the second case apply this first case to the transposed, sign-adjusted factorization for $1-f$. All dimensions are at most d. This proves PJ3.

For comparison, count individual columns in an ordinary literal span program, allowing free columns and charging them too. A program of size c gives (2) of maximum dimension at most c after discarding redundant ambient dimensions and multiplying each column by its availability indicator. The target belongs to the total column span since f has a positive. Conversely factor $P_i=A_iB_i$ with inner dimension $r_i=\operatorname{rank}P_i$. Use free columns for $v\mapsto(P_0v,(B_iv)_i)$, target $(t,0)$, and at each i two groups of $r_i$ columns. If $z_i=1$ enable $w\mapsto(A_iw,-w)$ in the top block and auxiliary block i. If $z_i=0$ enable $(0,-w)$ there. Other blocks are zero. The extra coordinates force $w=B_iv$ in each group. The cost is at most the number of columns of $P_0$ plus $2\sum r_i$. Counting only the largest dimension in (2) is therefore different from counting span-program vectors.

## 3. A finite-field stress test

**PJ4.** For $q=p^a$ with p prime,
$$
 b_{\mathbb F_q}(\mathrm{OR}_n)=\left\lceil n/(a(p-1))\right\rceil,\qquad
 b_K(\mathrm{OR}_n)=1\ \text{over infinite K}.
$$

The unique negative is zero. The rows $u_0D_i$ in $K^d$ have no nonempty subset summing to zero by (1). Over the finite field, expand them into $ad$ coordinates over the prime field. If $L_j$ are the coordinate forms, $\prod_{j=1}^{ad}(1-L_j^{p-1})$ is the indicator of the zero word on the Boolean cube. The unique multilinear form of this indicator is $\prod_i(1-z_i)$ of degree n. Multilinearization cannot increase degree. Thus $n\le ad(p-1)$. Conversely take up to $p-1$ copies of each prime-field basis vector of $\mathbb F_q^d$ and discard excess copies until n remain. Any nonempty sum has a nonzero coordinate. For each y choose a column giving pairing 1 with its nonzero row sum. Over an infinite field choose scalars iteratively avoiding the finitely many negatives of previous subset sums and zero. A single column suffices. Nonconstancy excludes dimension zero. The finite-field argument is the elementary zero-sum bound for elementary abelian groups. An OR with arbitrarily many labelled parallel edges needs only two states. This checks why the field proviso in PJ1 and PJ3 cannot be omitted.

## 4. Literature and audit priorities

The deterministic projective correspondence of Pudlák and Rödl is reviewed in [Dinesh et al., Theorem 2.1 and Proposition 2.2, p.4](https://arxiv.org/pdf/1604.07200#page=4). See also [Lokam, §6.2.2](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf#page=126) for affine dimension, [Jeffery, Lemma 4.6, p.27](https://theoryofcomputing.org/articles/v018a011/v018a011.pdf#page=27) for span-program features and [Pitassi and Robere](https://www.cs.toronto.edu/~toni/Papers/pr-stoc18.pdf#page=4) for rank measures. These sources do not establish priority for the above formulations. Check especially which function is represented by a homogeneous intersection, the sign in the resolvent identity, the side of each inverse of U or V, and the distinction between a rational-function extension and a fixed field of small size. No algorithm for finding an optimal factorization is asserted.

**中文说明。** 把所有可通行路线压进一个线性方程组，可以避免把同一个状态按时间复制许多份。方程有没有解，或者两组方程是否共享一个非零解，可以表达不同的计算问题。两种表达的真假方向必须分清。可用数字的种类也很重要，固定小数域上的表示可能更大。这个结果说明了哪些线性代数手段适用，未给一般程序的超多项式下界。
