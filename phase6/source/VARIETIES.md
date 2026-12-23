# What short compatible pieces imply over a field

审查稿 · Working paper　[Z · 短计算的代数覆盖](../units/Z.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. Evidence C for the reductions and obstructions, B for the application of an external correlation theorem. No priority claim. See the discovery record (omitted) including the initially unnecessary ambiguity hypothesis. This note treats ordinary signed nondeterminism. It proves neither a superpolynomial general size bound nor a linear-time lower bound with an arbitrarily large constant.

## Va1. The fixed sequence of states

Let a finite directed S-state branching program with source s and target t be sound for a Boolean function f on the n-bit cube. Edges are free or carry a single signed literal. Other input coordinates may have been fixed before the argument. Walks are finite, and a walk can repeat states, edges and variables. Consider the set W of words admitting an accepting walk partitioned into p consecutive pieces, piece i reading at most $u_i$ **distinct** data bits, with $p\ge 1$. We can instead use any subcollection of these words, with witnesses subject to additional restrictions. Set $u=\max_i u_i$. We use no assumption on other walks. Let $\mu$ be any nonnegative measure on the cube.

Choose one such walk and partition for each word to be counted. Group by the ordered list of internal cut states, at most $S^{p-1}$ choices. In a group G, collect in position i the set $T_i$ of all distinct consistent signed patterns read on its chosen pieces. A pattern specifies only data positions and their values. Remember one representative walk per pattern in that position. For $a\in T_i$ write
$$
 m_a(x)=\prod_{j\in\operatorname{dom}a,\ a_j=1} x_j
          \prod_{j\in\operatorname{dom}a,\ a_j=0} (1-x_j),
\quad
 D=\{x:\ (\forall i)(\exists a\in T_i)\ m_a(x)=1\}.
$$
Products over empty sets are one. Then $G\subseteq D\subseteq f^{-1}(1)$. Indeed the representatives of any terms true at x can be concatenated in order. No hybrid is required to meet the original qualifications. In particular a time or read restriction must not be imposed on hybrids without proof. We can select G with $\mu(G)\ge \mu(W)/S^{p-1}$.

If each positive word has no positive neighbor at Hamming distance one, then over every field
$$
 \operatorname{span}\{v_1\cdots v_p:v_i\in V_i\}
   =\{g:\ g=0\text{ off }D\},
 \qquad V_i=\operatorname{span}\{m_a:a\in T_i\}.
$$
All products vanish off D. At each point in D choose one matching monomial in each position. Their product fixes every coordinate by sensitivity and soundness, so it is precisely the point indicator. This assertion is about the linear span of the products, not the collection of single products.

## Va2. A large variety with one sign

Over the field of q elements there exist $P_i\in V_i$ of degree at most $u_i$ for which
$$
 Z=\{x:P_1(x)=\cdots=P_p(x)=1\}\ \subseteq\ D,\qquad
 \mu(Z)\ge q^{-p}\mu(D).
 \tag{1}
$$
Choose independent uniform coefficients for the generating terms in each sum. At fixed x, if any term in position i is true, condition on all coefficients there except the coefficient of one matching term. The value at x is uniform. Different positions use independent coefficients. If no term is true the value is zero. Summing the success probabilities over x proves (1). The terms and their representatives are fixed before any draw. No independence across input points is required. The same proof with $P_i\ne0$ gives $(1-1/q)^p$ in place of $q^{-p}$, at the cost of equations $P_i^{q-1}=1$ of degree at most $(q-1)u_i$.

An exact cover version over the binary field uses at most $\lceil 2^p(1+\ln |D|)\rceil$ systems for nonempty D. Greedily use (1) with counting measure on the as yet uncovered set. If p is large this statement is useful only when the cost of a system is low.

Write $\Lambda_f(u,p;\mu)$ for the largest mass of a common zero set on the cube of at most p binary polynomials of individual total degree at most u which lies inside $f^{-1}(1)$. The empty set is allowed. The preceding argument gives
$$
 \mu(W)\ \le\ S^{p-1}2^p\Lambda_f(u,p;\mu).
 \tag{2}
$$
For a fixed list of richer segment restrictions the equations can be restricted to the corresponding linear spans. If all words have small witnesses but their partitions have different width profiles, a common cap is enough. The argument also gives a partial-function statement when all chosen words belong to the yes side and the variety must merely avoid the no side.

## Va3. Genuine global unambiguity removes the sampling loss

Suppose at most K accepting **walks** exist on any input, with $1\le K<\infty$. Count walks by edge sequences, including choices of parallel edges. An accepting walk cannot repeat a state, since one could repeat the intervening cycle arbitrarily. Thus a concatenation at a prescribed list of states has a unique decomposition whenever it succeeds. Repeated successive entries in the list must be separated by empty pieces. We do not need to record cut times.

Let $c_i(x)=\sum_{a\in T_i}m_a(x)$ with integer coefficients. For $x\in D$, each $1\le c_i(x)\le K$. In fact $\prod_i c_i(x)\le K$, by injectivity of the concatenation of the representatives at x. Outside D some count vanishes, even if the other counts are arbitrarily large. Over any field of characteristic zero or greater than K,
$$
 D=\{x:\ \textstyle\prod_{j=1}^K(c_i(x)-j)=0\quad(1\le i\le p)\}.
$$
Each equation has degree at most $Ku_i$. For $K=1$ the result holds over every field, and (2) loses its factor $2^p$. Over the reals with $K=1$, the polynomial $1-\sum_i(c_i-1)^2$ equals one on D and is nonpositive off D. Bounded ambiguity for simple paths in a cyclic graph is different. So is a claim merely that every positive has a designated witness. We have made no inference that a pair of internal states has few feasible paths on x unless every other piece is simultaneously possible on x.

## Va4. What the known correlation estimate supplies

For a probability measure $\mu$ define $\rho_u=\max_{\deg P\le u}|\mathbb E_\mu(-1)^{f+P}|$ over binary polynomials. Then $\Lambda_f(u,p;\mu)\le \rho_u$. On a monochromatic variety the absolute signed mass equals its mass. Expand the indicator of each equation $Q_i=0$ as $(1+(-1)^{Q_i})/2$. The resulting average uses only sums of equations of degree at most u. This is the Fourier argument in [Golovnev–Kulikov–Williams, Circuit Depth Reductions, v4, §5, Lemma 5.4, p.22](https://arxiv.org/pdf/1811.04828v4#page=22), with a measure in place of uniform counting.

For $n=b\ell$, $\ell$ odd, let f be XOR of b majorities of disjoint $\ell$-bit blocks. By [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, v2, Theorem 1, p.2](https://arxiv.org/pdf/2609.28839v2#page=2), under the uniform distribution
$$
 \Pr[W]\le S^{p-1} 2^p (4u/\sqrt\ell)^b .
$$
The factor $2^p$ may be omitted for unambiguous acceptance. The v2 theorem is used with 4, not the smaller constant in the first binary-field version. At $\ell=64u^2+1$ the correlation term is at most $2^{-b}$. This bound is informative for a small number of short pieces. For time $kn$, the straightforward cutting gives $p=\lceil kn/u\rceil$. The exponent loss $b=O(n/u^2)$ cannot cover $p\log S$ at polynomial S. Indeed the displayed f has a deterministic short sequential scan. This comparison is a parameter check, not evidence that no other f can work.

For perspective, let $M=\sum_{j=0}^{\min(n,u)}\binom nj$. There are at most $2^{pM}$ lists of p equations over the binary field, allowing zero padding. A random Boolean function has no all-positive variety of cardinality at least $pM+t$ except with probability at most $2^{-t}$ by the union bound. This counting argument (compare Lemma 5.3 of the same depth-reductions paper) supplies no explicit P example. The variety-source and local-decision-tree questions in [Golovnev–Gurumukhani, 2026, §§2.4–2.5](https://arxiv.org/pdf/2609.22732) concern other parameters and restrictions. In particular the existence of an oblivious model lower bound does not impose a reading order on an NBP.

## Va5. A determinant obstruction to replacing total degree by degree in each block

Fix b disjoint input blocks. Suppose each $h_i$ on its own block is the sum over the binary field of the path products in an acyclic arithmetic branching program with at most w vertices and affine edge labels. There are distinct start and end vertices. We make no assumption that $h_i$ are identical. Define $H=\bigoplus_i h_i$. Put $a=w(w-1)/2$.

**Claim.** For each $c\in\{0,1\}$ the fiber $H=c$ is a disjoint union of at most $2^a$ varieties, defined by $a+1$ equations each, all of degree at most one **in each block** and total degree at most b. Under every probability distribution there exists a polynomial with these degree bounds having absolute correlation at least $2^{-a}$ with H.

**Proof.** Topologically order each program, padding to the same w vertices. Write $A_i$ for its strictly upper triangular adjacency matrix, adding parallel affine entries. Set $M_i=I+A_i+tE_{t_i,s_i}$ where $E$ has a single one, the row is the terminal vertex $t_i$ and the column the start $s_i$. In characteristic two
$$
 \det M_i=1+t h_i.
$$
Indeed the constant matrix in t has determinant one and inverse $\sum_{j=0}^{w-1}A_i^j$. Factoring it out leaves an identity plus a rank-one matrix whose linear coefficient in the determinant is the start-to-terminal entry of this inverse. Equivalently only cycles using the new return edge can contribute. This is the standard path-sum determinant construction. What we use next is the product of b such matrices.

Work modulo $t^2$ and write $\prod_i M_i=P+tQ$. Every entry of P and Q has degree at most one in each block, because each term takes just one entry from each matrix. The constant matrix P is upper unitriangular. Multiplicativity and the linear coefficient of the determinant at the identity give
$$
 1+tH=\det(P+tQ)=1+t\,\operatorname{tr}(P^{-1}Q) \pmod {t^2}.
$$
For each of the $2^a$ possible upper unitriangular binary matrices R impose the a strict upper entry equations $P=R$ and the single equation $\operatorname{tr}(R^{-1}Q)=c$. The latter uses a **fixed** R. Substituting a polynomial inverse in the equation would have lost the degree bound. This proves the fiber statement. For correlation, expand
$$
 1=\sum_R \mathbb E[(-1)^{H+\operatorname{tr}(R^{-1}Q)}\,1_{P=R}]
$$
in the Fourier expansion of the a entry equations. Each R contributes an average of $2^a$ signed correlations of allowed polynomials. By the triangle inequality some correlation has magnitude at least $2^{-a}$. No input independence was used. $\square$

Majority on an odd block of length $\ell$ uses at most $(\ell+1)(\ell+2)/2+1$ vertices by counting ones along one path per assignment, with affine edge labels $x_j,1-x_j$ and a final edge to the target for accepting counts. For fixed $\ell>16$ this contradicts a proposed bound $(4/\sqrt{\ell})^b$ for per-block degree one at all large b. It does not contradict the total-degree theorem. If the total degree is capped at $d\le b$, partition the b blocks into $\lceil b/d\rceil$ groups and apply the proof separately. The correlation lower bound becomes $2^{-a\lceil b/d\rceil}$ by conditioning all constant matrices and adding their trace terms. One never needs a shared auxiliary variable across coefficients after extracting the linear term.

The individual-block upper bound is also valid for any finite set of fixed-length Boolean functions by using their full decision trees as arithmetic programs. This gives a constant in b, with possibly poor dependence on block length. The construction says nothing by itself about whether each polynomial comes from a **family of feasible terms in a sound program**.

## Va6. A genuine unambiguous program exhibiting the same obstruction at fixed block size

For any fixed $\ell\ge1$ and any Boolean predicate of the multiset of b words of length $\ell$, there is a polynomial-size acyclic unambiguous program with the following properties.

* There are $2^\ell$ main intervals. In each interval at most one bit of any block is read.
* Every accepting walk tests exactly $b(2^\ell-1)$ data literals. In each block the j-th bit, indexed starting at one, is read exactly $2^{\ell-j}$ times. In particular, the two-bit case is semantic read twice and includes inner product modulo two.
* For every $1\le u\le b$ the intervals may be refined to $2^\ell\lceil b/u\rceil$ pieces of at most u probes, each still testing at most one bit per original block.

**Proof.** Guess a table $(d_v)_{v\in\{0,1\}^{\ell}}$ of nonnegative integers summing to b and satisfying the specified predicate. One free choice per such table suffices, so no auxiliary path multiplicities are introduced. For a proposed v define
$$
 d_{v,j}=\sum_{z:\ \text{first discrepancy of }z\text{ and }v\text{ is at }j}d_z,\qquad 1\le j\le\ell .
$$
Scan the blocks in order in the interval for v. On each block guess either a skip or an index j. For j test just that bit against $1-v_j$. Demand exactly $d_v$ skips and $d_{v,j}$ choices of j. For fixed $\ell$ the table, phase, block index and counters use polynomially many states even when unrolled by scan step.

On any accepting walk each actual occurrence of v has to be skipped in its interval. Thus its true count is at most $d_v$ for all v. Their sums coincide, forcing equality in every count. All skips are now forced. In the other blocks the guessed discrepancy is never earlier than the true first discrepancy. Their sums of indices agree by the prescribed counts, so they must agree block by block. Conversely the true table, skips and first discrepancies give a successful walk when the predicate holds. This proves both correctness and global uniqueness. For each actual block z there is exactly one v for which we skip, and exactly $2^{\ell-j}$ words v whose first discrepancy with z is at j. Cutting the scan into successive groups of at most u block positions proves the last assertion. $\square$

In particular if the predicate is the XOR of the b block majorities, a large variety from Va3 can have all three properties of one test per block per piece, unambiguous extension, and terms from real computations. A proposed exponential-in-b loss based only on these properties, uniform for every fixed $\ell$ and any fixed linear time constant, fails. The constant $2^\ell-1$ grows with $\ell$. The argument does not address time $kn$ when k is fixed first and $\ell$ can be chosen arbitrarily large in response. For an arbitrary table predicate the table enumeration can be nonuniform. For XOR of majorities or inner product the predicate and the counters are logspace uniform.

## Va7. Claims and checks

The obstruction is to the specific changes of degree and path hypotheses above. It does not prove impossibility of a general lower bound by algebraic methods. An approach that keeps only a single low-degree variety discards the compatibility of the original supports and the restrictions on repeated tests. Simultaneous variation in several blocks or several endpoint sequences may require those features. The determinant argument does not assume that a program over a field is an ordinary nondeterministic program. Va6 separately constructs one in the original Boolean model.

[Finite tests](scripts/audit_varieties.py) and [output](audit/varieties_results.json) cover binary random projections, sensitivity, exact counts in the unambiguous case, the matrix coefficient identity, blockwise degree and the counter program. See the script for bounds. The tests are evidence F only. The unambiguous counter argument and the determinant obstruction are local proofs C. No part of this file is asserted to have been formally verified.
