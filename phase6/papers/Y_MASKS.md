# Limits of translated reference tables and partial-rank arguments

审查稿 · Working paper　[Y · 部分矩阵与参考表的障碍](../units/Y.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Audit draft Y, collecting [Ct1–6](../source/CATALOGUES.md) and [Mk1–5](../source/MASKS.md). Prerequisites are the deliberately separate results [X](X_LIFT.md), [J](J_HONEST.md) and [Q](Q_AFFINE.md). These are obstructions to specific proof strategies.*

## 1. A reference family can be easy to recognize

A topologically ordered single-output Boolean DAG has $n$ vertices and $M$ table bits. Write $y_v=D_v(y_{P(v)})$. A local table normalized at its actual tuple is $u\mapsto D_v(y_P\oplus u)\oplus y_v$. Fix allowed normalized functions at each vertex. Let $\mathrm{Ref}_e$ consist of full tables with output $e$ satisfying these catalogues.

For one fixed zero-preserving function $f$ per vertex, the local candidates $(a,b)$ for which $D(u)=f(a\oplus u)\oplus b$ form either the empty set or a coset of the stabilizer of $f$ under translations and output flips. At all vertices, membership and output $y_t=e$ are therefore a linear system over $\mathbb F_2$ with fixed left side. At a $k$-parent vertex test all $2^{k+1}$ candidates against its $2^k$ bits and decode the right sides by balanced ORs, rejecting empty candidates. This costs polynomial size in $M$ and depth $O(\log M)$. Use a fixed basis of the left nullspace for the consistency checks by balanced parity. Every solution assigns the genuine labels because $D(a)=b$ and evaluation is unique. Expanding a fan-in-two circuit of this depth gives a polynomial formula. Wiring true and false continuations through its subformulas gives a polynomial deterministic program. These bounds are nonuniform. Complementing $\mathrm{Ref}_0$ separates all positives from the reference negatives of J. A polynomial union of such families still has a small formula.

More generally the normalized translates $f^{[a]}(u)=f(u\oplus a)\oplus f(a)$ form an action. Let $H$ be the stabilizer. The restriction of $f$ to $H$ is linear since $f(x+h)=f(x)+f(h)$. If the catalogue selects at most three elements of this orbit, allowed translations form a union $U$ of at most three $H$-cosets. Subtract a linear extension of $f|_H$. The remainder is constant on each coset and the selected points in the binary quotient are affinely independent. Interpolate and pull back. Thus on $U$ one has $f(a)=\lambda a+c$. For $D(u)=f(u+p)+q$ this gives $D(a)=\lambda a+c+q+\lambda p$ on $p+U$. With one orbit per vertex the triangular system has fixed slopes, so solve by fixed linear combinations, then recheck all memberships and the target. With several possible orbits selected by the input the matrix now depends on the input. Squaring gives polynomial size and $O(\log^2 M)$ depth, without the polynomial formula consequence.

For two parents nonlinear zero-preserving functions are $ab+\alpha a+\beta b$, all four in one orbit. Forbidding any one of them at each internal vertex gives the preceding formula even with exponentially many translation choices. Allowing all four admits NAND circuits. A fixed universal interpreter can gate all possible earlier sources by selection bits and combine by balanced ORs, simulating everything by NAND with a separate constant-one source for unary negation. Collect unused branches by identity circuitry. This is polynomial size and logspace indexable, hence gives P-complete families by circuit value for either prescribed final answer. This contrast does not prove a complexity-class separation. For $r$ known exception vertices guess their outputs, solve the rest, and verify, at cost $2^r M^{O(1)}$. With unknown locations multiply the polynomial by at most $\sum_{j\le r}2^j\binom nj$.

## 2. Small certificates with high joint degree

The reference circuit in J can use only zero-preserving nonlinear binary gates with distinct parents, apart from sources. Express each fixed-arity zero-preserving function by exact true patterns, starting each term at a positive literal, then using $a\wedge b$ or $a\wedge\neg b$ and finally OR. Supply independent zero sources and copies by OR with zero. Collect extra outputs by AND along a zero chain, then OR with the answer. With fresh copies all physical predecessors are distinct. Substitution on the ternary assignment still uses only the immediate old parents within each local computation. This costs constant factors.

Each nonlinear two-input table has a unique minority address. Translation from a single fixed reference is decoded by XORing the observed and reference minority addresses and values. Check the unique minority condition, wire agreement of the two decoded labels, and output. Each check uses at most eight physical bits, so forbidden local assignments give a width-eight CNF of linear size for $P_e=1_{\mathrm{Ref}_e}$. A deterministic linear-state program checks it clause by clause.

Put $R=n/\log^{12}n$, $k=\lfloor cR/\log\log n\rfloor$. The following are two distinct total functions.

* $\neg P_0$ is a width-eight DNF, so one can guess a term and test at most eight cells. Yet every correct program with $\log(S+2)\le c_0\sqrt R$ has positive path cover degree $a_x>k$ for all but $2^{-\Omega(R)}$ of the actual output-one labels. All their completions are accepted and J §7 uses only reference negatives on the other side.
* $P_1$ has false certificates of at most eight cells. Every such small correct program has $b_y>k$ and hence $\tau_y>k$ for all but the same exceptional order of output-zero labels. Here all their completions are rejected and J needs only reference positives. In the clause checker a closed cut for a false input can include all earlier states and only the reachable portion of a falsified clause, excluding later states, with rejecting states terminal. Its condition uses at most that clause.

Thus small individual certificates do not control the degree needed across completions, and high degree in every small implementation is compatible with linear state complexity.

## 3. Formula separators and masks

For a partially specified matrix use the minimum rank over all completions over a given field. If a formula separates every row input from every column input, its communication protocol partitions their product by leaves. Each leaf specifies the location and direction of a difference. Restrict an optimal completion of that difference rectangle to the leaf and zero extend. Summing gives a completion of the whole matrix with rank at most the number of leaves times the largest local minimum rank. Section 1 therefore obstructs any such superpolynomial ratio with one side in the reference catalogue, even when some entries are unspecified. Compare [Razborov, Theorem 2 and Corollary 2](https://people.cs.uchicago.edu/~razborov/files/sub.pdf#page=6) for the distinct complete-matrix obstruction.

Now rows and columns are full tables $D,E$ with labels $x,y$ and opposite output. For a DAG of maximum indegree $d$ let $\nu$ be the undirected maximum matching size and set
$$
 \mathcal K_r=\{U\subseteq[n]:\forall A\subseteq U,\quad |(N^+(A)\setminus A)\cap U|\le r\}.
$$
Here $N^+$ denotes out-neighbors. $\mathcal K_0$ is the family of independent sets, of size $I$.

**Common actual entries.** If all differing cells of each specified pair are actual for both parties, the rank of an optimal completion is at most $I$ over every field, for arbitrary specified values. Indeed for a fixed row the set $F$ of differing gates is independent, since differing gates have equal parent patterns and unequal answers. The row and $F$ determine the column by flipping just those actual cells. Writing $\pi_v$ for the parity of all cells at gate $v$, the bit $1_{v\in F}$ is $\pi_v(E)$ or $1-\pi_v(E)$ according to the fixed row. Interpolate the row as a function on independent sets using the basis $1_{A\subseteq F}$ for independent $A$. The evaluation matrix is unit triangular in size order. Expansion gives only the common $I$ column monomials, proving the claim.

Allowing $a$ additional differing cells gives at most $L=I\sum_{j\le a}\binom Mj$ specified columns per row. A completion of rank at most $L+M+1$ exists. Assign each column a random binary vector of that dimension, interpreted in the field. A $j$-dimensional subspace has at most $2^j$ binary points by injective projection onto $j$ coordinates. The probability the columns prescribed in any one row are dependent is below $2^{-M-1}$ by sequential exposure. Union bound over at most $2^M$ rows and interpolate each by a linear form.

**One-sided exceptions.** Suppose specified values have the form $W(D,y)$ and, separately for each specified pair, at most $r$ vertices have
$$
             x_{P(v)}\ne y_{P(v)}\quad\text{and}\quad D_v(y_{P(v)})\ne y_v .
$$
Then the minimum rank is at most $|\mathcal K_r|$. A sum of $h$ such weights each times a column factor costs at most $h|\mathcal K_r|$. For fixed $D$ expand a multilinear extension in $z_v=[x_v\ne y_v]$. Let $f_v(z_P)=[D_v(x_P\oplus z_P)\ne x_v]$ as a multilinear polynomial. For a support $U\notin\mathcal K_r$, choose $A\subseteq U$, $B\subseteq U\setminus A$ of size $r+1$ for $B$, each member of $B$ having a parent in $A$. On specified pairs,
$$
         \prod_{i\in U\setminus B}z_i\ \prod_{v\in B}(z_v-f_v(z_P))=0 .
$$
Indeed a nonzero first factor triggers all the parent differences and at least one vertex is not exceptional. In the order comparing the largest different index, $z^U$ has coefficient one and every other term is smaller. The latest replaced vertex cannot be reintroduced by earlier parent polynomials. Reduce powers, eliminate downwards, then replace $z_i$ by $y_i$ or $1-y_i$. Downward closure gives the required common column span. It is essential to keep the triggering parents outside $B$. For a three-vertex chain with zero source, copy and constant zero, the last two exceptions would respectively require $z_2=0$ and $z_2=1$. With one exception all eight labels are allowed before fixing the output. The putative seven-term row basis from allowing the same vertices as triggers and replacements is insufficient.

## 4. What the rank comparison excludes

If $U$ contains both ends of more than $r$ edges of a fixed maximum matching, their tails witness $U\notin\mathcal K_r$. Therefore
$$
 |\mathcal K_r|\le2^n\Pr[\mathrm{Bin}(\nu,1/4)\le r]
 \le2^n e^{-2\delta^2\nu}\qquad(r\le(1/4-\delta)\nu,\ 0<\delta<1/4).
$$
At zero the first bound is $2^n(3/4)^\nu$.

Write $p$ for reversible visiting price. Then $p\le2\nu+d+1$. Keep the endpoints of a maximal matching as a permanent vertex cover in topological order. Each of its outside parents has its own parents already held, so at most $d$ temporary pebbles suffice, reversibly erasing them after placement. If the sink lies outside, visit it last.

Also $p=o(n)$ for fixed $d$. Let $b=\lceil\log_2 n\rceil$. Partition topological edge lengths into bands $[a,ab^2)$ with $a=b^{2j},\ ab^2\le n$. Some band contains $O_d(n\log\log n/\log n)$ edges by averaging. Mark their heads and the first $a$ positions of each consecutive block of $ab$ positions. Mark count is of the same order since $a\le n/b^2$. In the residual graph a path takes at most $n/(ab^2)$ long edges. Each stretch of shorter edges visits at most $ab$ positions because none crosses a deleted gap. Thus the maximum path length in vertices is at most $2n/b$. Permanently store marked vertices in topological order, computing remaining parents by recursion with at most $d+1$ additional pebbles per level, reversing the parent computations after each placement. Already stored vertices remain available. Visit the sink in the same manner if needed. This incurs no time bound.

Take $N=n-1$ and use the **numerical upper bound** $R(N,p-1)$ for a local rectangle in X §1. If $p\le\sqrt n$, the terms in a fixed-width multiple of $\sqrt N$ just below the center give $R=\Omega(2^N)$ by Stirling's estimate. Otherwise the largest included binomial term gives $\log_2 R\ge N-O(p^2/n)-O(\log n)=n-o(p)$ by the entropy lower bound. The matching estimate gives numerator at most $2^{n-\Omega_\delta(p)}$ in this latter case. Thus $|\mathcal K_r|/R(N,p-1)=O_{d,\delta}(1)$, tending to zero if $\nu$ grows. The quoted denominator is not a lower bound on actual local minimum ranks. A different local upper bound or mask can evade this particular calculation. In the general one-sided model even applicability of the old local estimate must be proved separately.

## 5. High transversals in an easy monotone problem

Use Q's padded total function, $R=m/\ell^{12}$, and a fixed good layout. Choose $y$ uniformly in $(\mathbb Z/8)^m$ and turn every active block of $b(y)$ fully on, leaving the others off and unused trailing bits on. This $Y$ is maximal negative. Active constant rows pin every value uniquely. Adding any new row violates it, and adding the other address rail makes a double rail.

On graph paths with positive support inside $Y$, take the sets of variables tested with both signs. They are nonempty by soundness and monotonicity. For each slot selection $J$ restrict to paths passing every fixed test after setting the nonselected slots to zero and fixing the address and trailing coordinates. Their free positive support must lie in $b(y)$. Take the union over **all** selections of these families of conflict sets. Each has size at most $b$ and uses only active blocks. Let $T$ be a minimum transversal of this union, chosen before randomizing $J$.

If $|T|\le D(q+1)/2$, with $q=\lfloor\epsilon R/\log(\ell+2)\rfloor$, then with probability at least half a random selection meets it at most $q$ times. Fix $J$ and such a $y$. Force the zeros of $b(y)$ and enumerate all assignments to the selected transversal positions. Release both signs on every other free bit. No accepting path remains, since it would give an unhit conflict set in the family. Use the reachable cut for each assignment.

Alice takes a short accepting path on the selected lift of $a(x)$ from Q. Choose Bob's cut according to these at most $q$ bits of $a(x)$. A crossing can only be a positive literal active in $a(x)$ and absent from $b(y)$. Fixed positions agree, transversal entries agree, and other free literals are released. Use the transcript argument of J §7 followed by Q's symbol refinement. To see the rank charge, for each transcript sum the indicators of the assignments choosing a cut in its column set, multiplied by its row membership indicator. For fixed $y$ these are degree at most $q$ in the $b$ common features $a(x)$ aside from the common row mask. The matrices sum to one. Their supports lie in the respective violated cylinders. All rows are retained, so Q's full-rank matrix bounds the fraction of such columns by
$$
 2^{O(\log^2(S+2)+\log(b+2))}
       \left(\sum_{i\le q}\binom bi\right)e^{-\Omega(R)} .
$$
Take $\epsilon$ and the constant in $\log(S+2)\le c\sqrt R$ small, average over $J$, and multiply by two. Outside probability $2^{-\Omega(R)}$, the transversal number is $\Omega(N/(\ell^{12}\log(\ell+2)))$. A maximal disjoint family of these short edges has union a transversal, so the matching number and fractional transversal number are at least that bound divided by $b=\Theta(m)$. Averaging over the sampler of Q adds only its stated bad-graph probability.

For a RELGEN restriction on $N$ vertices fix a good address layout at the same scale $m$. The fixed-address monotone computation has $O(m)$ gates. Use two disjoint generated pools of $\lfloor N/8\rfloor$ names each and $\lfloor N/(8b)\rfloor$ private result names for each data block. All independent triples with one argument per pool in order and result in that block form $\Theta(N^3/m)$ slots per block. Fixed unary implications OR these results to the input of the monotone circuit and fresh names implement each subsequent gate. Constants and gates fit for large $N$. The restricted problem has polynomial deterministic size by Q's space algorithm with fixed addresses. The same reasoning gives transversal lower bound $\Omega(N^3/(\ell^{12}\log(\ell+2)))$ and matching and fractional lower bounds divided by $m$. Paths counted have positive support inside the restricted negative and therefore also inside the maximal relation with the same closed set and every nonescaping triple present. The restricted program is not required to be correct on that enlarged input. We did not force the closure of each individual path's positive support to equal the entire closed set. This yields a limitation of inference from large transversals to program size, including on a nonempty monotone family.
