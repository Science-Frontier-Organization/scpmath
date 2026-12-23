# A Boolean branching program lower bound with a linear allowance of reread variables

审查稿 · Working paper　[C · 布尔语义只读一次的覆盖下界](../units/C.md) · [版本与勘误 · Edition notes](../EDITION.md)

Independent research manuscript, 22 December 2026. **Evidence C.** The proof below awaits independent checking. Priority has not been settled. The argument does not separate P from NL.

## Abstract

We exhibit a Boolean function computable in deterministic logspace and by logspace-uniform constant-depth polynomial-size circuits with parity gates. On the uniform distribution over its positive inputs, a sound nondeterministic branching program with at most exponentially many states, for a sufficiently small positive exponent, has exponentially small probability of possessing an accepting computation that rereads only a small linear number of distinct input bits. The number of visits to each such bit is arbitrary. In particular one gets exponential lower bounds for Boolean semantic read-once computation and for existential accepting time at most $(1+c)N$, with an absolute $c>0$. A weighted dimension argument bounds the information in a privately recognizable partial assignment. We apply it simultaneously to four quarters and to slightly shortened pairs of quarters. One balanced cut alone would not suffice.

## 1. Model and statement

A program is a finite directed graph with specified source and target. An edge is free or labeled by one Boolean literal. A computation is a finite walk using only free edges and true literals. Multiple initial or terminal vertices can be handled with two new vertices. We count vertices, including branching vertices. Programs need not be uniform or acyclic. Soundness for f means that no computation reaches the target on a negative input. An ordinary correct program is sound and accepts every positive. Write $R(w)$ for the number of **distinct** input coordinates probed at least twice on w. This is a reread measure independent of polarity. It differs from the number of negative tests.

**Theorem 1.** There exist absolute constants $a,c,b>0$ and a family $f_N$ of Boolean functions in deterministic logspace, also in logspace-uniform $\mathsf{AC}^0[2]$, with the following properties at every sufficiently large length N.

1. Every input at distance one from a positive input is negative. The uniform positive distribution is exactly samplable in polynomial time.
2. For every sound program on N bits with at most $2^{aN}$ vertices,
$$
 \Pr_{z\ \mathrm{uniform\ on}\ f_N^{-1}(1)}
 [\exists\text{ accepting walk }w\text{ on }z\text{ with }R(w)\le cN]
 \le 2^{-bN}.
\tag{1}
$$

All N bits, including the coefficients in the construction, are charged. In particular a program giving every positive input even one accepting computation of length at most $(1+c)N$ literal tests must have more than $2^{aN}$ vertices. Indeed every accepting walk reads every bit by sensitivity, and each reread coordinate contributes at least one additional test. This also applies if every consistent accepting path is read-once. Inconsistent graph paths are completely unrestricted. Free edges can implement guesses. Under a convention counting only testing vertices, one may bypass chains of guessing vertices by connecting attainable next tests with the corresponding literal edges and allowing free termination. This changes the vertex bound by at most the addition of endpoint vertices.

[Cook, Edmonds, Medabalimi and Pitassi (ICALP 2016), §§3–5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.36/LIPIcs.ICALP.2016.36.pdf#page=6) proved a ternary lower bound and gave an obstruction for a single Boolean bottleneck. We use their general strategy of avoiding embedded rectangles with a field polynomial. They also use the fact that compatible splices of full read-once computations on a sensitive function cannot miss a variable. The Boolean argument here replaces the loss in choosing common red and white sets by a dimension bound and a simultaneous analysis of several cuts. See also [Jukna's account of the problem](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html). Earlier multivalued time bounds, including [Jukna's universal code theorem](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf#page=2), must be compared with care about free description bits, semantic time and the alphabet.

## 2. A dimension bound for privately recognizable classes

Logs are to base two. Let $D\subseteq\{0,1\}^n$ be partitioned into labels $D_i$. Suppose that for each label there is a polynomial $p_i$ of degree at most q which equals 1 on $D_i$ and 0 elsewhere in D. Its values off D are arbitrary. A conjunction specifying q bits is a special case. In that case a label is said to be private on D when every point of D matching its pattern has that label.

**Lemma 2.** If $0<t<1$ and $s=\log(1+t)$, then
$$
 t^q\sum_i |D_i|^s \le (1+t)^n .
\tag{2}
$$
For $0<\tau\le1$ and $0\le q\le n$, the total number of points in classes of size at most $2^{n-2q-\tau n}$ is bounded by
$$
 2^{(1-\tau^2/16)n}.
\tag{3}
$$

*Proof.* Work over the reals, or any fixed field. Let $h_k(E)$ denote the dimension of the restrictions to E of polynomials of degree at most k, with $h_k=0$ for negative k. Put
$$
 W(E)=(1-t)\sum_{k\ge0}h_k(E)t^k .
$$
This is a finite polynomial in t after taking first differences, since every function on the cube is represented in degree at most n. On the full cube the squarefree monomials give $W=(1+t)^n$. For any E one has
$$
 |E|^s\le W(E)\le (1+t)^n .
\tag{4}
$$
For the lower bound slice on one coordinate, placing the larger section first. Restriction to it has rank $h_k(E_0)$ and the kernel has dimension at least $h_{k-1}(E_1)$ by multiplying by the indicator of the other section. Induction gives $W(E)\ge W(E_0)+tW(E_1)\ge A^s+tB^s$ for $A=|E_0|\ge B=|E_1|$. This is at least $(A+B)^s$ because $(1-u)^s+t u^s$ is concave on $[0,1/2]$ and equals 1 at both ends. Empty sets and dimension zero start the induction.

For each i extend a basis of degree at most $k-q$ on $D_i$ to polynomials of that degree and multiply by $p_i$. Their restrictions to D are independent across the separate classes, by evaluating on each class. Thus
$h_k(D)\ge\sum_i h_{k-q}(D_i)$ and $W(D)\ge t^q\sum_i W(D_i)$. This proves (2).

Take $u=\tau/8$, $s=1-u$, $t=2^{1-u}-1$. For $0\le u\le1/8$,
$\log(1/t)\le 2u+4u^2$. The left side starts at 0 with derivative 2 and its second derivative $(\ln 2)2^{1-u}/(2^{1-u}-1)^2$ is less than 8 throughout. Summing $|D_i|=|D_i|^s |D_i|^u$ over the small classes and using (2) gives an exponent at most
$$
 (1-u)n+(2u+4u^2)q+u(n-2q-\tau n)
 \le n+(4u^2-u\tau)n=(1-\tau^2/16)n.
$$
This proves (3). $\square$

The factor 2 in this form of the bound is sharp. On the words with exactly q ones among the first $2q$ positions, label a word by those q one positions. Every label is private there and all classes have size $2^{n-2q}$. This also illustrates why a single balanced cut can be misleading.

## 3. Eight segments

For an integer $r\ge2$, a forbidden rectangle consists of r distinct assignments on one group of coordinates, r distinct assignments on a disjoint group and one fixed assignment elsewhere, with all $r^2$ resulting words positive. The groups may partition the whole coordinate set. No balance is imposed. Sensitivity below means that every one-bit neighbor of a positive is negative.

Fix constants
$$
 \gamma=2^{-40},\qquad d=\gamma^2/16=2^{-84},\qquad \eta=2^{-28}.
$$

**Lemma 3.** Let n be a sufficiently large multiple of four, with r fixed. For a sound program on a sensitive, rectangle-free problem as above, select one accepting computation per word of a set D of positives. Each selected computation tests each of the n variables exactly once. Split each computation into four quarters of $n/4$ tests and split off the first $g=\lceil\gamma n\rceil$ tests of each quarter as a short segment. If the seven internal endpoint states are common to all selected computations, then
$$
 |D|<2^{(1-d/2)n}.
\tag{5}
$$
Other computations may be longer. A free edge at a cut can be assigned to either adjacent segment, once and for all on the selected computation.

*Proof.* For a union I of segments, let $U_I(z)$ be its set of tested coordinates on the selected computation for z and let $P_I(z)$ be the pair consisting of this support and the values there. Positions in the segments can be in any order.

**Privacy.** The label $P_I$ is private on D at cost $|U_I|$. If $z'$ matches $P_I(z)$, replace the I segments of the computation of $z'$ by those of z. The common endpoints give an accepting walk on $z'$ with exactly n tests. No coordinate can be missed, by sensitivity and soundness. The unchanged segments of $z'$ test precisely the complement of $U_I(z')$, so $U_I(z)=U_I(z')$ and the assignments agree there. This proves the assertion. It does not say that a chosen order of reading or a path inside a segment is uniquely determined.

**Complementary values.** For fixed I and U, let $\mathcal V_I(U)$ be the set of assignments on U furnished by words of D for which $U_I=U$. Whenever this set is nonempty,
$$
 \mathcal V_I(U)\times\mathcal V_{I^c}(\bar U)\ \subseteq\ f^{-1}(1).
\tag{6}
$$
Indeed take the two sets of segments from the two respective computations. The assignments are on disjoint sets, so the concatenation is consistent. No closure of the arbitrarily selected representatives under splicing is needed. It follows that one of the two sets in (6) has fewer than r elements.

Suppose (5) fails. Denote the supports of the four quarters by A,B,C,D' to distinguish the last one from the input family D. For each of the six pairs of quarters choose the union of its segments excluding the short segment of the earlier quarter in that pair. Call the resulting union I a shortened pair. It has $q=n/2-g$ tests. Apply (3) with $\tau=\gamma$ to the labels from all six shortened pairs and also to the labels of the single quarters A and B. Drop points in any small class **as calculated in D**. At most $8\cdot2^{(1-d)n}$ points have been dropped. The remaining set E has size at least $2^{(1-d)n}$ for sufficiently large n. We record two consequences.

* The distinct supports A occurring in E number at most $2^{(1/2+\gamma)n}$, and likewise for B. Each surviving quarter label had more than $2^{(1/2-\gamma)n}$ points in D, and the number of supports is no greater than the number of labels.
* For each of the three half supports $A\cup B,A\cup C,B\cup C$, each fixed value occurs on at most $2^{\eta n}$ words of E. To see this, consider a shortened pair I on a word of E. Its full labeled pattern was shared in D by more than $2^{2g-\gamma n}\ge 2^{\gamma n}\ge r$ words. They give distinct complementary assignments with complementary support. By (6), for this I and U there are fewer than r possible assignments on U. Now fix the half support. To specify the word on that half, specify the removed g positions within it, their values and one of these fewer than r possibilities for the rest. Do this also for the complementary half, using its own shortened pair. The number of words is at most
$$
 \left(\binom{n/2}g 2^g r\right)^2\le 2^{\eta n}.
\tag{7}
$$
The inequality follows from $\binom{n/2}g\le(en/(2g))^g$, $g/n\to \gamma$, and fixed r. In particular $2\gamma(\log(e/(2\gamma))+1)<\eta$.

The following counting argument shows these two consequences are incompatible. $\square$ (subject to Lemma 4 below)

## 4. A partition count

**Lemma 4.** There is no collection of $|E|\ge 2^{(1-d)n}$ labeled objects carrying partitions $A,B,C,D'$ of $[n]$ with the two consequences above for sufficiently large n.

*Proof.* Keep a subset of M objects, initially all of them. Keep also lists of eligible A and B supports of sizes L and R, initially their projections, and restrict the lists only as specified below. Each surviving object uses a pair from the lists. The ratio
$$
 Q=M/(LR)
$$
starts at least $2^{-(d+2\gamma)n}$. It can never exceed $2^{\eta n}$ by (7), since the pair $(A,B)$ determines $A\cup B$. We show how to increase Q by a factor of at least $1+1/512$ at a cost of retaining at least a $2^{-12}$ fraction of the objects in each step.

As long as $M\ge 2^{(1-2^{-10})n}$, there is a coordinate where under the uniform distribution on the current objects the chance of membership in A and the chance of membership in B are each at least $1/8$. For any one of the three half supports in (7), its largest probability is at most $2^{\eta n}/M$. Its entropy is therefore at least $(1-2^{-10}-\eta)n$. The sum of the n marginal entropies is at least this large. Since $1-H_2(v)\ge 2(v-1/2)^2$ by the second derivative of binary entropy, the fraction of coordinates with marginal outside $[1/2-1/12,1/2+1/12]$ is at most $72(2^{-10}+\eta)$. Three times this bound is less than 1. Choose a coordinate good for all three supports. There
$$
 \Pr[A]=(\Pr[A\cup B]+\Pr[A\cup C]-\Pr[B\cup C])/2\ \ge\ 1/8,
$$
and similarly for B. The equalities use the fact that the four parts are disjoint.

Let $u,v$ be the fractions of the two **lists** having a 1 at this coordinate. If $u<1/16$, retain just that portion of the first list and the objects using it. At least $1/8$ of the objects remain, so Q at least doubles. The same works for $v<1/16$. Otherwise the quadrant $(1,1)$ has list-product mass $uv\ge1/256$ but contains no object. Write $p_{ij}$ for the fractions of the objects in each of the three other quadrants and $w_{ij}$ for their fractions of the list product. Some quadrant satisfies both $p_{ij}\ge2^{-12}$ and $p_{ij}\ge(1+1/512)w_{ij}$. Otherwise
$$
 1\le 3\cdot2^{-12}+(1+1/512)(1-1/256)<1.
$$
Restrict the lists and objects to such a quadrant. Both resulting lists are nonempty, and Q changes by the factor $p_{ij}/w_{ij}$.

Perform $\lfloor2^{-14}n\rfloor$ steps. The count M stays above the required threshold since $d+12\cdot 2^{-14}<2^{-10}$. As $\log(1+1/512)>1/512$, the final lower bound on $\log Q$ exceeds $\eta n$ for large n. This contradicts its upper bound. $\square$

An elementary variant of the coordinate argument dispenses with entropy terminology. If at least $n/3$ positions of the same half support are biased by at least $1/12$, orient each in favor of its majority. The expected agreement fraction is at least $7/12$, so at least $1/11$ of objects agree in at least $13/24$ of those positions. The binary binomial bound gives at most $2^{n-(n/3)(1-H_2(13/24))}$ such supports. As $[1-H_2(13/24)]/3>2^{-10}+\eta$, this conflicts with the fiber bound. Thus fewer than a third of coordinates are bad for each half.

## 5. Arbitrary rereads on a small set

**Proposition 5.** There are absolute $\kappa,\lambda>0$ such that for each fixed $r\ge2$ and sufficiently large m the following holds. On any sensitive Boolean function on m bits with no forbidden rectangle of side r, the number of words with some accepting walk rereading at most $\kappa m$ distinct bits in a sound program with S vertices is at most
$$
 S^7\, 2^{(1-\lambda)m}.
\tag{8}
$$
The program may test some additional, already fixed bits without charge.

*Proof.* Choose one such computation per word. Record the set of its repeated coordinates and their common input values. The number of records is at most
$\sum_{i\le\kappa m}\binom mi 2^i\le2^{(H_2(\kappa)+\kappa)m}$ for $0<\kappa<1/2$. Fix these coordinates in each group. Also fix the values of up to three further coordinates chosen by a deterministic rule so the remaining dimension n is divisible by four. This costs a factor of at most eight. Sensitivity on free coordinates and the forbidden rectangle condition survive restrictions. Every chosen walk on its now free variables reads each exactly once. Tests of fixed bits may be bypassed as free edges if true or removed if false. No mixing argument changes those fixed values.

Record the seven endpoints and apply Lemma 3. Use $n\le m$, $n\ge (1-\kappa)m-3$. Choose $\kappa$ so small that $H_2(\kappa)+\kappa<d/8$. For example $\kappa=2^{-100}$ works by $H_2(\kappa)\le\kappa\log(e/\kappa)$. For sufficiently large m the factor eight is absorbed and (8) holds with $\lambda=d/4$. $\square$

## 6. An explicit total function and its uniform positive distribution

Let $\beta=\lambda/8$ and choose a fixed integer $r\ge 10/\beta$, setting $D_0=r^2$. For every large N choose the largest $m=2\cdot 3^k$ with $(D_0+1)m+1\le N$. Thus $N\le C_0 m$ where one can take $C_0=4(D_0+1)$. Put $\ell=\lceil\beta m\rceil$. Interpret $m$-bit strings as elements of
$$
 K=\mathbb F_2[T]/(T^{2\cdot3^k}+T^{3^k}+1).
$$
There are $D_0$ coefficient words $a_0,\ldots,a_{D_0-1}$, a word x, a bit b, and any remaining padding bits. The function accepts precisely when the low $\ell$ bits of
$$ P_a(x)=\sum_{j=0}^{D_0-1} a_j x^j $$
vanish and the parity of **all** N bits is even. For smaller N where the parameters do not fit use even parity. Thus sensitivity holds on the entire cube.

For completeness the trinomial really defines a field. Its roots have exact order $3^{k+1}$, by factoring $T^{3^{k+1}}-1$ and excluding the $3^k$-th roots. The multiplicative order of 2 modulo $3^{k+1}$ is $2\cdot3^k$. Indeed $4-1$ has 3-adic valuation 1 and cubing a number congruent to 1 modulo 3 increases that valuation of the difference from 1 by exactly one, by binomial expansion. The order divides $2\cdot 3^k$, is even, and cannot divide $2\cdot3^{k-1}$ for $k\ge1$. Thus a root has that many distinct iterated squarings, all roots of its minimal polynomial over the binary field. This is the full degree.

The function is computable in deterministic logspace. In fact, expand each term as the binary sum of products of at most $D_0$ input bits. Each monomial in T has exponent first reduced modulo $3^{k+1}$, then exponents $m\le h<3^{k+1}$ reduce by
$T^h=T^{h-m}+T^{h-3^k}$. These two new exponents are less than m. Output coordinates are parity gates over Boolean products with hardwired destinations. The final tests have constant additional depth. Enumerating the tuples of indices and their destinations with a fixed number of counters gives logspace uniformity and polynomial size. The constants in this proof are large. This construction is asymptotic.

A uniformly chosen coefficient tuple gives independent uniform values at any $D_0$ distinct points, by invertibility of a Vandermonde matrix. A candidate rectangle is specified by a partition into two coordinate groups and a fixed remainder, an assignment on that remainder, and r assignments on each group. There are at most $3^m 2^{(r+1)m}$ such specifications, even before removing duplicates. Each rectangle of r distinct values per side has $D_0$ distinct points. The probability that all have low $\ell$ bits zero is $2^{-\ell r^2}$. Call coefficients bad if the low-bit condition admits such a rectangle. Their probability is at most
$$
 3^m 2^{(r+1)m-\ell r^2}\le 2^{-3m}.
\tag{9}
$$
This is the low-degree polynomial construction used in the ternary argument cited above, here applied directly to binary words. For every good coefficient tuple and every fixed padding and b, the remaining function of x satisfies Proposition 5. The additional parity condition only removes positives.

A uniform full input is accepted with probability exactly $2^{-\ell-1}$. Given x and all nonconstant coefficients there is exactly one choice of the low $\ell$ bits of $a_0$ compatible with the first test, for any choice of its upper bits, and then exactly one choice of b. Sampling all free choices uniformly this way is an exact polynomial-time sampler for the full positive distribution.

Choose $c=\kappa/C_0$ and $a=\lambda/(28C_0)$. An accepting computation with $R\le cN$ uses at most $\kappa m$ repeated x-coordinates. On a uniform **unconditioned** word, summing (8) over fixed good descriptions, padding and b, then adding (9), bounds the probability of such a computation by
$$
 S^7 2^{-\lambda m}+2^{-3m}\le 2^{-3\lambda m/4}+2^{-3m}.
$$
Divide by $2^{-\ell-1}$ to condition on positives. For large m the result is at most $2^{-\lambda m/2}$, giving (1) for $b=\lambda/(2C_0)$ as a rate constant. This completes Theorem 1. $\square$

## 7. Scope

The result rules out even one short witness per accepted input at the stated rates. The program may have long unsuccessful paths, many distinct accepting walks, inconsistent paths that reuse variables, arbitrary cycles and unrestricted read order. The repeated bits may be chosen adaptively on each computation. The total function has polynomial-size ordinary deterministic programs by the logspace algorithm. No inference to an unrestricted size lower bound is available. In particular the time constant here is only slightly above one. A result for every fixed linear time coefficient, let alone polynomial time, would require additional ideas.

Further discussion and checks appear in [the multi-cut obstruction](CUT_CAPACITY.md) and the local review notes. Initial sketches are historical. This manuscript uses eight pieces, measures supports and values, and never assumes that compatible splicing preserves a preselected representative.
