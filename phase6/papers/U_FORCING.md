# Forced segments, address probes and the limits of two-word cuts

审查稿 · Working paper　[U · 强制探测与同时切割的局限](../units/U.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review draft U. [Original address proof](../source/FORCING.md) and [capacity comparison](../source/CUT_CAPACITY.md). Logarithms are binary. The program is an arbitrary signed directed nondeterministic branching program with $S$ states. Neither a reading order nor an ambiguity bound is imposed.*

## 1. What a segment must do

For an accepting walk on a positive input $z$ of a sound program take any finite partition into consecutive segments. If flipping a set $D$ makes $z$ negative, at least one segment has endpoints $a,b$ such that **every** feasible walk from $a$ to $b$ on $z$ tests some member of $D$. Otherwise choose avoiding replacements for all segments and concatenate. They still work after the flip. Empty and longer replacements are allowed. Indeed at least one endpoint pair loses reachability under the flip. The converse implication from forced tests to lost reachability can fail because a flip can create new walks.

Consider
$$F(x,Y)=\bigwedge_{v=1}^m Y_{v,h_v(x)},\qquad x\in\{0,1\}^n,\quad h_v(x)\in[K].$$
All data cells are independent. On uniform $x$ and all-one $Y$, write $T$ for the number of **occurrences** of source queries, $E_v$ for the number of **distinct** cells of table $v$ queried outside its true address, and $E=\sum_v E_v$. Each true cell is forced between some pair of segment endpoints by its single flip. A segment from another input at the same endpoints also works at $x$ if it agrees on all source bits it reads, since both data arrays are all ones. Thus its own list of cells for every table forced there at $x$ must contain that table's true address at $x$.

## 2. Local addresses

Take $n=m$, $d=\lfloor\log m\rfloor$, $K=2^d$, $b=\lfloor m/d^5\rfloor$. There exists a bipartite graph of sources and tables with $d$ distinct ordered parents per table, left degree at most $8d$, and at most $3s$ edges induced by any $s\le2b$ vertices. Choose parents independently between tables and without replacement within a table. A union bound for high left degree is $m(e/8)^{8d}=o(1)$. For the density failure choose internal slots in the draws. Sampling without replacement gives at most the corresponding with-replacement upper bound
$$\sum_{s=1}^{2b}\binom{2m}s\binom{ds}{3s}(s/m)^{3s}
 \le\sum_{s=1}^{2b}\left[(2e^4/27)d^3(s/m)^2\right]^s=o(1).$$
The address is the ordered parent string. The graph can itself be a fixed field of a uniform problem decidable in L. This existence proof does not generate a uniform sequence of good graphs.

For each fixed $0<\alpha<1$ and sufficiently large $m$, any such graph and $\log(S+2)\le m^{1-\alpha/4}$ satisfy
$$
 \Pr_x[\exists\text{ acceptance with }T\le c md,\ E\le m2^{(1-\alpha)d}/8]\le2^{-\Omega_\alpha(m/d^7)}.
$$
Choose $\theta$ with $0<\theta<1/2$, $h_2(\theta)+\theta<\alpha/4$, then $c<\theta/100$. Select one qualifying walk per exceptional input and split it at most every $b$ source queries into $p\le1+T/b=O(d^6)$ segments. Assign each table a forcing segment. For segment $i$ with source set $A_i$ and $m_i$ assigned tables, partition those tables into batches of size at most $b$. The total incidences from $A_i$ to these tables are at most
$$3(\lceil m_i/b\rceil|A_i|+m_i)\le3(|A_i|+2m_i).$$
Summing gives at most $3(T+2m)$. For sufficiently large $m$ at most $m/8$ tables see more than $\theta d$ parents in their segment, and at most $m/8$ have $E_v>2^{(1-\alpha)d}$. Some segment has $\Omega(m/d^6)$ good tables. Greedily removing at most $8d^2$ tables for each choice yields exactly $j=\lfloor c'm/d^8\rfloor$ tables $J$ with pairwise disjoint parents for small fixed $c'>0$.

Record the endpoints, $J$, the parents read in this segment for each chosen table, and all source bits except those in the union $U$ of unread chosen parents. Thus $|U|\ge(1-\theta)dj$. A representative segment for each nonempty record works on every input of that record. Since all $J$ tables are forced on each of those inputs, each true address lies in its representative list of length at most $1+2^{(1-\alpha)d}$. The addresses determine all omitted bits. There is no need to encode the lists. The fraction is at most
$$
 S^2\binom mj\,2^{h_2(\theta)dj-(1-\theta)dj}
 (1+2^{(1-\alpha)d})^j.
$$
Both $\log S$ and $\log\binom mj=O(j\log d)$ are $o(dj)$, proving the estimate. Reading all true addresses directly gives $T=md,E=0$.

## 3. Dense linear addresses

Let $K=2^\ell$ with each address a binary linear map to $\ell$ bits. Assume every nonzero coefficient vector on output bits of at most $j$ tables induces a source form of weight at least $\delta n$. Put
$$
 D=j\ell+\log\binom mj,\quad r=\lceil(2\ln 2)(D+1)/\delta\rceil\le n/2,\qquad
 0<c\le\min(1/4,\delta/2).
$$
The probability of some feasible segment using at most $cn$ source probes and at most $A$ distinct data cells whose endpoints force at least $j$ true cells is at most
$$ 2S^2(1-2c)^{-r}\binom Aj K^{-j}. \tag{1}$$
For $A<j$ the event is impossible.

For each exceptional $x$ select a witness before drawing a uniform $r$-subset $U$ of source coordinates. With probability at least $(1-2c)^r$ this avoids the segment's queries by sampling without replacement. Conditional on avoidance, every required form still has at least $\delta n/2$ possible nonzero positions. Its restriction vanishes with probability at most $(1-\delta/2)^r$. A union bound over at most $\binom mj 2^{j\ell}$ vectors loses at most one half. On success every $j$-table address map has full rank on $U$ simultaneously.

In reverse fix such a $U$, the bits outside it and the endpoints. If a witnessing segment avoiding $U$ exists, select one representative, with table list lengths $L_v$. It works for every filling of $U$. For any filling with at least $j$ forced tables at these endpoints, their actual addresses must lie in its lists. Each $j$-tuple is jointly uniform under uniform filling by full rank. Even if the forced tables depend on the filling, a union bound gives
$$K^{-j}\sum_{|J|=j}\prod_{v\in J}L_v\le K^{-j}\binom Aj.$$
The last inequality permits any $j$ distinct cells. Sum over endpoints, average over the bits outside $U$ and the sets $U$, and divide by the forward success bound. This proves (1).

For a whole accepting walk at budgets $T_0,E_0$ split at most every $b=\lfloor cn\rfloor\ge1$ source probes. If
$$(j-1)(1+T_0/b)<m,$$
one segment forces at least $j$ tables. Apply (1) with $A=m+E_0$. Distinct cells are never added across segments.

## 4. Explicit parameter choice and an upper bound

Take $q=2^u$, $m=q^2$, $n=4q^2$, $\ell=4u$, $K=m^2$. For all $j\le q/2$ obtain $\delta=1/16$ simultaneously as follows. Use a binary basis of the field with $2^{4u}$ elements. Pick $m$ distinct $a_v$ and $q$ distinct $z_i$ in it. Interpret an output coefficient vector $\lambda$ as one field element per table and put $k=q/2$,
$$
 b_h=\sum_v\lambda_v a_v^h\quad(0\le h<k),\qquad p(z)=\sum_{h<k}b_h z^h.
$$
For each $p(z_i)$ split its binary coordinates into four $u$-bit blocks. Encode each block $w$ by the $q$ bits $(w\cdot t)_{t\in\mathbb F_2^u}$. Concatenation defines a binary linear $G$ with $n$ output bits. For nonzero $\lambda$ on at most $k$ tables the first rows on its support form an invertible Vandermonde matrix. Hence $p$ is nonzero, with at most $k-1$ roots. At least $q/2$ evaluations have a nonzero block, each such block producing $q/2$ ones. Thus weight is at least $q^2/4=n/16$. Take the binary transpose of $G$ as the address map. This uses no self-duality of a field basis. Enumerating monic polynomials and trial divisors of at most half the degree as in [S §3](S_PROMISE.md) supplies a logarithmic-space field representation. Computing a column on a unit vector suffices to recover each coefficient. Accumulating an address and then checking its cell sequentially puts this total problem in L, with malformed lengths rejected.

Fix $0<\alpha<1$. For $2\le j\le q/2$ and $\log(S+2)\le(\alpha/16)j\log m$,
$$
 \Pr_x[\exists\text{ acceptance with }T\le c_1nm/j,\ E\le m^{2-\alpha}]
 \le 2^{-(\alpha/2)j\log m}.
$$
Indeed $r=O(j\log m)=o(n)$. Choose $c$ small enough that $r\log(1/(1-2c))\le(\alpha/8)j\log m$, then take $c_1=c/8$ and $b\ge cn/2$. The segment condition holds and $\binom{m+\lfloor m^{2-\alpha}\rfloor}jK^{-j}\le(2e m^{-\alpha}/j)^j$ gives the estimate for large $m$. Conversely computing $j$ addresses per source scan with hardwired coefficients uses $O(j\log m)$ state bits, $O(nm/j)$ source reads and no extra probes. Space here means the logarithm of the number of states. The full length is $n+m^3$. With no bound on extra probes one can scan the all-one data first and accept there without reading the source, using a general algorithm otherwise. The tradeoff gives no superlinear time bound in total input length.

## 5. The simultaneous two-word cut test

For a fixed number $p$ of parts, let $\lambda$ be a rational probability vector, $n$ compatible with the denominators. Color each binary word $x$ by a map $a_x:[n]\to[p]$ with counts $n\lambda_i$. For a cut $I$ write $I(x)=\{j:a_x(j)\in I\}$. For a fixed finite nonempty cut family require for **every ordered pair** of distinct words and every cut a position $j\in I(x)\setminus I(y)$ with $x_j\ne y_j$. The largest family size $M_n$ satisfies
$$
 \lim\frac{\log M_n}{n}=\min_I h_2\left(\sum_{i\in I}\lambda_i\right).
$$
This specializes the fixed-type directed capacity theorem of [Gargano, Körner and Vaccaro](https://doi.org/10.1016/0097-3165(94)90108-2), see [the later exposition, Theorem 13](https://www.renyi.hu/~simonyi/permcapori.pdf#page=10). We include the finite argument for this application.

For each cut the set $I(x)$ determines $x$, giving the upper bound by its binomial count. Zero minimum entropy is immediate. For the matching lower bound start with lengths divisible by twice the denominators. Use a common type with $n\lambda_i/2$ copies of each symbol $(0,i),(1,i)$. For one cut choose its positions with half the quota in each half, distribute these and their complement to the individual colors in their quotas, and use membership bits in the first half and complementary bits in the second. Equal cardinalities ensure conflicts in both directions. There are at least $2^{nh_2(\lambda(I))}/(n/2+1)^2$ choices.

To merge two cut families with common block type of length $b$, write $V$ for type class size, $K$ for a common lower bound on either qualifying family size. Coordinate permutations act transitively. Greedily cover the type by translates for each family, assigning to the first covering group. At most $L=\lceil(V/K)(1+\ln V)\rceil$ groups per family suffice by averaging uncovered mass. Regard each type word as an edge from its first group to its second group. Between adjacent blocks apply independent uniform permutations of group indices and require the previous terminal index to map to the next starting index. Expected compatible $t$-block sequences number $V^t/L^{t-1}$. Fix permutations attaining this and the two outer indices, retaining at least $V^t/L^{t+1}$ sequences. For two distinct sequences the first differing block is in a common first-family group and the last differing block in a common second-family group. This supplies both sets of conflicts and ensures distinct underlying binary words. Rate is at least
$$
 \frac{\log K-\log(2+\ln V)}b-\frac{\log L}{bt}.
$$
Choose large $b$, then large $t$, and iterate over the fixed cut family. Repeat a fixed good block and pad the remaining positions with the required color frequencies to cover all sufficiently large compatible lengths. The common doubled type is used until this last padding step.

For even $p$ with equal quotas all half cuts thus admit $2^{n-o(n)}$ words. Coordinatewise XOR translations preserve the witnesses and greedily cover the entire cube in $O((1+n)2^n/M_n)=2^{o(n)}$ groups. Intersect with any positive set and assign to the first group. Hence this two-word necessary condition alone cannot force exponentially many groups. It does not build a correct program.

For the failure with three words, choose distinct two-bit strings $b_0,b_1,b_2$ and accept exactly the triples $(b_a,b_a,b_a)$. In part $i$ of word $a$ read block $i+a$ modulo three and require $b_a$. For any two different words the shift is a three-cycle, so any nontrivial two-way cut repeats some block with conflicting requirements. Taking part $i$ from word $a=i$ instead reads blocks $2i$ exactly once, yielding a consistent negative. Pairwise incompatibility at all cuts does not check unrestricted multiway splicing.
