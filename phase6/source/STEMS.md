# Short accepting walks force many compatible tests between internal states

审查稿 · Working paper　[V · 线性时间见证的内部支持数](../units/V.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. Local proof C, pending independent review. The program is directed, signed and nondeterministic. This is a resource tradeoff and a restricted state lower bound. It does not separate P from NL.

## Sm1. Problem, parameters and claims

Use $n\ge1$, a data word $x\in\{0,1\}^n$, a word $y$ of length $2n-1$, and a bit b, indexed from zero within each word. Our Boolean function on $3n$ bits is
$$
 f(x,y,b)=[\textstyle\sum_i x_i=0]\ [b=Q_y(x)],
 \qquad Q_y(x)=\sum_{0\le i<j<n} y_{i+j}x_ix_j
 \tag{1}
$$
over the binary field. Exactly a quarter of the inputs are positive. Sample one by drawing y uniformly, x uniformly even and setting b. This is an explicit deterministic logspace problem in logspace-uniform $\mathsf{AC}^0[2]$, by direct summation. The quadratic part is the triangular Hankel construction of [Ajtai, Theory of Computing 1 (2005), §§2–3](https://theoryofcomputing.org/articles/v001a008/v001a008.pdf#page=8). We add the parity condition to force every accepting walk to test each data coordinate. There is no charge for any number of tests of y or b.

Use any directed $S$-state graph with one start and one target. Edges test one literal or are free. Suppose no negative input has a feasible accepting walk. For an input z and states u,v, consider all feasible finite walks from u to v, whether or not u is reachable or v can reach the target on z. A **support** is the set of data positions tested by a walk. Count distinct supports only. For fixed z, equality of supports implies equality of the tested signed data sets. Write
$$
 K(z)=\max(1,\max_{u,v}\#\{\text{different supports feasible from u to v on z}\}).
$$
This is finite even with cycles. In particular a cap on the number of walks for every ordered pair on every input suffices to cap K. A cap on the number of accepting walks need not do this.

For any integer $k\ge2$, even one growing with n, put
$$
 h=\lceil\log_2(2k)\rceil,\quad g=512h,\quad L=16 k^2 g,\quad
 p=2^{4L},\quad d=n2^{-2L},\qquad n\ge 2^{16L}.
 \tag{2}
$$
A walk qualifies if it has a partition into p consecutive pieces, empty pieces allowed, with at most $2kn/p$ distinct data positions per piece and at most $kn$ summed over pieces. Arbitrary repetitions within each piece cost nothing more. Any walk with at most kn data tests qualifies by cutting it into parts of at most $\lceil kn/p\rceil$ tests. Thus a semantic bound of k reads per data bit also suffices. No syntactic restriction is made. Let W be the positives with at least one qualifying accepting walk.

**Theorem Sm.** With expectation and probability uniform over positives,
$$
 \Pr[W]\ \le\
 2^{-2d}+ 2^{-2d}\,S^{p+1}\,\mathbb E[K(z)^p].
 \tag{3}
$$
We may first choose a witness and partition for each member of W, in any manner. In (3) we may then count only supports from those individual witness pieces that are themselves feasible on z, retaining the exact two endpoint states and insisting that their original y and b agree with those of z. In particular artificially inserted detours can be ignored. The choices are made before measuring compatibility on other inputs.

Consequences include the following.

1. If $\log_2 S,\ p^{-1}\log_2\mathbb E[K^p]\le n2^{-8L}$, then $\Pr[W]\le 2^{-d}$. For every fixed k the rates are positive constants. This gives exponential state lower bounds for linear-time semantic witnesses on this one L function under the stated internal ambiguity bound. No global cap on accepting ambiguity is required.
2. If both logarithmic costs are $O(n^{1-\epsilon})$ for a fixed $\epsilon>0$, for instance polynomially many states with polynomially many feasible walks per pair, take $k=\lfloor c_\epsilon\sqrt{\log n/\log\log n}\rfloor$. A sufficiently small positive constant works in (2) and gives $2^{-d}\le 2^{-n^{1-\epsilon/2}}$ for large n (reduce $\epsilon$ to at most one). Outside this exceptional fraction, every accepting walk makes more than kn data tests. Indeed $L=O(k^2\log(2k))$, so take $16L\le (\epsilon/2)\log_2 n$.
3. Conversely, ordinary small programs supplying many short accepting witnesses must create high internal overlap on **positive** inputs, between states and using segments from actual selected successful computations. Even unambiguous acceptance does not forestall such overlap. See Sm6.

## Sm2. The external rank estimate and the two uses of rank

All logarithms in what follows are binary. Write $H(y)_{ij}=y_{i+j}$. We use [Beame, Saks, Sun and Vee, JACM 50(2), 2003, pp.182–183, Lemma 6.4 and proof of Corollary 6.5](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=29), applying the estimate there for each size before summing. For $s_0=\lfloor n2^{-L-4}\rfloor$ all but a fraction at most $2^{-s_0/16+5}$ of y have
$$
 \operatorname{rank} H(y)_{I,J}
 \ \ge\ \frac{s}{2(1024+64\log(n/s))^2}-2
 \quad (s_0\le s=|I|=|J|<n).
 \tag{4}
$$
Indeed $s_0>(1024+64\log n)^2$ by (2). The cited proof bounds the failure for each s by $2^{-s/16}$, whose sum is at most the stated bound. The probability of failure is at most $2^{-2d}$, also under positive sampling because y is uniform. Call the other y good.

Fix good y and a number M with $n2^{-L}\le M\le n$. Set $R=M/(2^{22}L^2)$. For disjoint sets of size at least $M/2$ the rectangular cross matrix of the quadratic part has rank greater than $2R$. This follows by restriction to a square of side $\lfloor M/2\rfloor$ in (4). Indeed for all $s\ge s_0$ the denominator parameter $1024+64\log(n/s)$ is at most $128L$. At size $\lfloor M/4\rfloor$ the same bound still gives rank at least 8.

First, suppose that on disjoint groups U,V of size at least $M/2$, all combinations of two families of assignments, with a common fixed assignment elsewhere, have $Q_y=b$. Then one family has size at most $2^{|U|-R}$ or $2^{|V|-R}$, respectively. Otherwise the differences from one fixed member on each side span spaces of codimension less than R. Taking the sum of the equations at four corners makes these two subspaces orthogonal under $H(y)_{U,V}$. Removing the two codimensions can reduce rank by less than $2R$, a contradiction.

Second, leave any set U of at least $M/2$ coordinates free and fix all other data, y and b. At least $2^{|U|}/8$ completions are positive. The polar matrix of the restricted quadratic has rank at least 8 by splitting U and taking the off-diagonal block of size $\lfloor M/4\rfloor$. For any affine added terms the bias in absolute value is at most $2^{-8/2}$. To check this, square the average of the sign, substitute the pair of uniform points $x,x+a$ and sum first over x. Only a in the kernel of the polar form can contribute. The extra parity equation is nonconstant. Expanding the two indicator factors in (1), the parity term averages to zero and each remaining nonconstant term has absolute average at most $1/16$. This proves the asserted lower bound uniformly, including when the constant b is prescribed.

## Sm3. Choosing two colors of pieces

For one witness, let $E_i\subseteq[p]$ be the nonempty set of pieces reading i. Define $n_t=\#\{i:|E_i|=t\}$. We have $\sum t n_t\le kn$. Some $t\le2k$ has $n_t\ge n/(4k)$. For $a\ge g$ the maximum of $\log n_t-at$ over $n_t>0$ is attained in $1\le t\le 2k$, by comparing to that one term. As a increases the maximizing index can only decrease. Consider the $2k$ separated closed intervals
$$
 [g+(2g+1)j,\ 3g+(2g+1)j]\qquad(0\le j<2k).
$$
At most $2k-1$ changes of the upper envelope are possible on this range, including ties. Choose an interval with a single maximizer $\ell$ throughout and use its midpoint a. With $q=2^{-a}$ and $M=n_\ell q^\ell$,
$$
 n_t q^t\le M2^{-g|t-\ell|}\quad(t\ne\ell),
 \qquad M\ge n2^{-L}.
 \tag{5}
$$
The first inequality follows by evaluating at the endpoint favoring t. For the second, $a\le6kg$, so comparison with the large term gives $M\ge n2^{-12k^2g}/(4k)$. Break ties in the choice of interval canonically, so the histogram determines a and $\ell$.

Independently color each piece A or B with probability q each and leave it uncolored with probability $1-2q$. Variables confined entirely to A pieces form U, and those confined entirely to B pieces form V. Define the B exceptions to be
* variables of V with $|E_i|\ne\ell$,
* variables read in exactly $\ell$ B pieces, in at least one A piece, and in no uncolored piece.

Define A exceptions in the reversed way. The expected size of either exception set is at most $M2^{-g/2}$. The first kind costs at most $M\sum_{j\ne0}2^{-g|j|}$. For the second, $t=\ell+j$ with $j>0$ contributes at most
$M2^{-gj}\binom{\ell+j}{j}\le M2^{-gj}(8k)^j$.
Summing the geometric bounds gives the claim.

For either color the expected size of its confined set is at least M. Its variance is at most $2k^2n^2/p$. Indeed two indicators with disjoint piece sets are independent, and the number of ordered pairs sharing a piece, including diagonal pairs, is at most the sum of squares of the numbers of distinct data coordinates per piece. Chebyshev and Markov now give a coloring with both $|U|,|V|\ge M/2$ and both exception sets of size at most $\delta M$, $\delta=2^{-g/4}$. In detail the total failure bound is $16k^2 2^{2L}/p+2\cdot 2^{-g/4}<1$. Choose such a coloring separately for every witness. This choice may depend on all its data.

## Sm4. Two exterior records and independent replacements

Temporarily fix y good and b, the $p+1$ boundary states, the histogram, the coloring and both exception sets. For a witness in this group define its A-exterior record to be the ordered list of the signed data supports of all pieces outside A, kept separately. Every one of its pieces is known to be individually feasible on some input with this same y and b. The record determines U as the missing coordinates. It also determines V:

* If a coordinate was seen in an uncolored piece or in no B piece, it is not in V.
* For every remaining coordinate, when its number of B pieces is $\ell$, it is in V exactly when it is **not** a B exception. When its number of B pieces differs from $\ell$, it is in V exactly when it **is** a B exception.

Thus in a class with the same A-exterior record, both sets are fixed and only x on U can vary. A class with the same B-exterior record allows only variation on V and determines U as well. No uniqueness of a feasible computation has been used.

At any one chosen word x, consider these two classes containing x. Their assignments on U and V form a full product of positive inputs with the remainder fixed. Take the A pieces from any witness in the first class, the B pieces from any witness in the second, and uncolored pieces from x. All endpoints agree. The A pieces never read V, the B pieces never read U, and the rest read neither. All data positions outside $U\cup V$ agree, and y and b were fixed. The resulting walk is feasible on the combined input. It need not be among the selected witnesses, be short, or even be simple. Soundness gives the claim. Sm2 shows that every chosen x lies in an A-exterior class of size at most $2^{|U|-R}$ or a B-exterior class of size at most $2^{|V|-R}$. This conclusion is within the group, before any further assignment of words to a particular side.

## Sm5. Counting cylinders on the positive side

For each such small A-exterior class take the entire subcube of assignments to its U with the other data fixed as in its record. It contains at least $2^{|U|}/8$ positive points by Sm2. The class has size at most $8\cdot2^{-R}$ times this positive volume. For fixed group data, the multiplicity of these subcubes at a positive point z is at most $K(z)^p$. Indeed each exterior piece of each record is feasible at z with its original endpoints. For each piece the number of possible **signed** data supports is at most K because the signs are determined by z. Identical lists are a single record, including empty pieces. This count works with the restricted version of K in Sm1. It does not require any of those endpoints to be on an accepting walk at z. The same applies for B. Summing over both sides gives at most
$$
 16\cdot 2^{-R}\sum_{\substack{x:\ f(x,y,b)=1}} K(x,y,b)^p
 \tag{6}
$$
witnesses for the group. In particular we have not extended an unambiguity rule to starts which might be unreachable.

For fixed histogram, specifying the two exception sets costs at most
$$
 2\log\sum_{i\le\delta M}\binom ni
 \le 2\delta M\log(en/(\delta M))
 \le 4\delta LM < R/4
$$
bits in logarithmic counting. The estimates use $\log L\le 8h$ for $k\ge2$, hence $\delta\le L^{-16}$. We may use at most $(n+1)^p$ histograms, $3^p$ colorings and $S^{p+1}$ endpoint lists. Since $R\ge n2^{-L}/(2^{22}L^2)\ge16d$ and $4+p\log(3(n+1))\le d$ by (2), even after all costs except endpoints, the coefficient in (6) is at most $2^{-2d}$. For the logarithmic inequality one can substitute $n=2^{16L}$ and use monotonicity of $\log(3(n+1))/n$. Sum over y and b, divide by the number of positives, and add the exceptional y bound from Sm2. This proves (3). The first two consequences of Sm1 follow by substitution. $\square$

## Sm6. What this says about reuse and unambiguity

**A nearby positive witness to internal overlap.** Put $\rho=2^{1-g}n$. We can in (3) count at z only pieces of selected witnesses with the same y and b and data differing from z in at most $\rho$ coordinates. In fact $|U|\le n_\ell+\delta M$ alone would not suffice. Add to the coloring requirement $|U|,|V|\le 2M$. Their means are at most $(1+2^{-g/2})M$ by (5), and the two-sided deviations by $M/2$ already estimated in Sm3 ensure the extra property. Then $2M\le2qn\le\rho$. Every record containing z came from a chosen witness in that neighborhood. This version counts only supports of pieces on those nearby witnesses.

Thus if $\log_2 S\le n2^{-8L}$ and $\Pr[W]>2^{-d}$, some positive input z admits more than $2^{n2^{-8L}}$ distinct supports on feasible walks for one pair of states. Each support is supplied by a piece that was used at the very same pair on a nearby selected positive, with matching y and b. This holds for **every** initial choice of witnesses and qualifying partitions. If the full program has at most one accepting walk on every input then on z the first state cannot be reachable and the second co-reachable simultaneously. Otherwise concatenate a fixed prefix and suffix with two different middles. More generally the same exclusion holds when complete ambiguity is strictly smaller than the number of such supports. A reachability restriction or a validity test for the pair on z would be new information.

**Counterexample to direct substitution of global ambiguity.** For an even m, test whether a word has weight $m/2$. Guess $m/2$ positions of ones in increasing order, verify them, forget the choices at a common state, then deterministically scan the whole word checking its weight. This polynomial-size acyclic graph has exactly one successful path per positive input and none on negatives. On the all-ones input exponentially many prefixes reach the common state. All are pieces of genuine accepting computations. For overlap on a **positive** input, accept also the all-ones word by a separate deterministic branch. The original prefixes are then still extendible on their own inputs. On the all-ones input their common state cannot reach the original positive exit. One can take $m/2$ replaced by any fixed proportion below one, and take a block of arbitrarily small constant relative length to localize the disagreement. A program with a simpler deterministic algorithm may exhibit this phenomenon. It does not by itself force many states. Furthermore, the ambiguity of a pair counts only distinct data supports here. Adding many copies of the same path with the same support cannot create this example.

**Relation to the literature.** [Beame–Saks–Sun–Vee, pp.164–173, Lemmas 4.1–4.10](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=11) give the input-dependent core coloring, control of exceptional access multiplicities, rectangles and a global partition for deterministic decision forests. In our argument the counterparts of those exceptional sets are recorded, and the partition on *all* inputs in Lemma 4.6 is replaced by an explicit multiplicity estimate on the *positive* slice. The endpoints and signed supports come from real nondeterministic witnesses. Keeping the ordered exterior records is essential. Merely knowing the union of the tests would not give the counts by color used in Sm4. The time rate for deterministic programs is not claimed as an improvement. The claim to review is this extension with its precise internal multiplicity cost, including witnesses that use unlimited repetition within each piece. Compare the every-pair path bound in [CCC 2025, StrongFewL](https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/html/LIPIcs.CCC.2025.18/LIPIcs.CCC.2025.18.html) with the start-to-configuration bound in [Pavan, Tewari and Vinodchandran, p.645](https://cse.unl.edu/~vinod/papers/ptv_cc12.pdf#page=3). An every-pair uniqueness condition is stronger as a condition on the graph than uniqueness only from the start. The support count discards repetition and ordering and has been defined separately. Neither a language-level unambiguous simulation nor the assertion NL=UL supplies the missing pair bound.

## Sm7. Independent small checks

[Source](scripts/audit_stems.py) and [results](audit/stems_results.json). Seed 202612221758. All occupation and color words through six pieces for one coordinate give 318,711 tests of the recovery rule. 4,377 small histograms exercise the envelope inequalities by integer shifts. Random binary Hankel examples use counting of all assignments in the selected cubes for the parity, bias and rank estimates. Separate five-piece examples test actual feasible conjunctions, both exterior classes and the combined word. The small examples do not meet (2) and are only finite checks. The common-state counts in the output are direct binomial values for the analytically unambiguous example of Sm6.
