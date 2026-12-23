# State reuse, first moments and vectors of reading counts

审查稿 · Working paper　[W · 读取次数分布与一阶矩](../units/W.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. Local proof for independent review, evidence C. Compare [Sm](STEMS.md) and the Boolean [read-once manuscript](BOOLEAN_ONCE_PAPER.md). The explicit problem is in L. This is a tradeoff for witnesses of linear data cost, with no upper bound assumed on the number of successful walks. It does not separate complexity classes.

## Pr1. The elementary incidence bound

Give each record z its own subcube $C_z$ of the binary n-cube, of dimension at least m. Records may give identical cubes. Give it at most r distinct centers in that cube, and suppose centers of different records are disjoint. Let D be the union of centers and $M(y)=\#\{z:y\in C_z\}$. At every integer $0\le t\le m$ and $0<\theta\le1$,
$$
 |D| \binom mt\ \le\
 \binom nt^{1-\theta} r^\theta\sum_y M(y)^\theta .
 \tag{1}
$$
Indeed send each center to the points at distance t within its cube. The incoming count at y is at most both $\binom nt$ and $rM(y)$. Use their weighted geometric mean. The same proof allows replacing r by the maximum number of centers of one record sending to a single y. This last number can be much smaller than the size of a class.

If $m\ge\beta n$ and $\theta,\beta$ are positive constants at most one, put $\alpha=(\beta/(2e))^{1/\theta}$ and $t=\lfloor\alpha n\rfloor$. For $t\ge1$,
$$
 \frac{\binom mt}{\binom nt^{1-\theta}}
 \ge \left[\beta e^{-(1-\theta)}(n/t)^\theta\right]^t\ge 2^t .
 \tag{2}
$$
Here use $\binom mt\ge(m/t)^t$ by the product formula and $\binom nt\le(en/t)^t$. No random independence of choices is needed.

## Pr2. A finite statement for branching programs

Fix the other input coordinates. On the n data coordinates suppose the positives have no neighbors at Hamming distance one and contain no embedded $r\times r$ rectangle, $r\ge2$. Such a rectangle uses r distinct assignments on each of two disjoint sets and one common assignment elsewhere, all combinations positive.

Use a sound directed signed program with S states, one start and one target. For each x in some set W of positives select an accepting walk and a partition into p consecutive pieces, possibly empty. All other walks are unrestricted. Fix an integer $k\ge1$ and use
$$
 p=2^{8k+10} k^2,\qquad
 \beta=2^{-2k-2},\qquad
 \alpha=(\beta/(2e))^p,\qquad t=\lfloor\alpha n\rfloor\ge1.
$$
On each selected walk suppose the sizes of the data supports of pieces sum to at most kn and each size is at most $2kn/p$. An accepting walk with at most kn data tests qualifies for $n\ge p$ by cutting after groups of $\lceil kn/p\rceil$ tests. Unlimited repetitions within one piece are permitted in the support formulation.

For each piece keep a record consisting of its signed support, optionally with extra data. At each fixed pair of endpoints and piece index, set a vector of nonnegative weights on each record with strictly positive entries **exactly** at its tested coordinates. These weights can be assigned after collecting records but must be fixed for the same local record. A profile is the vector sum of the p weight vectors along the selected walk. Suppose at most T profiles occur. It suffices to bound the number separately at each list of endpoints. Two choices illustrate the definition.

- A support alone with unit weight counts pieces touching each variable.
- A record with the actual test multiplicities as weights counts all visits. When all data bits are read exactly k times, T is one. Different possible multiplicities with the same support are then counted separately.

For every y in the **whole data cube**, let $K(y)$ be at least one and at least the number of distinct records individually matching y at any one fixed pair of endpoints and piece index, taking the maximum over those choices. Only pieces of selected walks with the fixed auxiliary input are necessary. An upper bound on the number of feasible walks between any ordered pair of states on y suffices for the above two choices. The local records may have been obtained on other inputs. Matching signs certify actual feasibility between their original states. If one physical walk can be decorated in different ways, its different records must be counted.

Then with expectation uniform on the data cube,
$$
 \frac{|W|}{2^n}\ \le\
 2^{p+1} S^{p-1} T\, r^{1/p} 2^{-t}\,\mathbb E K(y).
 \tag{3}
$$

**Proof.** On a selected walk let $E_j$ be the nonempty set of pieces touching j. Nonemptiness follows from sensitivity and soundness. At least $n/2$ indices satisfy $|E_j|\le2k$. Color each piece independently A or B with equal probability. The sets U and V of data positions confined to A and to B respectively have means at least $2\beta n$. The variance of either count is at most $\sum_i |\operatorname{supp}_i|^2\le 2k^2 n^2/p$, since indicators with disjoint piece sets are independent. The probability that one of the counts is below $\beta n$ is at most $4k^2/(p\beta^2)<1$ by the union bound and Chebyshev. Fix a successful coloring separately on each walk.

Group by internal states, profile and coloring. For a word x its **A-exterior** is the ordered tuple of all B records. It determines U by absence of B tests. It also determines V. Subtract the B weight sum from the profile and take the zero coordinates, using strict positivity on tested positions. The B-exterior has the symmetric property. In an A-exterior class, words can differ only on U. In a B-exterior class they can differ only on V.

At x, combine all A pieces of any word in its A-exterior class with all B pieces of any word in its B-exterior class. The former pieces never read V, the latter never read U. All other positions agree and the endpoints are common. The resulting word is positive by soundness. Hence at least one of the two classes has fewer than r words. Assign each x to one such side. The hybrid need not have the profile, coloring, or shortness of any selected walk.

For one side within this group, each exterior record z supplies a cube by freeing its absent positions. Its centers are the words assigned to this side with that record. They are disjoint across records. Here $m=\lceil\beta n\rceil$ and every record has fewer than r centers. At every y the number $M(y)$ of matching exterior records is at most $K(y)^p$ by counting the individual pieces in order. Apply (1)–(2) with $\theta=1/p$ and sum over both sides and at most $2^p S^{p-1} T$ groups. This proves (3). $\square$

## Pr3. One explicit problem for all fixed k

All logs in this section are binary. At full length N choose the largest $n=2\cdot3^a$ fitting
$$
 r=\lceil\log_2(n+2)\rceil,\quad d=r^2,\quad
 \ell=\lceil8n/r\rceil,\qquad (d+1)n+1\le N .
$$
Use even parity at the finitely many lengths with missing parameters or $\ell>n$. Otherwise use d coefficient words $a_j$, a data word x, a parity bit and padding. Over the field of order $2^n$ in the trinomial representation of [the read-once manuscript §6](BOOLEAN_ONCE_PAPER.md) require the low $\ell$ bits of $\sum_{j<d}a_j x^j$ to vanish and the parity of all N bits to be even. We have $N=\Theta(n\log^2 n)$. It has exact positive density $2^{-\ell-1}$, since the low bits of $a_0$ and the parity bit are forced and all other bits are free. This also gives a sampler.

Uniform coefficients give independent evaluations at any d distinct points by the Vandermonde determinant. For a fixed rectangle its $r^2$ distinct points therefore all pass the field test with probability $2^{-\ell r^2}$. There are at most $3^n 2^{(r+1)n}$ choices of position groups and assignments. For $r\ge2$ the probability of bad coefficients is at most
$$
 3^n 2^{(r+1)n-\ell r^2}\le2^{-5rn}.
$$
Good coefficients give the two hypotheses of Pr2 for each fixed choice of auxiliary bits. Parity alone ensures sensitivity.

**Uniformity check.** Unlike the constant-degree construction, the power index now grows. Write the field words as binary polynomials in a formal variable Z. Before reduction, $P(Z)=\sum_{j<d}a_j(Z)x(Z)^j$ has degree less than nd. Use a second field with $Q=2^m>nd+1$ minimal and hence $m=O(\log n)$. An irreducible of degree m may be found by enumerating monic binary polynomials and trying monic divisors through degree $\lfloor m/2\rfloor$. Existence follows also by factoring $T^{2^m}-T$ over a splitting field. Its distinct roots form a field of size $2^m$. Elements of degree less than m belong to subfields of orders $2^i$ with $i\mid m,\ i<m$, and there are fewer than $2^m$ such elements by summing $2^i$ through $\lfloor m/2\rfloor$ (use the empty sum at $m=1$). For each $0\le v<nd$ recover the coefficient by
$$
 [Z^v]P(Z)=\sum_{u\in\mathbb F_Q^\times} u^{-v} P(u).
$$
The multiplicative sum is one for exponent zero in characteristic two and zero for any nonzero exponent of magnitude below $Q-1$. For the latter multiply by a unit whose corresponding power is not one, which exists by the polynomial root bound. Evaluation and summation use a fixed number of small field registers and counters by rescanning the input. To reduce each monomial first take v modulo $3^{a+1}$, then for $n\le v<3^{a+1}$ replace it by $Z^{v-n}+Z^{v-3^a}$. This uses the defining trinomial and $Z^{3^{a+1}}=1$. Compute one output bit at a time. Thus the full family belongs to deterministic logspace.

## Pr4. The uniform distribution on positives

Select walks on an arbitrary subset W of the full positive inputs of Pr3. Use the parameters of Pr2 for a fixed k. Let T bound the number of profiles separately for each auxiliary input and list of endpoints. Take K for each auxiliary setting as in Pr2 and at least one on every full input. With $\mathbb E$ now uniform over **all N-bit inputs**, the probability of W under the uniform positive law is at most
$$
 2^{\ell+1}\big(2^{-5rn}+
    2^{p+1} S^{p-1} T\, r^{1/p}2^{-t}\mathbb E K\big).
 \tag{4}
$$
This follows by summing (3) on good settings, allowing all bad settings, then conditioning. In particular there is a constant $c_k>0$ so that for all large N, if $\log_2 S,\log_2 T,\log_2\mathbb E K\le c_k n$ then this probability is at most $2^{-c_k n}$. For example take $c_k=\alpha/(8(p+2))$ and use $\ell=o(n)$. The bound is asymptotic with very small constants.

An equivalent application for a small program with low average internal multiplicity is that **any** abundant selection of such short witnesses must retain exponential diversity of the reading profiles, even for the most favorable choices of the admissible local weights. One can bound the conditional probability of guessing the profile from the auxiliary bits and cut states as well. Retain only words for which the profile equals the guess, apply (4) with $T=1$, and divide by the original positive probability of W. A randomized guess independent of x given those data obeys the same bound by averaging. Taking a best guess at each value of the side information shows that the conditional Shannon entropy under W is at least the negative log of this guessing probability by Jensen's inequality. These conclusions apply to the fixed, already selected witnesses and records.

For a separate explicit family for each fixed k one may instead take a sufficiently large constant r and $\ell=\lceil8n/r\rceil$ with $8/r<\alpha/8$. The same reasoning gives $n=\Theta_k(N)$ and exponential-in-N rates. In this version the constant-degree circuit construction from §6 of the earlier manuscript puts the problem in uniform $\mathsf{AC}^0[2]$.

## Pr5. Limits and relation to prior work

[Sm](STEMS.md) needs a high moment on positive inputs but allows arbitrary reading profiles. Here the **first moment** uses the ambient cube and there is an explicit profile cost. The problems differ, and neither estimate implies the other as stated. Pr2 is conditional on properties of the selected records. Having at most k reads of each bit does not by itself give few profiles. Padding by guesses can make descriptions multiply. Global unambiguity does not bound internal multiplicities, as the example Sm6 shows. The nearest prior counting method for the coloring and the deterministic partition is [Beame, Saks, Sun and Vee (2003), §§4.1–4.2](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=11). The field construction is adapted from the strategy of [Cook, Edmonds, Medabalimi and Pitassi (2016), §§3–5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.36/LIPIcs.ICALP.2016.36.pdf#page=6). No priority claim for the tradeoff has been verified.

[Finite replay](scripts/audit_profiles.py) and [data](audit/profiles_results.json). No assertion about arbitrary polynomial witness length, random sampling of an internal state, or the size needed to realize a large number of profiles.
