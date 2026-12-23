# Adaptive multiplicities of literal tests between fixed states

审查稿 · Working paper　[AD · 自适应重数与编码障碍](../units/AD.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. Evidence C for the statements with proofs here, G for the refuted extensions and F for the finite checks. No assertion of priority. See [earlier time and state tradeoff](STEMS.md). This note distinguishes the probability of being able to cross a segment from the total mass of descriptions available to cross it.

## Ad1. Feasible segments

Take a directed branching program, with edges carrying literals or no test. Fix p segments, the initial, intermediate and final states, and any auxiliary input. Within each segment keep any finite collection of consistent partial assignments that suffice to realize walks between its two states. For example keep only patterns from selected successful computations. We may merge repeated identical patterns. The event $A_i$ for segment i is the union of its cylinders. On a word meeting every event we can concatenate the walks. In a sound program this word is positive even if an entirely different computation was originally selected on it.

Give the n data coordinates a positive product law $\mu=\prod_j\mu_j$ on finite alphabets. Take a nonempty set D in the intersection. On every $x\in D$ select one matching pattern $L_i(x)$ per segment. Include the tests' positions and values. Repeated visits to a coordinate within a segment cost one. Choices are deterministic functions of the whole x and may depend on one another. Put
$$
 S_i(x)=\operatorname{dom}L_i(x),\quad
 c_j(x)=\sum_i[j\in S_i(x)],\quad
 W_i=\sum_{\ell\in L_i(D)}\mu(C_\ell),
$$
where $C_\ell$ denotes the full cylinder specified by $\ell$. $W_i$ is an expected number of matching descriptions on an **unconditioned** input. For the events made of used terms it is at least their probability, with equality for disjoint terms.

**Two useful selection rules.** For binary data, independently order the possible patterns for each segment and reselect its earliest match. For a fixed sublist of segments, partition D by the ordered tuple z of their selected patterns. Suppose their union has at most q tested positions, pointwise. Then
$$
 t^q\sum_z |D_z|^{\log_2(1+t)}\le(1+t)^n,\qquad 0<t<1.
 \tag{1}
$$
Indeed the indicator of the tuple's cylinder is a polynomial of degree at most q after multilinearization. It is one on its own class and zero on all lexicographically later classes, since a matching tuple has each entry at least as late as the first available choice. In [Lemma 2](BOOLEAN_ONCE_PAPER.md) multiply each class basis by that indicator. In a putative dependence evaluate on the latest class with a nonzero coefficient. This proves independence and the same dimension estimate as in that lemma. No uniqueness hypothesis was used. Reselection can change the counts $c_j$. Individual bounds on the support size of every eligible segment survive. An existential upper bound on joint rereads need not. When preserving such an upper bound we keep the original choices in the following results.

## Ad2. A product inequality with an explicit correction

Use natural logarithms and entropy in nats in Ad2–3. Let $\nu=\mu(\,\cdot\mid D)$, $X\sim\nu$, $\Delta=-\ln\mu(D)$, and fix an integer $k\ge1$ with $c_j\le k$ throughout D. Reveal all the data in any order chosen from already revealed positions and values. At each step j denotes the coordinate currently revealed, P its entire prior history, $q_j$ its conditional law under $\nu$, and
$$
 a_j=k-c_j,\quad B_j=\ln\big(\mu_j(X_j)/q_j(X_j)\big),\quad
 R=\sum_j\mathbb E a_j .
$$
Sums over a random order always include all n steps. Set $\mathcal E=\sum_j\mathbb E[a_jB_j]$. Then
$$
 \prod_i W_i \ \ge\ \mu(D)^k\, e^{-\mathcal E},
 \qquad
 \mathcal E\le \min\left\{
 \sqrt{2\Delta\sum_j\mathbb E a_j^2},\
 R\ln(nk/R),\
 k\sum_j I(c_j;X_j\mid P)
 \right\}.
 \tag{2}
$$
The middle bound is zero at $R=0$. The last bound is at most $kH((c_j)_{j=1}^n)$ in fixed coordinate order. Thus there is no loss when the counts are exactly k, or even when each count is known from the past without inspecting the next value. A common ordered scan with deterministic skipping satisfies the latter condition.

**Proof.** For each i put $w_i(\ell)=\mu(C_\ell)/W_i$ on used patterns. By direct expansion of relative entropy,
$$
 \ln W_i=H(L_i)+\mathbb E\ln\mu(C_{L_i})
                 +D_{\rm KL}(\mathcal L(L_i)\Vert w_i).
$$
The complete reveal transcript and X determine each other. Its chosen coordinate at each step is a function of the past. Hence $H(L_i)=\sum_j I(L_i;X_j\mid P)$. Each summand is the expectation of
$D_{\rm KL}(\nu(X_j\in\cdot\mid P,L_i)\Vert q_j)$.
On $j\in S_i$ it is the expectation contribution of $-\ln q_j(X_j)$ there, since the pattern fixes the symbol. The complementary part is nonnegative. Adding the log masses of the cylinders contributes the corresponding $\ln\mu_j(X_j)$ on tested positions. Thus
$$
 \sum_i\ln W_i = -k\Delta-\mathcal E+
 \sum_i D_{\rm KL}(\mathcal L(L_i)\Vert w_i)
 +\sum_{i,j}\mathbb E\big[[j\notin S_i]
 D_{\rm KL}(\nu(X_j\in\cdot\mid P,L_i)\Vert q_j)\big].
 \tag{3}
$$
Here $\sum_j B_j=\ln(\mu(X)/\nu(X))=-\Delta$ by multiplication of successive conditionals. All ratios are evaluated only on the support being sampled.

Put $u_j=e^{B_j}$. Conditionally on P, $\mathbb E u_j\le1$. For $u>0$, $(\max(0,\ln u))^2\le2(u-1-\ln u)$ by the exponential series for $\ln u\ge0$ and convexity otherwise. Sum, take expectations and use Cauchy–Schwarz. This proves the first bound. Jensen's inequality for the log with weights $a_j/R$ on the probability space times counting measure gives $\mathcal E\le R\ln(\sum_j\mathbb E[a_ju_j]/R)$, proving the second. For the third, condition on P and $c_j$. With r the new conditional law, the conditional mean of $B_j$ is
$D_{\rm KL}(r\Vert q_j)-D_{\rm KL}(r\Vert\mu_j)$.
Multiply by $0\le a_j\le k$ and sum. The information chain rule for the entire vector of counts and the transcript gives the final entropy bound by data processing at each step. $\square$

For a program with S states and selected witnesses cut into p parts, partition by the internal states only. If every nonempty group satisfies $\mathcal E\le E$ and has $\prod W_i\le V$, then the total product-measure mass of the selected inputs is at most $S^{p-1}(V e^E)^{1/k}$. This step needs bounds on the groups, not just on a postselected easiest group. A state bound alone has not supplied V or E.

## Ad3. Counterexamples to removing the correction or replacing masses by probabilities

For comparison, the [BKR theorem, Reimer (2000)](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/proof-of-the-van-den-bergkesten-conjecture/8732DD27B55177AA737CC41A423186F2) handles disjoint occurrence. Pairwise disjoint witnesses for all events give the many-event consequence by iteration. [Finner (1992), Annals of Probability 20, 1893–1901](https://doi.org/10.1214/aop/1176989534) permits fixed sets of coordinate dependencies with congestion k, by the generalized Hölder inequality. Neither assertion gives the following failed adaptive extension.

Let $D=\{000,100,010,001\}$ on three uniform bits and $A_i=\{x:x_i=0\}\cup\{e_i\}$, $i=1,2,3$. These events are decreasing, their intersection is D and
$$
 \mu(D)^2=128/512>125/512=\prod_i\mu(A_i).
$$

1. For each i test bit i first. On 0 stop successfully, on 1 require both remaining bits zero. Each piece is deterministic and $W_i=5/8$, since both accepting patterns are used and disjoint. On 000 every bit is read once, on $e_j$ bit j is read once and the other two twice. Thus even for deterministic pieces with no internal ambiguity, a pointwise cap $k=2$ does not suffice for an uncorrected mass bound.
2. For $\{i,j,l\}=\{1,2,3\}$ let piece i nondeterministically check one of
$$
 (\neg x_j,\neg x_l),\qquad(\neg x_i,x_j),\qquad(\neg x_i,x_l).
$$
Again its event is $A_i$. On D exactly one term per piece succeeds. At 000 each piece omits its own bit. At $e_j$ piece j omits j, and each other piece reads itself and j. Thus each bit is read exactly twice. The complete program is unambiguous. Now $W_i=6/8$ because of overlap on one point outside D. The uncorrected mass bound holds, yet the event-probability version still fails.
3. Independent products of b copies, checking all copies of each piece consecutively, multiply the failed probability ratio by $(128/125)^b$. In case 1 this is also the failed mass ratio. The error cannot be suppressed by a subexponential-in-n factor.

Even when **every positive is sensitive in every bit**, the upper-cap version for masses fails. Over the plane of order q for prime $q\ge5$, take $q^2$ bits and $q+1$ pieces, one per parallel class. Guess a line in the class and verify zeros off it. In one distinguished class also guess one point of that line and verify a one. All successful words have exactly one one, since two points share a line in only one direction. The accepting path is unique and reads that one once, every other bit q times. Each possible description is used. The ordinary masses are $q2^{-(q^2-q)}$, the distinguished mass is $q/2$ times that, and
$$
 \frac{\prod_i W_i}{(q^2 2^{-q^2})^q}=\frac{2^{q-1}}{q^{q-2}}<1.
$$
Here the terms of a single piece can overlap. This example and the three-bit constructions are distinct.

## Ad4. Two local rigidity bounds

**Short replacements.** Assume no embedded positive $r\times r$ rectangle as defined in [§3](BOOLEAN_ONCE_PAPER.md), $r\ge2$. Fix the states and a sublist I of pieces. For each chosen word x let V be the coordinates not read by the pieces outside I. Count words with $|V|\le v$ admitting r distinct fillings on V with the original complement, each certified between the I endpoints by replacement pieces reading in total at most q distinct coordinates outside V. Then their number is at most
$$
 (r-1)\left(\sum_{j=0}^{\min(v,n)}{n\choose j}2^j\right)
 \left(\sum_{j=0}^{\min(rq,n)}{n\choose j}2^j\right).
$$
Indeed choose r such fillings. Record V and its original assignment, then the union T of the outside positions used by those replacements and their original assignment. If r words have this same record, their complements of V are distinct. Use the r replacements of the first word against the unchanged exterior pieces of each of the r words. The replacements agree on T and read no other exterior coordinates. These are the forbidden $r^2$ combinations. No restriction is needed on the multiplicity of successful computations.

**Lists.** On an alphabet of Q symbols, assign to each word x in a family D coordinate lists of size at least s, containing the corresponding symbol of x. Suppose the product of its lists contains at most h words of D. Then $|D|\le h(Q-s+1)^n$. Embed the alphabet as distinct reals. At coordinate j multiply the linear factors vanishing on the symbols outside the list and normalize to be one at $x_j$. Multiply across coordinates. The degree in each variable is at most $Q-s$. The matrix of evaluations on D has rank at most $(Q-s+1)^n$. Its rows have at most h nonzeros and nonzero diagonal. The supports of a row basis cover all columns, proving the bound. These two estimates do not require the recorded lists or tested positions to be independent of the word.

## Ad5. What remains

The [finite checks](audit/adaptive_results.json) include both readings of the three-bit example, exact memberships on the small cube, the affine-plane counts and numerical checks of the identity with selected adaptive histories. [Search source](scripts/bkr_search.py), [verification source](scripts/audit_adaptive.py). The search permits relabeling the arms. The assertions above use explicit examples and do not require completeness of that search.

Controlling $H(c)$ alone would still require estimates for the individual masses. To turn bounds for each segment into estimates on the joint multiplicity of arbitrary sublists, the exponents in Hölder's inequality cause a loss in [Sm5](STEMS.md). See the subsequent question about subcubes (omitted) for a separate approach to that loss. None of the product estimates supplies a separation of unrestricted complexity classes.
