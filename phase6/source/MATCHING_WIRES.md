# An exact lower bound on the number of monotone coordinates needed to encode matching versus odd cuts

审查稿 · Working paper　[F · 匹配与奇割的单调压缩](../units/F.md) · [版本与勘误 · Edition notes](../EDITION.md)

Independent research manuscript, 22 December 2026. Evidence C, pending independent review. The matching sunflower step is from [Cavalar et al., arXiv:2507.16105v2, Definition 1, Lemma 2 and §3](https://arxiv.org/pdf/2507.16105v2#page=3). The sharp dimension bound below concerns monotone reductions, independently of the complexity of the outer separator.

## 1. Statement

Let $G=K_{h,h}$ or $G=K_{2h}$, write $m=|E(G)|$, and identify a subgraph with its m-bit indicator. A negative test input $Y(c)$ contains all edges with identically colored ends under a two-coloring c with an odd number of 1s. A positive test input is exactly a perfect matching. A map $g=(g_1,\ldots,g_s)$ to s bits **preserves separation** if
$$
 g(P)\not\le g(Y(c))\quad\text{for every perfect matching P and every such c}.
 \tag{1}
$$
This is equivalent to the existence of a monotone Boolean output function on s bits accepting all mapped positives and rejecting all mapped negatives. For sufficiency take the upward closure of the mapped positives. There is no size bound whatsoever on this final function.

**Theorem 1.** For an absolute $\alpha>0$ and all sufficiently large h, if every $g_i$ has a fan-in-two monotone AND/OR circuit with constants of size at most
$$
 2^w,\qquad
 w=\left\lfloor\alpha(h/\log_2^2 h)^{1/3}\right\rfloor ,
 \tag{2}
$$
then (1) implies **$s\ge m$**. The bound is attained by the individual variables. The circuits may be nonuniform, and different outputs may share all their gates.

**Theorem 2.** At equality $s=m$, for each prescribed constant $A>0$ one may choose $\alpha>0$ so that, after an output permutation, there is a canonical map T for which, on a uniform perfect matching P,
$$
 \Pr[g(P)\ne T(P)]\le h^{-A}.
 \tag{3}
$$
For bipartite G, T is the identity. For ordinary G, choose any family of edge-disjoint triangles. In each triangle replace its three bits by the three pairwise ORs, and keep all other bits. On the joint test in §2, up to error $h^{-A}$, every 1 of $T(Y)$ remains 1 in $g(Y)$ and the unique output distinguishing $T(P)$ from $T(Y)$ still distinguishes them in g. We do not assert accuracy on every negative coordinate.

The threshold in (2) is small compared with arbitrary monotone circuits computing matching. Without it a one-bit map would work. The result precludes in particular coding the full matching versus odd-cut promise by fewer edge bits with polynomial-size monotone local computations, even if the target has arbitrary structure. It concerns an **order-preserving separation interface**, not a lower bound for unrestricted ordinary algorithms.

## 2. A test with one disagreeing edge

Choose P uniformly, then choose one of its h edges e uniformly. Give independent fair colors to the other pairs, constant on each pair. Give the ends of e different colors, in a uniformly random orientation. Call e the special edge and Y the graph of like-colored edges. The color count is odd. Only e belongs to P and not to Y. The edge e is uniform on all m coordinates, and conditional on it, the remaining matching is uniform on the remaining vertices. For a Boolean predicate u put
$$
 J(u)=\Pr[u(P)=1,\ u(Y)=0].
$$

Let $Q$ be uniform odd coloring and $P_0$ the coloring marginal of the joint test. Then
$$
 \sum_c P_0(c)^2/Q(c)=O(h).
 \tag{4}
$$
For bipartite G, conditional on the two color counts within the two parts the assignments are uniform in either experiment by symmetry. For counts $k,k+1$ the respective probabilities under $P_0,Q$ are
$$
 2^{-h}\binom hk\frac{h-k}{h},
 \qquad 2^{1-2h}\binom hk\binom h{k+1}.
$$
The squared-first to second ratio is $(h-k)(k+1)/(2h^2)$. Interchanging the parts gives the other cases. For ordinary G the total count $2k+1$ under the first law has probability $2^{1-h}\binom{h-1}k$ and under Q it has probability $2^{1-2h}\binom{2h}{2k+1}$. The ratio in (4) at that count is at most 1 by choosing k from each of two groups of $h-1$ and one of the last two vertices. Summing proves (4). In particular an event of probability $\epsilon$ under Q has probability at most $O(\sqrt{h\epsilon})$ under $P_0$. This step is needed because the joint test does not have the independent odd-coloring marginal.

## 3. A two-stage approximation

Fix a large constant B, say $B\ge 40$. For any coordinate g satisfying (2), with $\alpha$ small depending only on B, there is a monotone DNF F with terms that are matchings of size at most w, such that
$$
 \Pr[g(P)=1,F(P)=0]+\Pr[g(Y)=0,F(Y)=1]\le h^{-B},
 \tag{5}
$$
and for each $1\le j\le w$ its number of terms of size j is at most
$$
 (C_B j^3\log^2 h)^j.
 \tag{6}
$$
We delete repeats and supersets of retained terms. An empty term makes F the constant 1. In particular the error direction in (5) gives $J(g)\le J(F)+h^{-B}$.

For a fixed j-edge matching the probability of being a subset of P is at most $(2/h)^j$ for $j\le2w$ and large h. For the bipartite case the factors are reciprocal falling factorials starting at h. For the ordinary case the denominators are $2h-1,2h-3,\ldots,2h-2j+1$. We use the following form of the matching sunflower lemma. In a family of at least
$(C j\log^2(j/\epsilon))^j$
distinct j-edge matchings one can replace a subfamily of at least two terms by their common submatching, enlarging the DNF with probability of a new 1 under Q at most $\epsilon$. For bipartite G this is [Cavalar et al., Lemma 2, pp.3–5](https://arxiv.org/pdf/2507.16105v2#page=3). For ordinary G their proof also works. Here are the details of that transfer. Randomly place all vertices into j named blocks, keeping matchings with exactly one whole edge per block. The retained fraction in expectation is $j!/j^{2j}\ge(ej)^{-j}$. In a fixed such subfamily the support of a matching determines its pairs, one pair per block. Their Lemma 1 applied to the $2j$-vertex supports gives a robust vertex sunflower with failure probability $\epsilon/2$ for an independent half-set of vertices. Core vertices in blocks containing two such vertices give fixed edges. Condition on the colors of all core vertices. For a block with a single core vertex prescribe its color to both prospective endpoints, and for a block without core vertices prescribe color zero. The remaining vertices matching their prescriptions form an independent half-set off the core. A hit supplies all non-core edges monochromatically. Conditioning at the end on odd total color count costs at most a factor two. Only the core edges themselves still need to be checked. This proves the needed version without using bipartiteness.

**First stage.** At each binary gate form the naive union of the two DNFs or all pairwise unions of terms. Discard nonmatchings as these cannot be subsets of P. Starting from width at most $2w$, use sunflower replacements whenever more than $R^j$ terms of size j remain, where $\epsilon=h^{-12w}$ and $R=\lceil C' w^3\log^2 h\rceil$. Choose $C'$ large enough for all $j\le2w$. Each step decreases the total number of terms after deduplication. There are at most $h^{6w+1}$ initial matchings of these widths for large h, using $m\le2h^2$. After compression discard the terms wider than w. At each gate negative-side error under Q is bounded by $h^{6w+1}\epsilon$. Positive-side loss is at most
$$\sum_{j>w}(2R/h)^j.$$
Choose $\alpha$ so $2R/h\le 2^{-10}$. By monotonicity of every gate, if the output errs in one of the indicated directions some local operation errs in that direction. The union bound uses at most $2^w$ gates. Thus the positive error and Q-error are smaller than any fixed inverse power for large h. This part follows the gate approximation of the cited paper. The argument works even when g has no correctness promise.

**Second stage.** At the single final DNF process widths j from w down to 1. At width j use the replacement lemma with $\epsilon_j=h^{-(2B+12)j}$. The common part is strictly shorter, hence larger widths never increase. At most $(2h^2)^j$ replacements are made at that width. This adds no positive error, and adds at most $\sum_{j=1}^w(2h^2)^j\epsilon_j$ Q-error. The resulting threshold is (6), increasing $C_B$ if necessary. With (4) this gives (5) for large h. The second stage deliberately uses the actual size j of the term rather than w in the error exponent.

## 4. The singleton terms

Let E denote the edge set consisting of all singleton terms. For now take $F_E$ to be their OR. Let $v=|V(E)|$ count nonisolated vertices and q the number of components on these vertices. Put $u=|E|$. A contribution to $J(F_E)$ requires the special edge to be in E and **every** edge of E to be bichromatic. If E contains an odd cycle the latter event is impossible. Suppose E is nonempty and bipartite as an abstract graph. Given the special edge $e\in E$, if there is no further pair of P internal to $V(E)$, the probability of the latter event is exactly
$$
 2^{1+q-v}.
$$
Indeed the v colors are independent apart from the constraint on e, and there are $2^q$ colorings of this bipartite graph crossing all its edges.

One always has
$$
 u\,2^{1+q-v}\le1 .
 \tag{7}
$$
For a connected component with part sizes $a,b\ge1$, the number of edges is at most $ab\le2^{a+b-2}$. For the whole graph use $\sum_i 2^{d_i}\le2^{\sum_i d_i+q-1}$ for $d_i=v_i-2\ge0$, iterating $2^p+2^r\le2^{p+r+1}$. The equality cases in (7) are **a single edge, a pair of adjacent edges, a pair of disjoint edges, or a four-cycle**. For $q=1$ this follows from $x\le2^{x-1}$ with equality only for 1 and 2, with the component complete bipartite. For $q=2$ both summands require exponent zero. For $q\ge3$ the second merge is strict.

For arbitrary further pairings a crude uniform bound for the probability of all E crossing given P and $e\in E$ is $2^{1-v/4}$. Contract the matching pairs, encoding each by an independent fair bit with an offset on one endpoint of e. At least $v/2$ pair variables occur. The crossing conditions are parity constraints. Any loop other than e makes them impossible. Otherwise at most one variable is isolated after removing loops, and the remaining graph equations have rank at least half the number of nonisolated variables, by choosing a spanning forest. Thus for all large enough absolute v the contribution is at most $u2^{1-v/4}/m\le 1/(2m)$. For the remaining bounded v, the conditional chance of a further internal pair is $O(1/h)$, uniformly. By (7) and the finite list of small graphs there is a fixed gap below $1/m$ for every nonequality case when h is sufficiently large.

In the four equality cases themselves, $J(F_E)\le1/m$ **exactly**. With one edge or two adjacent edges there is no further possible pair among the endpoints. For a four-cycle or two disjoint edges the only possible extra pair between the remaining two vertices would itself lie in E, contradicting the required crossing. These observations apply also to ordinary G. For a single edge equality holds.

## 5. Other terms cannot increase the maximum

If there is no nonempty term or the empty term occurs, $J(F)=0$. Otherwise a term M of j edges making a contribution must be in P and must contain the special edge, with probability at most $(2/h)^j j/h$. If the smallest term of size at least two has size k, the total possible extra contribution of all terms of sizes at least two is at most
$$
 D_k=\sum_{j=k}^w\frac jh \left(\frac{2C_B j^3\log^2 h}{h}\right)^j
   =o(2^{-k}/m)
 \tag{8}
$$
uniformly in $2\le k\le w$. To see this, shrink $\alpha$ until the ratio of consecutive summands is below $1/4$. The ratio is at most $2e^3(2C_B)(j+1)^3\log^2 h/h$. Thus $2^k m D_k$ is largest at $k=2$ up to a constant factor and there it is $O_B(\log^4 h/h)$. This proves (8). In particular all cases of §4 with a fixed gap, including no singleton, remain below the claimed maximum.

Take one of the four equality graphs E and a shortest extra term M of size k. Absorption ensures $M\cap E=\varnothing$ as edge sets. For each fixed $e\in E$, condition on e being special. With probability $1-O((k+1)^2/h)$ no other pair of P has both ends in $V(E)\cup V(M)$. On this event all colors on that vertex set except the imposed difference on e are independent. Under the additional requirement that E is all bichromatic, the probability that M is all monochromatic is at least $2^{-k}$. We justify consistency of these equations. Within one nontrivial component of E, any M edge internal to it must join vertices on the same side, since each such component is complete bipartite and M avoids E. These requirements are automatic. If E consists of two disjoint edges, the edges of M going between those components impose consistent equations since M is a matching and using both endpoints of either E edge flips both colors. Vertices outside E have at most one constraint and can be filled in last. Hence at most k further independent equations are imposed. This also covers ordinary G where M might join two vertices on the same side of an E component.

On the described event $F_E(P)=1$, $F_E(Y)=0$, but $F(Y)=1$ due to M. By (7) at equality, averaging over special edges gives a loss of at least $2^{-k}/(2m)$ for large h. By (8) all the possible gains are smaller. We conclude
$$
 J(F)\le 1/m
 \tag{9}
$$
for every approximating DNF. This treats the exact equality issue that a mere big-O estimate could not decide.

## 6. Counting and rigidity

Combining (5) and (9), each coordinate covers probability at most $1/m+h^{-B}$ on the joint test. If $s<m$ their total is strictly below 1 for large h. This contradicts (1). Identity gives the upper bound and proves Theorem 1.

When $s=m$ let $F_i$ be the approximants and $L_i$ the events $F_i(P)=1,F_i(Y)=0$. Then
$$
 \Pr[\bigcup_i L_i]\ge1-mh^{-B},\qquad \sum_i\Pr[L_i]\le1.
 \tag{10}
$$
Consequently each singleton graph $E_i$ must be one of the four equality cases, by the constant gap proved above. No pair of events may have intersection probability greater than $mh^{-B}$, because the sum in (10) minus the union bounds every such intersection.

We may in fact rule out two disjoint edges and a four-cycle for each $E_i$. In each case the special edge in E leaves a disjoint edge of E which may itself be a matching pair with probability at least $1/(2h)$ conditional on the special edge. The loss in §4 for this collision has order at least $1/(hm)$, and (8) with $k=2$ alone need not absorb that entire loss. However §5 shows the net effect of any longer terms is nonpositive relative to $J(F_E)$ itself. Thus this loss contradicts (10).

If two remaining $E_i,E_j$ share e, their union consists of e and at most two edges each incident to e. For bipartite G the union is bipartite. For ordinary G a triangle is possible. We handle the two cases separately.

* In the bipartite case, conditional on e being special and no extra internal pair in the union, which has probability $1-O(1/h)$, the probability that all its edges are bichromatic is bounded below by an absolute positive constant. The two singleton events overlap with probability $\Omega(1/m)$. Each has lost at most $o(1/m)$ from longer terms, by (8) and (10). This contradicts (10). Thus the m sets are disjoint, and they must all be singletons.
* For ordinary G, a configuration of three edges of one triangle gives a genuine extra equality case for several outputs together. The ORs of each two of its edges cover the unique-error test of these three variables disjointly. We address this distinction below before asserting rigidity.

For ordinary G the singleton events with supports $E_i$ differ from the corresponding $L_i$ in probability $o(1/m)$ each. For new hits this follows from (8). For losses it follows by using (10) and adding that same possible gain. The total probability of new hits over all i is $o(1)$, but for a coverage argument on a single edge we need better. The exact bound on losses in §5 gives it. If there is any longer term with minimum length k in $F_i$, then
$$
 \Pr[L_i]\le 1/m - 2^{-k}/(4m)
$$
for large h by (8). By (10) necessarily $\Pr[L_i]\ge1/m-mh^{-B}$, so $2^{-k}\le4m^2 h^{-B}$. The probability that *any* extra term is in P is at most $hD_k/k\le 4hm h^{-B}$ by (6)–(8). This also applies to bipartite G and of course is zero if there are no extra terms. Thus with probability $1-O(hm^2h^{-B})$ every $F_i(P)$ equals the OR on its singleton graph and the singleton events jointly cover the test. Here a distinguishing approximant with no hit of an extra term on P has a distinguishing singleton OR since the latter is bounded above by that approximant on Y.

For a fixed edge e, look at all $E_i$ containing e. No two can have bipartite union, by the same constant-overlap argument as for bipartite G. A singleton containing e must therefore stand alone. Otherwise each occurrence pairs e with another adjacent edge. There must be an occurrence since the special edge has probability $1/m$ and can only be covered by a group containing it. One pair alone would miss half the cases given that special edge, also impossible. Any two of these pairs have to form a triangle, so the second pair is uniquely specified once the first is known, and there are exactly two. Applying this argument to the other two edges forces all three pairwise ORs of that triangle. A fourth OR touching a triangle edge is impossible. Hence the triangles are edge-disjoint. Conversely if a special edge of a triangle is bichromatic, exactly one other edge of the triangle is bichromatic. Thus precisely one of the three pairwise ORs distinguishes the test. Even on an arbitrary odd cut, every crossed matching edge in such a triangle yields a distinguishing OR. Some matching edge always crosses an odd cut. This proves exact attainability of the full classification.

Finally the above estimates bound the probability of an extra-term hit anywhere on P by $O(hm^2h^{-B})$. Except for that event and the errors in (5) over m coordinates, $g(P)\le T(P)$ and $g(Y)\ge T(Y)$. Every test has to be separated by g and has exactly one separating coordinate under T. Hence g retains that coordinate in both directions. For each P, every coordinate with $T_i(P)=1$ is special on the joint test with conditional probability at least $1/(2h)$. In the triangle case the other vertex is paired outside the triangle, so conditional on the relevant matching edge being special, either of the two other edges can be the second crossing with probability one half. Therefore the probability of a missing coordinate of $T(P)$ in $g(P)$ is at most $2h$ times the total exceptional probability just bounded. Taking $B>A+15$ with $B\ge40$ proves Theorem 2. $\square$

## 7. Limitations and applications

The identity of Theorem 2 on the positive distribution cannot be promoted to all words. For instance, add one designated perfect matching term by OR to every original variable. It never succeeds on an odd cut and can change that particular positive code. In the bipartite case one may also replace an edge bit $x_{ij}$ by
$$
 x_{ij}\ \vee\ [\deg(i)+\deg(j)>h].
$$
On a perfect matching this changes nothing for $h\ge2$. On an odd coloring with more left than right 1s, some matching edge joins a left 1 to a right 0. Its endpoints have degree sum less than h in Y. The case with more right than left 1s is symmetric. The two counts cannot be equal. Thus all pairs are separated even though the other direction of crossed edges can become 1. The thresholds are polynomial-size monotone gates after ordinary fan-in reduction. This verifies the need for a one-sided statement on Y.

A cut through a monotone circuit separating matching from odd cuts must therefore have at least m distinct communicated bits as long as the part producing each cut bit meets (2). Indeed the remainder is a monotone function of the cut, provided all input dependencies go through the cut. No bounded-depth assumption on the remainder is needed. Similarly a sparse graph with at most L usable edge positions cannot implement the full $K_{h,h}$ separator via these monotone coordinates unless $h^2\le L$. With a linear-size sparse template this bounds h by $O(\sqrt L)$ in terms of template size. The $\Theta(\sqrt{L/\log L})$ target of [Te](ODD_EXPANDER.md) is close on that particular route. This restriction does not apply to reductions using negations, several conjunctions of target instances without counting all their bits, or a different hard family of positives and negatives. It does not bound general branching-program size.

## 8. Exponential accuracy at the dimension threshold

There is an absolute choice of $\alpha$ in (2) for which the bounds $h^{-A}$ in Theorem 2 can be replaced by $2^{-\Omega(w)}$. We record the argument separately since a second use of the gate approximation requires slightly more care. Use $B=60$ in the earlier proof. Write $F_i^*$ for the result of the first stage *before* the second stage. In the first stage, for each intermediate family on which replacements are performed, also allow the following operation. Take a common submatching L of some of the terms, consider their distinct remainders of any fixed positive size j, and pluck their remainders if there are more than $R^j$, adding L back to the new core. The number of remaining total terms strictly decreases. Remainders are matchings disjoint from L, and the new negative error is bounded by the same sunflower probability even without conditioning on L. Apply until none of these operations is possible, including $L=\varnothing$. Discarding long terms and deleting absorbed terms preserve the local caps. The counts of operations already used allow this strengthened first stage. In particular
$$
 \Pr[g_i(P)>F_i^*(P)]+\Pr[g_i(Y)<F_i^*(Y)]\le 2^{-7w}
 \tag{11}
$$
for all large h since $2R/h\le2^{-10}$, including the factor $2^w$ for all gates and (4) for the negative marginal. Run the second stage as usual. It only enlarges the DNF.

At $s=m$ the preceding argument applies unchanged. Denote the canonical singleton set for i by $E_i$ and its OR by $T_i$. After absorption any extra term in the second-stage $F_i$ has length at least $50\log_2 h$ for large h by $2^{-k}\le4m^2h^{-60}$. Every term of $F_i^*$ contains some term of $F_i$ since $F_i^*\le F_i$ on the entire cube. Thus every term of $F_i^*$ avoiding the edges of $E_i$ has at least this length. Each singleton of $F_i^*$ belongs to $E_i$.

Conversely, suppose $e\in E_i$ is not a singleton of $F_i^*$. Conditional on $e\in P$, the probability of satisfying a term containing e is at most
$$
 \sum_{j\ge1}(2R/h)^j<1/10,
$$
by the new local cap with $L=\{e\}$ and the uniform conditional matching law. No term containing another member of $E_i$ can succeed at the same time as e since any other such member is adjacent to e. The unconditional chance of hitting a term avoiding $E_i$ is bounded by $\sum_{j\ge 50\log_2 h}(2R/h)^j$. Even divided by $\Pr[e\in P]=h/m$ this tends to zero. But by (3) already proved at $B=60$ with, say, $A=10$, and (11), $F_i^*(P)$ must be 1 with conditional probability tending to one. Contradiction. Hence the singleton terms of $F_i^*$ are exactly $E_i$.

Now suppose $F_i^*$ still contains an unabsorbed extra term of smallest length k. We have $50\log_2 h\le k\le w$. The possible gain over $J(T_i)$ is at most
$$
 \frac1h\sum_{j=k}^w j(2R/h)^j=o(2^{-k}/m).
$$
The same proof of §5 gives a loss at least $2^{-k}/(2m)$. Thus $J(F_i^*)$ has deficit at least $2^{-w}/(4m)$ from $1/m$. All the other first-stage approximants have $J(F_j^*)\le 1/m$ by the same argument. This contradicts (1) and (11) since $m2^{-7w}<2^{-w}/(4m)$. The first-stage DNF after absorption is exactly the canonical OR, for every i. Applying (11) directly and repeating the last paragraph of §6 gives total error $O(hm2^{-7w})=2^{-\Omega(w)}$. In particular the same $\alpha$ works for all fixed inverse powers in (3). This finishes the strengthened rigidity result.

## 9. Finite audit and small exceptions

[Independent enumeration](scripts/audit_wires.py), [output](audit/wires_results.json), evidence F. The program enumerates all perfect matching, special edge and color choices through h=4 in both graph types. It tests every nonempty singleton-term graph through h=3, and all with up to four edges at h=4. It also checks 2,295 compatible extra-term cases on eight vertices, 13,944 triangle-map tests and 3,280 tests of the asymmetric negative example, including 114 altered cuts. The upper bound of §4 for an OR in the ordinary graph **does need** the large-size qualification. At h=2 the largest observed $mJ$ is $3/2$, and at h=3 it is $5/4$. This is consistent with the bounded-vertex collision error used there. No infinite result relies on these finite values.
