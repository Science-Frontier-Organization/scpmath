# Average negation width, ambiguity and the sampling law

审查稿 · Working paper　[O · 典型极小证书、歧义与平均成本](../units/O.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review draft O. [Moment bound on paths](../source/AMBIGUITY.md), [enumeration](../source/UNIFORM.md), [forest construction](../source/AVERAGE.md). The width on a prime implicant and its average are those of [Jukna and Lingas, Definitions 1.2–1.3 and §7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol126-stacs2019/LIPIcs.STACS.2019.41/LIPIcs.STACS.2019.41.pdf).*

## Abstract

On all three families below, the least possible average width plus $d$, at ambiguity at most $K$ and unrestricted size, has order $d+M K^{-1/d}$. On a uniform perfect matching, cheap witnesses are exponentially exceptional in small sound programs even without an ambiguity restriction. But for Odd, averaging over **all labeled prime implicants** permits the mean to tend to zero for polynomial-size programs. We give the counting and witness constructions separately.

## 1. The ambiguity tradeoff

Use a nonconstant monotone Boolean function of $M$ bits. Let $\mathcal M$ denote its distinct labeled minimal positives and $d$ an upper bound on their sizes. On input $A$ measure the minimum number of distinct negated variables on one accepting path. Let $\bar r$ be its mean over $\mathcal M$ and $r$ its maximum over all positives. Ambiguity at most $K\ge1$ counts, on **each input**, actual accepting paths including edge identities. It suffices to count simple paths, since we erase loops before selecting witnesses. Any stronger bound on finite accepting walks suffices too.

Take a sound program and choose one cheap path on each minimal input admitting one, before exposing a product input. Each selected path has positive support exactly $A$, since opening only its positive tests still enables it. Thus paths from different $A$ are distinct. For independent bits of bias $p$ and negative supports $Z_A$,
$$
 K\ \ge\ \sum_{A\ {\rm selected}} p^{|A|}(1-p)^{|Z_A|}.
$$
This is linearity of expectation. For a uniform sample of the family the probability of cost at most $R$ is bounded by
$$ K/(|\mathcal M|p^d(1-p)^R). \tag{1}$$
The same holds for any nonempty subfamily with its own size in the denominator. For a correct program taking a cheapest path everywhere, convexity gives $K\ge|\mathcal M|p^d(1-p)^{\bar r}$. Neither bound uses the number of states.

We will have $|\mathcal M|\ge (a_0 M/d)^d$ for an absolute $a_0>0$ and $d/M\to0$ in each of the following families.

* For relational generation on $N$ names take $M=N^3$ and $d=N-1$. Each vertex $v=2,\ldots,N$ has one rule with two ordered parents below $v$, and we require each nonsink to appear somewhere as a parent. All vertices are generated and needed by the sink. Assign each $u$ descending from $N-1$ to 1 to one fresh legal parent slot. There are $2(N-u)-(N-1-u)$ choices, giving at least $d!$ assignments. Among the remaining $d$ slots, the $j$th smallest number of legal fillings is at least $\lceil j/2\rceil$, giving at least $d!/2^d$ completions. Marking one appearance of each required label overcounts by at most $2^d$ by the arithmetic-geometric mean with total occurrences $2d$. Hence the count is at least $(d!)^2/4^d$. An arbitrary minimal relation has at most $d$ rules by retaining only first derivations ancestral to the sink.
* On $K_{2n}$ or $K_{n,n}$ let $M$ count edges. For perfect matching take $d=n$ and use at least $n!$ matchings. For Odd take $d=2n-1$. Its minimal inputs are exactly spanning forests with all degrees odd. The spanning subgraph argument in [N](N_ODD.md) permits removing cycles. In the reverse direction deleting any tree edge produces two odd parts by the degree sum on either side. For odd $n\ge3$ use a path of $n-1$ degree-three vertices, attaching one leaf to every interior point and two to each end. This balances the two sides. For even $n\ge4$ use the previous odd parameter and add an isolated pair. Permutations on the two sides give at least $(n!)^2/16$ forests, since a path reversal, swaps of end leaves and the extra pair give at most 16 automorphisms. The factorial lower bound $(n/e)^n$ suffices in both graph models.

Write $k=K^{1/d}$ and $A_0=4/a_0$. In (1) use $p=A_0d/M\le1/2$ and $R=cM$ with $2A_0c\le\ln 2$. Since $\ln(1-p)\ge-2p$, the event has probability at most $K2^{-d}$. Replacing $p$ by $A_0kd/M$ and $R$ by $cM/k$ gives $2^{-d}$ whenever the new $p\le1/2$. Otherwise $d$ already dominates a constant times $M/k$. Thus $d+\bar r=\Omega(d+M/k)$ for correct programs.

For the reverse bound a decision tree suffices for $k<2e$. Otherwise split all coordinates into $q=\min(M,\lfloor dk/e\rfloor)$ nearly equal groups. For each choice of $d$ groups run a separate deterministic decision tree, in parallel as nondeterministic alternatives. It evaluates the function with all unchosen coordinates zero. This is sound by monotonicity, and covers every minimal positive, hence every positive. There are at most $(eq/d)^d\le K$ choices, each reading at most $d\lceil M/q\rceil=O(d+M/k)$ bits. Consequently both $d+\inf\bar r$ and $d+\inf r$ have the claimed order at ambiguity at most $K$. The trees may be enormous. For $K\ge|\mathcal M|$ direct enumeration permits zero negative cost, so the additive $d$ matters.

## 2. Labeled sampling and a constant for generation

On a minimal relation keep a first production per needed vertex and trace ancestors from the target. Minimality forces equality to this acyclic system. Depth-first expansion from the target creates an internal vertex on first visit and completes it **after** the two ordered parents. Already completed vertices, including the source from the start, become references. Active ancestors cannot recur. Conversely any such structure, with root labeled $N$ and distinct other internal labels from $2,\ldots,N-1$, gives a unique minimal relation. The source is the first leaf. Distinct vertices may have equal expansions. This is a relaxed tree in the sense of [Elvey Price, Fang and Wallner, Definition 2.1](https://arxiv.org/pdf/1908.11181v3#page=4). With $c$ completed vertices and $i$ internal ones to create,
$$
 T(0,c)=c,\quad
 T(i,c)=\sum_{a=0}^{i-1}T(a,c)T(i-1-a,c+a),\qquad r_i=T(i,1).
$$
The root and ordered child roles fix every reached vertex. Assigning labels in creation order gives
$$
 |\mathcal M_N|=\sum_{i=1}^{d}(N-2)_{i-1}r_i,\qquad
 |\mathcal M_N^{\rm full}|=(d-1)!r_d,
$$
with falling factorials. A new root with old tree on the left has $i$ choices of right reference, so $r_i\ge i r_{i-1}$. The term missing $j$ vertices relative to the full one is at most $1/(j!(d)_j)$. The chance of any missing vertex is at most $(e-1)/d$, and that of missing $\varepsilon N$ or more is $2^{-\Omega_\varepsilon(N\log N)}$. In particular the box of rules from two generated vertices to a nongenerated one has size at most $N^2j$.

By [the same paper, Theorem 1.1](https://arxiv.org/pdf/1908.11181v3#page=2), $r_d=\Theta(d!4^d d\exp(3a_1 d^{1/3}))$ with $a_1$ the largest real zero of Ai. For either family $\ln|\mathcal M|/d=2\ln N+\ln4-2+o(1)$. If $k=o(N^2)$ and $0<c<4/e^3$, use $R=cN^3/k$, $p=d/(d+R)$ in (1). Then $\ln p=\ln k-2\ln N-\ln c+o(1)$ and $(R/d)\ln(1-p)=-1+o(1)$. The event probability is at most $\exp(-d(\ln(4/(e^3c))+o(1)))$. Thus $\liminf k\bar r/N^3\ge4/e^3$ for correct programs. Optimality of this constant is open in this record.

For comparison let $E(s,t)$ count length-$t$ words on $s$ symbols in which all multiplicities are even. Start from $E(0,t)=[t=0]$ and sum $\binom tj E(s-1,t-j)$ over even $j$. Using Prüfer codes and splitting off the component of the least vertex gives ordinary forest count
$$
 F(m)=\sum_{2\le a\le m,\ a\ {\rm even}}
 \binom{m-1}{a-1}E(a,a-2)F(m-a),\quad F(0)=1.
$$
For bipartite counts $G(l,h)$, split off the component of the least left vertex. Sum over odd $1\le a\le l,\ 1\le b\le h$ the terms
$$\binom{l-1}{a-1}\binom hb E(a,b-1)E(b,a-1)G(l-a,h-b).$$
Set $G(0,0)=1$ and the other empty-side counts to zero. In a bipartite tree repeatedly delete the least leaf until two vertices remain, recording its neighbor in the word of the neighbor's side. Each vertex occurs degree minus one times. Decode by choosing the least remaining vertex absent from both residual words and consuming the opposite word's head. With more than two vertices, a solitary vertex on one side still occurs in its own word, so it cannot be removed. Total residual word length is the number of vertices minus two. This proves the inverse and the stated word lengths.

Every recurrence uses polynomially many relevant entries with $O(m\log m)$-bit counts for size parameter $m$ (take $N$ for relations). Partition ranks by sum terms and split product ranks by quotient and remainder. Choose ordered labels or subsets by lexicographic unranking. A uniform rank by rejection from fair bits gives exact expected polynomial-time sampling. The recorded seeded checks test the implementation on finite cases.

## 3. Two different means for graphs

A De Morgan circuit proof tree chooses a true child of each OR and all children of each AND, down to literals. Its cost counts distinct negative variables. The proof of [N §§2–4](N_ODD.md) applies directly to proof trees, already at the original smaller cutoff $\log(S+2)\le c n^{1/24}/(\log n)^{2/3}$. In the hidden restriction, fix forced bits, replace the remaining negative leaves by false, and keep positive leaves. The chosen tree survives if all tested zeros in the template were forced. A monotone separator would now be obtained without reachability squaring. Internal NOT gates can first be expanded by carrying both polarities of each gate. Costs refer to the resulting proof trees.

For any monotone function between Match and Odd, matchings are minimal positives. They give linear worst width in the number of edge bits for polynomial-size programs or circuits. For Match they are all the minimal positives, so even the mean is linear. Polynomial-size circuits exist by polynomial-time matching. This does not assert small branching programs for Match.

For Odd the mean can be $O_A((\log m)^{-A})$ for any fixed $A>0$ with a suitable polynomial-size program, $m=2n$. We prove this for both graph models.

### Forest tail moments

In a uniform labeled all-odd forest let the decreasing component orders be $s_i$ with zeros appended, and $R_i=m-\sum_{j\le i}s_j$. For fixed even $a$,
$$\mathbb E\prod_{i=1}^a R_i\le C_a.$$

For ordinary forests replace an edge $uv$ in component $i$ by $uw,wv$ with $w$ elsewhere. Give this operation weight $1/(\deg w+2)$ using the old degree. A tree of order $s$ contributes at least $s^2/(4s-2)\ge s/4$ by Cauchy–Schwarz. Hence total outgoing weight is at least $\sum_i(s_i-1)(m-s_i)/4\ge mR_1/8$ over actual components. Reverse choices use a vertex and two unordered neighbors. The incoming weight is at most $\sum_w\binom{\deg w}2/\deg w\le m$ in the new forest. A merge leaves new $R_j$ at least old $R_{j+1}$, since the largest $j$ new components cover at most $j+1$ old ones. Sum the outgoing lower bound multiplied by $\prod_{i=2}^a R_i$ over forests, then count by destinations with multiplicity. This removes one factor at cost 8, giving $C_a=8^a$.

For bipartite forests take a left-to-right edge $uv$ of component $i$, a right vertex $x$ of $j$ and a left vertex $y$ of $k$ in three distinct components. Replace $uv$ by $ux,xy,yv$. Degrees of $x,y$ rise by two. The reciprocal product of their new degrees is the weight. Reverse choices use $xy$ and an additional neighbor at each end, yielding incoming weight at most $m$. Write $\rho_j,\ell_j$ for sums of reciprocal old degrees plus two, meaning $\sum_v1/(\deg v+2)$, on the respective right and left parts. Totals $\rho,\ell$ are each at least $m/8$, and $\rho_j+\ell_j\ge s_j/4$. Outgoing weight is at least
$$ (R_2/2)\sum_{j\ne k}\rho_j\ell_k.$$
If one side has no component of weight over half its total, the sum is at least $\rho\ell/2$. Distinct majority components give at least $\rho\ell/4$. A common majority component gives at least $(m/16)\sum_{\rm others}(\rho_i+\ell_i)\ge mR_1/64$. Thus the sum is always at least $mR_1/256$. Merging three leaves new $R_j$ at least old $R_{j+2}$. Counting as before takes off two factors for 512, giving $C_{2a}=512^a$.

### Witnesses with few paid edges

Fix an even $b\ge4$ and choose from one to $b$ distinct ordered anchors. For each vertex either prove by a positive path that it belongs to an anchor component, assigning it to that anchor, or verify an anchor-free even component by the local test below. Require even assignment counts at all anchors except the first. When inspecting a candidate adjacency $uw$ the local test may use the actual bit or skip this directed entry by proving a positive path from $w$ to the **first** anchor.

In every component outside that first component no true internal edge can be skipped. A crossing edge is absent regardless of skipping. Thus all local observations in such a component are exact. A component containing other anchors but no first anchor must consist of their assignments, and hence is even. An anchor-free component must pass the exact local test. The first component is then even by subtraction. No consistency of repeated guesses inside it is needed.

For the local test start at a true arc leaving the vertex and follow the cyclic successor of the incoming neighbor in the ordered list at each successive endpoint. Reject for failed transitions or failure to return to the initial arc within $m^2$ steps. Replay to check inclusion of the reverse of every visited arc, to count distinct tails by scanning vertex indices, and to exclude all anchors. Require even count. Only inspect adjacency lists of reached vertices. With exact observations, closure under reversal and successor includes every outgoing arc of every reached vertex, so this checks the entire component. On trees a single orbit suffices, by inserting both arcs of each added leaf into the orbit of the smaller tree. Isolated vertices cannot start. Replays, positive paths of length at most $m-1$ and counters use logarithmic space and polynomial time.

On a minimal forest use anchors in the largest up to $b$ components, in order. Use assignments there and local tests elsewhere, skipping entries directed toward the largest component via positive paths. Distinct negative cost is at most $R_1R_b$.

### A zero-cost alternative for small tails

Let $t$ be the largest power of two at most $\log_2 m$ and $r_0=\lfloor\sqrt t\rfloor$. Guess and retain a binary Toeplitz map from vertex numbers $0,\ldots,m-1$ to $t$ colors. It needs $\lceil\log_2m\rceil+\log_2t-1$ bits for large $m$. A nonzero difference has uniform image by solving for distinct diagonal parameters row by row from its first nonzero coordinate. A union bound gives a map injective on any fixed set of at most $r_0$ vertices.

Keep the $t$ processed-color flags. In one step assign all vertices of a fresh color to anchors by positive paths, or select one vertex from each of two fresh colors, connect the pair by a positive path, and assign all remaining vertices of those colors to anchors. Mark the processed colors. Require even counts at **all** anchors. Each vertex occurs exactly once as an assigned vertex or pair endpoint, proving soundness. When $R_b\le r_0$ color the residual vertices injectively, pair within each residual even component and assign the large components to their anchors. This branch uses only positive tests.

Combine the two branches with a general correct log-space test. Over all minimal inputs the mean is at most
$$
 \mathbb E[R_1 R_b\,1_{R_b>r_0}]
 \le C_b/r_0^{b-2}=O_b((\log m)^{-(b-2)/2}).
$$
Choose even $b\ge2A+2$. A layered reachability circuit preserves a witnessing path's literal set in one proof tree. The polynomial size exponent can depend on $A$. By §1 the cheap mean is incompatible with low ambiguity. For example a mean tending to zero forces at least $(1-o(1))|\mathcal M|$ accepting paths on the all-ones input. Even for OR, two distinct singleton paths of an unambiguous program must include a test negating one of the two indices across them, or both survive on their union. Summing pairs forces mean at least $(M-1)/2$. Unambiguous recognition need not preserve negative cost.
