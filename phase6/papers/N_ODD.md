# Negative tests on a uniform perfect matching

审查稿 · Working paper　[N · 普通图与二分图上的 Odd](../units/N.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review draft N. [Original bounds](../source/ODD.md), [linear bound](../source/ODD_LINEAR.md) and [larger size range](../source/ODD_EXPANDER.md). All local asymptotic assertions are paper proofs under review. Logs are binary unless denoted by ln.*

## Abstract and statement

Let $E$ be the edges of $K_{n,n}$ or $K_{2n}$ and let $\mathrm{Odd}$ accept precisely when every component has even order. A directed signed branching program with $S$ vertices must reject every Odd negative. It may miss positives. Write $c_B(X)$ for the minimum number of distinct absent edges tested on any accepting walk, infinity for rejection.

**Theorem N.** There are absolute positive $c_0,c_1,c_2$ such that for all large $n$, if
$$
 \log(S+2)\le c_0 n^{1/6}/(\log n)^{5/6},
 \qquad X\text{ is a uniform perfect matching},
$$
then $\Pr[c_B(X)\le c_1 n^2]\le 2^{-c_2 n}$. Here the only edges present are those of the matching. The same input law works simultaneously as a hard distribution for every such program. The event and its probability are defined separately for each program.

For correct polynomial-size programs this gives worst-case cost $\Theta(n^2)$, even on minimal positives. These programs exist. By [Reingold](https://omereingold.wordpress.com/wp-content/uploads/2014/10/sl.pdf), scan pairs to count each component modulo two in deterministic log space. Odd is monotone, and a spanning forest of any positive is a certificate of at most $2n-1$ edges. Equivalently there is a spanning subgraph with all degrees odd. Necessity of even component orders follows by summing degrees. For sufficiency decide each parent edge from the leaves upward to make the child's degree odd. The root follows by parity. On an odd total number of vertices the predicate is constant false.

## 1. External input and an earlier bound

In the bipartite problem with $h$ vertices on each side, every binary monotone circuit accepting all perfect matchings and rejecting Odd negatives has log size $\Omega(H(h))$, where $H(h)=(h/\log^2 h)^{1/3}$. This uses the support observation of [Cavalar et al., v2, §3 and §3.3, pp.5–8](https://arxiv.org/pdf/2507.16105v2#page=5). The negative support consists of odd cuts, which have an odd component even when one color has no edges. The contradiction in the approximation argument applies whenever $\log^3 S_{\rm circ}\log^2 h=o(h)$, also along a subsequence. This yields the stated absolute constant. With only the coarser exponent $h^{1/3-o(1)}$ one should use $\log(S+2)\le n^{1/6-\xi}$ for any fixed $0<\xi<1/6$. A bound with small-vertex-cover negatives cannot simply be substituted. The union of two full stars centered on opposite sides is connected and Odd positive but has matching number at most two.

For orientation, replace each base vertex by a connected cluster of the same odd order, contracting each cluster for the reverse implication. In the ordinary graph take the largest odd $c\le n/h$ and all $c^2$ intercluster edges for each base edge. In the bipartite graph take $2t$ leaves on the original side and a center on the other, with $t=\lfloor(n/h-1)/2\rfloor\ge1$. Use leaf pairs and center pairs, giving $4t^2+1$ legal edges per block. The two sides balance and leftovers are fixed disjoint pairs. Every nonpadding component has the original parity. For $h=o(n)$ both widths are $\Theta(n^2/h^2)$. With $h=\lceil\log^{3+\eta/2}(2n)\rceil$ and fixed $\eta>0$, [L §3](L_PROJECT.md) already yields $\Omega_\eta(n^2/\log^{6+\eta}(2n))$ for correct polynomial-size programs. The following argument avoids both the loss and the artificial distribution.

## 2. Random subsets and a graph with private paths

If $\mathcal F\subseteq[K]^m$, call $W$ shattered if all words on $W$ occur in its restrictions. Independent retention with probability $1/K$ gives
$$
 \Pr[W\text{ shattered}]\ge|\mathcal F|/K^m.
$$
Indeed, for union $U$ and intersection $I$ of last-letter sections, $|\mathcal F|\le(K-1)|U|+|I|$. Shattered sets from the union omit the last letter, and ones from the intersection can include it. Induction from dimension zero gives the weighted count with weight $(K-1)^{m-|W|}$ for each shattered set. Divide by $K^m$.

Set $C=10^4$, $q=10^{10}$, $d=q^3$, $K=q^3-(q-1)^3$. Thus $d/K>30000C$. For a large multiple $M$ of $K$ let $m=(1+30C)M$. We need a graph on $m$ vertices of degree at most $d$ such that with failure probability $\exp(-\Omega(m))$ its retained vertices contain an odd-length subdivision of **each** subcubic graph on at most
$$u=\left\lfloor M/(5000K\log M)\right\rfloor$$
vertices. The models for different graphs may overlap.

Take $M$ principal vertices and $CM/K$ separate cliques each split into three groups of $10K$ auxiliary vertices. Each auxiliary vertex makes $10K$ independent uniform choices of principal neighbors with replacement. Erase all edges incident to principal vertices chosen over $d$ times, collected in $D$. Ignore parallel edges. Auxiliary degree is below $40K<d$. For a fixed set of $r=\lceil M/(100K)\rceil$ principal vertices to be overloaded takes at least $dr$ hits with mean $300CKr$. The binomial upper bound $(e\,300CK/d)^{dr}$ times $2^M$ is exponentially small in $M$. Thus $|D|\le M/(100K)$ except with this error.

Condition only on the retained principal set of size $a$, which lies between $M/(2K)$ and $2M/K$ except with exponentially small probability by binomial concentration. Use the records **before erasures**. In each clique take the first retained member of each group, $x,y,z$. Require all three and that $x,y$ each chose a retained principal neighbor. Success probability is at least $(1-e^{-10})^3(1-e^{-5})^2>1/2$. Their respective first such neighbors $v,w$ are independent uniform retained principal vertices given success. Clique records are independent. Make the simple auxiliary graph of edges $vw$, ignoring loops, keeping one private record per edge. Any two disjoint sets of size at least $a/10$ are joined except with total failure probability
$$3^a e^{-CM/(100K)}\le 3^a e^{-Ca/200}.$$
After erasing $D$ there are still at least $0.98a$ vertices and all large-set crossings among survivors remain. No independence conditional on $D$ was used.

For clarity, the deterministic step is [Te2](../source/ODD_EXPANDER.md), adapted from [Krivelevich, Theorem 8.1](https://www.claymath.org/wp-content/uploads/2022/03/Krivelevich-Clay-Lecture.pdf#page=18). Maintain discarded vertices $A$, used connected branch sets with union $B$, and remaining vertices $C'$ with $|N(A)\cap C'|\le |A|/10$. Start with all remaining. Choose an unrepresented target vertex. Discard a represented neighbor's entire branch set if it has no neighbor left in $C'$. Failing that, discard any nonempty subset of $C'$ of at most half its size with external neighborhood there less than a tenth its size. Otherwise balls grow by factor 1.1 up to half, so two shortest paths connect the at most three required contacts in at most $100\log a$ vertices. Use a singleton if necessary. This yields the next branch set. Discarding preserves the invariant and adding a branch only shrinks $C'$. Since $u\le a/(2000\log a)$, $|B|\le a/10$. If $|A|$ first reached $a/10$ it would be at most $0.55a$, leaving at least $(0.98-0.55-0.1-0.055)a>a/10$ nonneighbors, impossible. Thus the process never runs out of vertices. The integer $2|A|+|B|$ strictly increases and is bounded.

Use a tree within each branch set and the median of at most three contacts as center, taking a repeated contact itself or either of two. This gives internally disjoint paths, permitting zero-length arms. Replace each used auxiliary edge by $v,x,y,w$ or $v,x,z,y,w$ using its private record. Arrange one length three and the rest length four on each target edge. This proves the subdivision property. The joint failure estimate for the random graph and subset lets us fix a graph with the same upper bound on conditional failure over subsets.

## 3. Realizing the matching restriction

Replace each vertex of that graph by $d$ left and $d$ right physical vertices indexed separately by $\mathbb Z_q^3$. Assign incident edges distinct slots there. A label is a triple with at least one coordinate **equal to zero**, giving $K$ choices. At vertex $v$ send each port $p$ to slot $p+t_v$ on its own side. Across a graph edge match the corresponding slots left to right in both directions. At a vacant slot match the two local sides. Every word $t$ gives a perfect matching $X(t)$. For any at most three desired slots $i,j,k$, repeating if necessary, port $(i_1,j_2,k_3)$ can be sent to any one of them by a permitted label. Only one port per graph vertex must be controlled.

Given $n$ take the largest multiple $M$ of $K$ with $dm\le n$, and pad by fixed pairs. For large $n$, $M,m=\Theta(n)$. The union $R$ of matching supports has size $b\le B_0 n$ for $B_0=d^2+d+1$, by counting possible partners of each left port. Use the very same template in the ordinary graph.

Let a sound monotone program on $R$ accept exactly the label family $\mathcal F$ among these matchings. Suppose it shatters a good $W$ from §2. Put $h=\lfloor\sqrt u/3\rfloor$. Replace each vertex of $K_{h,h}$ by a path on $2h-1$ vertices, one odd position per incident edge. Connect corresponding positions. The resulting graph has at most $u$ vertices and maximum degree three. Choose its odd-length subdivision inside $W$. The original sides at odd positions determine a bipartition extending along each path. At every subdivision vertex choose a single port of that color with the slot property above, forming the set $Q$ of chosen ports.

Every matching covering exactly this subdivision can be realized on $Q$ by an accepted word. The two labels at matched neighbors send the selected ports to their mutual slots. Other labels on $W$ are arbitrary. Shattering extends the assignment. All of $Q$ is matched inside $Q$, and the opposite direction on each used pair uses other ports.

Isolate $Q$ and open all edges of $R$ outside it. Inside $Q$ open exactly the subdivision edges, except that each old cross edge has the first edge of its path, starting from the old left side, set to its input variable. A base matching extends along each vertex path by removing one odd position and pairing the two even remainders. Subdivided matched edges can be paired along their entire paths, unused ones internally, avoiding any disabled first edge. The resulting input contains an accepted matching and is accepted by monotonicity. For a negative, each vertex was replaced by an odd number of vertices and subdivision adds an even number per edge. All internal vertices of a disabled cross path stay on its right end. Thus a base odd component stays odd and is isolated from the exterior. This forces rejection.

The restriction would separate the inputs of §1. Repeated Boolean matrix squaring costs log size $O(\log(S+2)+\log n)$ after duplicate labels are removed. But $h=\Theta(\sqrt{n/\log n})$, giving $H(h)=\Theta(n^{1/6}/(\log n)^{5/6})$. For sufficiently small $c_0$ this contradicts §1. By §2 the accepted fraction of words is at most $2^{-\delta n}$ for some fixed $\delta>0$.

## 4. Forgetting the template

Draw the word and independently relabel vertices by a uniform permutation $\tau$, separately within the two sides in the bipartite case. The actual matching $X=\tau X(t)$ is uniform by transitivity. For fixed $\tau$ set all outside bits to zero. Also zero $\tau Z$ for any $Z\subseteq R$ of size at most $\lfloor\varepsilon n\rfloor$. Delete every remaining negative edge of the program. Any resulting success on $y$ implies original success on $\tau(y\setminus Z)$, hence soundness by monotonicity of Odd. Choose $\varepsilon$ small enough that $B_0h_2(\varepsilon/B_0)<\delta/2$, with $h_2$ binary entropy. Summing §3 over the choices of $Z$ bounds the probability of any such success on the sampled matching by $2^{-\delta n/2}$.

Conversely reveal only $X$ and select a cheap accepting walk by a fixed rule if one exists. The stabilizer of $X$ acts transitively on nonmatching edges, by a common permutation of pairs and, in the ordinary graph, independent endpoint flips. The conditional law of $\tau R$ is invariant under it. Each absent edge has inclusion probability $(b-n)/(|E|-n)\le2B_0/n$. The expected number of distinct queried zeros in the template is at most $2B_0c_1n$. If $c_1\le\varepsilon/(4B_0)$, with probability at least one half their inverse images form an allowed $Z$. Every positive test survives, and every negative test has been fixed true. Thus the cheap-event probability is at most $2^{1-\delta n/2}$, as claimed. The sampler needs no auxiliary graph, only a uniform permutation, implementable exactly with expected polynomial time and rejection sampling.

## 5. A check on tail order

For fixed $c>0$ split the pairs into $k>2/c$ nearly equal block sizes $a_i$. Check that every vertex has degree one within its designated block, ignoring edges between blocks. The test is sound, costs at most $\sum_i2a_i^2\le2n^2/k+O_k(1)$ and uses log space. On failure run the general decision algorithm. The fraction of matchings respecting the blocks is $\prod_i a_i!/n!\ge k^{-n}$ in the bipartite case. In the ordinary case it is $\binom n{a_1,\ldots,a_k}/\binom{2n}{2a_1,\ldots,2a_k}\ge k^{-2n}$. Hence the exponential order in the theorem cannot be improved uniformly for a fixed positive cost fraction. This check makes no assertion about the largest admissible program size.
