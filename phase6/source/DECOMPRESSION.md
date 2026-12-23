# Size, register order and height of uniformly random compacted trees

审查稿 · Working paper　[E · 均匀压缩树的解压规模](../units/E.md) · [版本与勘误 · Edition notes](../EDITION.md)

Research draft, 22 December 2026. Local proof, grade C. This manuscript gives order bounds, including for expectations. It does not identify a leading constant or a limiting distribution. An independent referee check is pending. Initial notes (omitted) record the route from minimal positive instances of relational generation to this question.

## Abstract

Fix an arity $k\ge2$. Choose an ordered compacted full $k$-ary tree uniformly at compressed size $n$, counting internal vertices. With probability $1-\exp(-\Omega(n^{1/3}))$ its decompressed tree has $\exp(\Theta(n^{1/3}))$ leaves, Horton–Strahler order $\Theta(n^{1/3})$ and height $\Theta(n^{2/3})$. All fixed positive moments of the number of leaves are $\exp(\Theta(n^{1/3}))$. The assertions also hold for relaxed trees, where isomorphic expanded subtrees need not be identified. We count marked paths by disjoint suffixes of a postorder word. A lower bound comes from repeated merges of two large earlier expansions in blocks of length proportional to $n^{2/3}$. The case of unrestricted compacted trees addresses the third question in [Wallner, Annals of Combinatorics (2026), §8.1](https://link.springer.com/article/10.1007/s00026-026-00816-y) at the level of exponential order. His Theorem 3.1 treats the chain subfamily and gives a more precise asymptotic there.

## 1. Objects and theorem

A relaxed ordered $k$-ary tree is an ordered rooted acyclic graph with one sink, all vertices reachable, and $k$ ordered children at each non-sink. Repeated children are allowed. We count up to order-preserving rooted isomorphism. Size $n$ counts non-sinks. Expanding a sink gives one leaf. Expanding a non-sink makes a new internal node with recursively expanded children, using separate copies on every occurrence. In a compacted tree different vertices have different expansions. This is the usual full sharing of equal ordered subtrees. The conventions agree with [Elvey Price, Fang and Wallner, Definitions 2.1–2.2, p.4](https://arxiv.org/pdf/1908.11181v3#page=4) in arity two and [Ghosh Dastidar and Wallner, Definition 3, p.15:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol302-aofa2024/LIPIcs.AofA.2024.15/LIPIcs.AofA.2024.15.pdf#page=2) for relaxed trees of fixed arity.

Let $L$ be the number of expanded leaves and $H$ the maximum root-to-leaf distance in edges. Define $R$ to be zero on a leaf. At a node take the maximum child order and add one if that maximum occurs at least twice. In arity two this is the Horton–Strahler order with the register numbering shifted to start at zero. The explicit tie convention specifies the extension to higher arity. Disjoint subtrees of order at least $b$ force their common ancestor to have order at least $b+1$. Also $2^R\le L$ by induction. Expanded internal size equals $(L-1)/(k-1)$.

**Theorem 1.** For either the uniform relaxed or the uniform compacted model there exist $c,C>0$ depending only on $k$ such that for all large $n$, with probability at least $1-e^{-c n^{1/3}}$,
$$
 c n^{1/3}\le R\le \log_2 L\le C n^{1/3},\qquad
 c n^{2/3}\le H\le C n^{2/3}.
$$
For each fixed real $p>0$,
$$
 \ln\mathbb E L^p=\Theta_{p,k}(n^{1/3}),\quad
 \mathbb E R^p=\Theta_{p,k}(n^{p/3}),\quad
 \mathbb E H^p=\Theta_{p,k}(n^{2p/3}).
$$
In particular the expected decompressed tree size has the same stretched exponential order as the typical size. There is no assertion that $L/\mathbb E L$ concentrates. The same leaf and moment orders hold for maximum level width, since $L/(n+1)$ is a lower bound and $kL$ is an upper bound.

## 2. Postorder probability space

Write $b=k-1$ and $T=kn+1$. Traverse the graph by ordered depth-first search. At every first visit to a non-sink, recursively visit all its children. Write a leaf at every other visit, including the first visit to the sink. Each such leaf selects one previously completed internal node or the sink. The first leaf is forced to choose the sink. A previously visited but unfinished node would be an ancestor, so it cannot be selected. Conversely a full ordered tree with those choices reconstructs the graph and its traversal uniquely. We call this full tree the skeleton. The sink contributes no internal symbol.

In postorder a leaf has increment $+1$ and a completed internal node has increment $-b$. The partial sums $Y_j$ count the trees on the stack after $j$ symbols. A valid word has $Y_j\ge1$ for $1\le j\le T$ and $Y_T=1$. Conversely these conditions permit every indicated merge of the top $k$ trees and give exactly one full ordered skeleton. At leaf time $s$, let $c_s$ be one plus the number of preceding internal symbols. The word weight $w=\prod_{s\ {\rm leaf}}c_s$ counts its possible graphs. Conditional on the word the choices are independent and uniform. This statement concerns relaxed trees.

For the $j$th leaf the maximum possible weight factor is $m_1=1$ and
$$
 m_j=1+\lfloor(j-2)/b\rfloor\quad(2\le j\le bn+1).
$$
Indeed the stack just before this leaf has $j-1-b(c_s-1)\ge1$ for $j>1$. Thus $w\le M=(n!)^b$. Also $m_j\ge c_* s$ for a constant $c_*>0$ depending only on $k$, since $s=j+c_s-1$ and $c_s\le m_j\le j$. The notation $c_*$ is unrelated to the integer $c_s$.

As reference law take independent increments, with probabilities $b/k$ for a leaf and $1/k$ for a merge. Every valid word has the same reference probability
$$p_n=(b/k)^{bn+1} k^{-n}.$$
Write $r_{k,n}$ for the relaxed count. The normalizing bound used below is
$$
 \frac{M}{p_n r_{k,n}}\le \exp(C_0 n^{1/3}). \tag{2.1}
$$
It follows from [Ghosh Dastidar and Wallner, Theorem 1, p.15:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol302-aofa2024/LIPIcs.AofA.2024.15/LIPIcs.AofA.2024.15.pdf#page=2), which gives the factorial term $(n!)^b$, the exponential term $(k^k/b^b)^n$ and a stretched exponential times a polynomial. Appendix A below supplies a separate elementary proof of the bound needed here.

Two useful comparisons follow. An event on valid words defined by a reference event costs at most the factor (2.1) in probability. If a family of distinct leaf times $D$ is required to choose specified targets determined by the marked times and the word, the conditional cost is zero for invalid choices and otherwise $\prod_{s\in D}c_s^{-1}$. Therefore
$$
 w\prod_{s\in D}c_s^{-1}\ \le\ M\prod_{s\in D}\frac{C_k}{s}. \tag{2.2}
$$
A repeated demand on one leaf incurs only one factor, and incompatible demands are discarded. This cancellation will be used before taking reference probabilities.

## 3. Lower bounds by nested merges

We first work in the relaxed model. Put $\ell=\lfloor\alpha n^{2/3}\rfloor$ with a small fixed $\alpha>0$ chosen below. Partition the word into disjoint blocks of $2\ell$ symbols and ignore a final fragment. Call a block good if during its first half the increment from its starting level stays within $\pm B\sqrt\ell$ and during its second half the **net** increment is less than $-4B\sqrt\ell$. The reference probability of a good block is bounded below by $p_0>0$ for all large $\ell$. Choose $B$ large for the first requirement by the maximal inequality for partial sums of independent centered bounded variables. For the second, the central limit theorem gives a positive constant, possibly small. The two halves are independent.

By a binomial tail bound, the reference probability that fewer than $p_0/2$ of the full blocks are good is at most $\exp(-c_0\lfloor T/(2\ell)\rfloor)$ for a fixed $c_0>0$. Choose $\alpha$ small enough that this absorbs the factor (2.1) with an exponential margin. Thus a uniform relaxed word has at least $c_1 n^{1/3}$ good blocks except with probability $\exp(-\Omega(n^{1/3}))$.

For a good block **in a valid word**, at least $c_2\ell$ symbols in its first half are leaves. This follows by solving $x-b(\ell-x)\ge-B\sqrt\ell$ for the leaf count $x$. In the second half consider strict new record lows of the stack relative to the block start and all previous levels in this block. After going below the minimum of the first half, the path reaches at most the starting level minus $3B\sqrt\ell$. Each down step has size $b$, so there are at least $c_3\sqrt\ell$ such records.

At each record the new top tree contains **all** first-half leaves in the block. Indeed any one of those leaves was pushed at a higher level. Its containing tree stays in its stack position until merged and then moves to the new top. Before a strict record every such position is higher than the new stack size. The merge must therefore include all of them. The later record trees contain the earlier record trees as proper subtrees, by the same argument. Fix $a=\lfloor c_4\sqrt\ell\rfloor$ with $c_4>0$ small enough to have at least $2a$ record trees per good block.

Condition on the entire skeleton, and reveal pointers in time order. From the first good block keep $a$ completed record vertices, initially of guaranteed order and height at least zero. Suppose we have kept $a$ earlier vertices of order at least $j$ and height at least $ja$. Try the next good block. Each of its first-half leaves has conditional probability at least $a/(n+1)$ of pointing to a kept vertex. There are at least $c_2\ell$ independent trials. Split them into two nearly equal groups and ask for a hit in each. The chance of success is at least a constant $p_1>0$, since $\ell a/(n+1)$ stays bounded away from zero. The two selected leaf positions correspond to disjoint occurrences in the expanded tree, even if they point to the same target. The first record tree now has order at least $j+1$ and height at least $ja$. The last $a$ record trees each have order at least $j+1$ and height at least $(j+1)a$ by strict nesting. Keep those $a$ on success, and keep the old set on failure.

Each trial succeeds with conditional probability at least $p_1$. The number of successes dominates a binomial with that parameter, as seen by sequential sampling with independent uniforms. Except for another $\exp(-\Omega(n^{1/3}))$ probability there are $\Omega(n^{1/3})$ successes. Every completed vertex occurs in the final root expansion. This proves the three asserted lower bounds, including $H=\Omega(n^{2/3})$.

## 4. Upper bounds for all fixed moments

Take a positive integer $p$. For a realized graph, $L^p$ counts ordered lists of $p$ expanded root-to-leaf paths, repetitions allowed. Each path has a unique description by increasing postorder positions
$$
 s_1<v_1<s_2<v_2<\cdots<s_d<v_d=T .
$$
Here each $s_i$ is a skeleton leaf, each $v_i$ a skeleton internal ancestor of that leaf. The pointer at $s_1$ chooses the sink, and the pointer at $s_i$ for $i>1$ chooses the completed vertex $v_{i-1}$. In reverse order, start at the root, follow the unique skeleton route to $s_d$, jump to $v_{d-1}$ and continue until reaching the sink. Such a list specifies the actual occurrence, including the child slot when two slots have the same endpoint. There is no factor for the shapes of intervening paths once the skeleton and positions are given.

Mark the union of positions used in all $p$ descriptions, giving each its type and the nonempty subset of paths using it. The individual lists are then known. For each distinct marked leaf the demanded target is determined. Ignore incompatible lists. By (2.2) each marked leaf $s$ contributes at most $C_k/s$ after removal of $M$. We next bound the reference probability of the required ancestor relations.

Split the times into dyadic bins $[a,2a)$, $a=1,2,4,\ldots$, truncating the last one. In a bin let $g$ denote the distance from a mark to the immediately preceding distinct mark in that bin, using $a-1$ as the position before the first. For every internal mark $v$, the last $g$ symbols ending at $v$ must form a proper suffix of the postorder word for its skeleton subtree. In fact one of its path descriptions uses a marked descendant $s<v$. This leaf is at or before the position just excluded, even when that position is the bin boundary. The needed suffixes are disjoint, including across bins.

Under the reference law the probability of this necessary condition is at most $C_k/\sqrt g$. To see this, read backwards, starting with one pending slot, adding $b$ for a merge and subtracting one for a leaf. A proper suffix of a tree keeps this pending count positive throughout. If $\tau$ is its first zero on a fresh reference sequence, $\Pr(\tau>g)=O(g^{-1/2})$. Indeed the sequence generates a branching process with offspring $k$ with probability $1/k$, otherwise zero. Its extinction probability is one because $x=(b+x^k)/k$ has no smaller solution in $[0,1]$. For each $u$,
$$\Pr(\tau=u)=\frac1u\Pr\Big(\sum_{i=1}^u X_i=-1\Big)=O(u^{-3/2}),$$
where $X_i$ are the reversed slot changes in $\{b,-1\}$. For total $-1$ exactly one cyclic start, after the first minimum of the partial sums including the end, stays nonnegative up to the final step. Rotation invariance gives the equality. The binomial point probability is $O(u^{-1/2})$ by Stirling's bounds. Summing the tail proves the claim. We use independence only for the disjoint suffix tests. In particular we need no independence for the original overlapping subtree events.

Suppose a bin contains $q$ distinct marked leaves and $l$ distinct marked internal vertices. Then
$$l\le q+p.\tag{4.1}$$
For each internal vertex choose an occurrence on one of the paths. If the next marked leaf of that path is in the bin, assign that leaf to the vertex. This is injective because a pointer has a unique target. In all other cases the occurrence is the last mark of its path in this bin and there are at most $p$ of those. This argument also handles coincident marks across paths.

For fixed $q,l$ there are at most $C_p^{q+l}$ ordered type and subset lists. Sum over the positive gaps between their marks. Their sum is at most $a$. Insert $e^{-\lambda g}$ for each gap and pay $e^{\lambda a}$ once. For $0<\lambda\le1$, the bounds $\sum_{g\ge1}e^{-\lambda g}\le1/\lambda$ and $\sum_{g\ge1}g^{-1/2}e^{-\lambda g}\le C/\sqrt\lambda$ show the bin contribution is at most
$$
 e^{\lambda a}
 \sum_{q\ge0}\sum_{l=0}^{q+p}
 \left(\frac{D}{a\lambda}\right)^q
 \left(\frac{D}{\sqrt\lambda}\right)^l,\qquad D=D_{p,k}\ge2.
$$
For large bins take $\lambda=B_0 a^{-2/3}$ with $D^2/B_0^{3/2}<1/2$. Sum first over $l$ for a factor at most $2(D/\sqrt\lambda)^{q+p}$ and then a geometric series over $q$. The result is at most $\exp(C_{p,k} a^{1/3})$, absorbing the polynomial factor. Finitely many small bins have a finite bound by the original finite sum. Once (4.1) and the suffix tests have been kept, remaining cross-bin restrictions may be dropped for this upper bound. Multiply over bins, using $\sum_{a\ {\rm dyadic}\le T}a^{1/3}=O(T^{1/3})$, and pay (2.1) **once**. We obtain
$$
 \mathbb E L^p\le \exp(C_{p,k} n^{1/3}).\tag{4.2}
$$
Larger integer moments imply the statement for all real $p>0$. The case $p=1$ and Markov's inequality give the claimed upper tail for $\log_2 L$ and hence for $R$. The lower bounds for positive moments follow from §3.

## 5. Height via a length-weighted path

For $0\le\theta\le\theta_0$ small, define $Z_\theta=\sum_{\rm expanded\ leaves}e^{\theta\,{\rm depth}}$. Consider one path list as in §4. Each interval $[s_i,v_i]$ contributes the skeleton distance from $s_i$ to $v_i$ to the depth. The pointer is the substitution at the leaf, so there is no additional edge. The intervals are disjoint. We can sum the possible contents of each independently after using (2.2) and dropping global word constraints.

For an independent word let $T_*(z)$ be the probability generating series of a whole tree word, its length marked by $z$. The decomposition at a root gives
$$T_*(z)=z(b+T_*(z)^k)/k,\qquad T_*(1)=1.$$
A leaf-to-parent extension in postorder consists of zero to $k-1$ complete younger sibling subtrees and a merge symbol. Its series and a convenient identity are
$$
 A(z)=\frac zk\sum_{j=0}^{k-1}T_*(z)^j,\qquad
 1-A(z)=\frac{1-z}{1-T_*(z)} .
$$
For $z\uparrow1$, $1-T_*(z)=\Theta(\sqrt{1-z})$, by expanding $b+u^k-ku$ near its double zero at one. Thus $1-A(z)\ge c\sqrt{1-z}$ on $0<z<1$ by continuity away from one. The total reference weight for a given distance in time $h=v-s\ge1$, including the factor $e^{\theta\,{\rm distance}}$, is bounded above by
$$K_\theta(h)=[z^h]\sum_{j\ge1}(e^\theta A(z))^j.$$
The initial leaf's probability was bounded by one. This counts every possible right fringe along the marked ancestor route, without requiring that the omitted older siblings actually fit outside the interval.

For $g\ge1$ take $z=\exp(-B_1\theta^2-1/g)$, where $B_1$ is large and $\theta_0$ then small enough that $B_1\theta_0^2\le1$. Since $1-e^{-x}\ge c'x$ for $0\le x\le2$, we have $1-e^\theta A(z)\ge c''/\sqrt g$ by choosing $B_1$ sufficiently large. Nonnegative coefficients give
$$\sum_{1\le h\le g}K_\theta(h)\le C\sqrt g\,e^{B_1\theta^2 g}.\tag{5.1}$$
Let $F(t)$ count by weight all chronologically disjoint interval sequences in $[1,t]$, empty sequence included, with each interval weighted $C_k K_\theta(v-s)/s$. Dropping the final root requirement can only increase the sum. By the final interval's start and (5.1),
$$
 F(t)\le1+C\sum_{s<t}\frac{F(s-1)}s\sqrt{t-s}\,e^{B_1\theta^2(t-s)}.
$$
Then
$$F(t)\le D\exp(B_1\theta^2t+B_2 t^{1/3}) \tag{5.2}$$
for constants independent of $\theta$. To verify, divide by $e^{B_1\theta^2t}$ and induct. After dividing by $D e^{B_2 t^{1/3}}$, the sum over $s\le t/2$ is bounded by $C\sqrt t(1+\ln t)e^{-B_2(1-2^{-1/3})t^{1/3}}$. For $s>t/2$ use $t^{1/3}-(s-1)^{1/3}\ge(t-s)/(3t^{2/3})$. The remaining sum is at most
$$
 \frac{2C}{t}\sum_{h\ge1}\sqrt h\,e^{-B_2h/(3t^{2/3})}
 \le C'B_2^{-3/2}.
$$
The elementary sum bound follows by integrating $\sqrt{x+1}e^{-\lambda x}$ for small $\lambda$, or by geometric decay for $\lambda\ge1$. Choose $B_2$ large and then $D$ for the initial values and the additive term one. This proves (5.2).

Using (2.1) once and taking $\theta=n^{-1/3}$ gives $\mathbb E Z_\theta\le e^{C n^{1/3}}$. Since $Z_\theta\ge e^{\theta H}$, the upper tail for $H$ follows. Both $H$ and $R$ are bounded by $n$, so the small exceptional sets do not affect the orders of their fixed moments.

## 6. Conditioning on compaction

For every fixed skeleton the probability that a uniform pointer assignment gives a compacted graph is at least $1/n$ for $n\ge1$. Expose internal nodes in completion order. If a node has any internal skeleton child, consider its last such child to complete. Only pointer leaves occur between that completion and the parent merge. No previously completed internal vertex can already have used this new child. Thus the ordered $k$-tuple of children is new. For a node with only skeleton leaves as children, all $k$ choices are fresh independent draws among $j+1$ options if $j$ internal vertices are complete. The chance to repeat an earlier tuple is at most $j/(j+1)^k\le1/(j+1)$ for $j\ge1$ and zero for $j=0$. These draws have not been conditioned by earlier merges. Multiplying conditional success bounds gives at least $\prod_{j=1}^{n-1}j/(j+1)=1/n$.

Distinct child tuples imply distinct expansions by induction on completion order. Conditioning the uniform relaxed model on this event gives precisely the uniform compacted model. All upper bounds on bad-event probabilities and nonnegative expectations are multiplied by at most $n$. This preserves the asserted exponential orders and lower bounds with high probability. In arity two the more precise fraction $\Theta(n^{-1/4})$ is known from [Elvey Price, Fang and Wallner, Theorem 1.1](https://arxiv.org/pdf/1908.11181v3#page=2). The argument here needs only the elementary bound. This completes Theorem 1.

## 7. Applications

**Corollary 2 (finite languages).** Fix an ordered alphabet of size $k\ge2$. Choose uniformly among the finite languages whose complete minimal deterministic automata have $n+1$ states. With failure probability $e^{-\Omega(n^{1/3})}$, the language has $\exp(\Theta(n^{1/3}))$ words and its longest word has length $\Theta(n^{2/3})$. Every fixed positive moment of the number of words has stretched exponential order $\exp(\Theta(n^{1/3}))$.

A nonempty finite language has one empty-residual sink, and its other accessible states form an acyclic graph on removal of sink loops. Otherwise an accessible live cycle would give infinitely many accepted words. Erasing accepting bits gives a relaxed tree. Conversely color the $n$ internal vertices of a relaxed tree independently with fair accepting bits, leaving the sink rejecting with all transitions to itself. This samples transition and color data uniformly because no nontrivial order-preserving automorphism fixes the root. Condition on minimality. By uniqueness of the complete minimal accessible automaton this gives the uniform language distribution in question.

On the compacted event there is exactly one vertex whose children are all the sink. It is present by finiteness and unique by compaction. Force it to be accepting. Every other non-sink can reach it by following non-sink children until none remain. The sink is now distinguished from all other states. If two different live vertices were equivalent, their corresponding children would be equivalent. Induction by maximum height forces the children to agree slotwise, contrary to compaction. Minimality has probability at least $1/(2n)$ in the colored relaxed model, enough for all bounds above.

For every minimal coloring the non-sink nodes in the expansion are precisely the distinct prefixes of accepted words. Each accepted word has at most $n$ prefixes including the empty word. Writing $A$ for the number of accepted words,
$$
 (L-1)/(bn)\le A\le(L-1)/b.
$$
A deepest non-sink occurrence has only sink children and must be accepting. The maximum accepted length is $H-1$. This proves the corollary. It concerns uniform **languages** at a fixed minimal state count, without a prior bound on the word length. The color argument extends the connection of enumeration with finite languages in [Elvey Price, Fang and Wallner, §6](https://arxiv.org/pdf/1908.11181v3).

**Corollary 3 (relational generation).** Uniformly sample a labelled minimal positive relation on $N$ vertices, with ordered binary antecedents, source $1$ and target $N$. With failure probability $e^{-\Omega(N^{1/3})}$ its unique ordered tree derivation has $\exp(\Theta(N^{1/3}))$ leaves, height $\Theta(N^{2/3})$, and Horton–Strahler order $\Theta(N^{1/3})$. All fixed positive moments have the corresponding orders in Theorem 1. These statements hold also when every vertex is required to be generated.

By [UNIFORM, Un1–Un2](UNIFORM.md), conditioning on $i$ rules gives exactly the uniform relaxed model of size $i$ after erasing labels. The probability of $i<(N-1)/2$ is $e^{-\Omega(N\log N)}$, which suffices for the lower bounds. Upper moments hold uniformly for $i\le N-1$, and therefore so do the needed upper tails. Every non-source ancestor has just one rule. Consequently there are no alternative local producer choices to lower the order of the derivation. This yields an average-case obstruction to tree proofs of polynomial size or order $o(N^{1/3})$. It gives no lower bound on arbitrary reuse of a derivation DAG. In fact the same relations have a DAG with at most $N-1$ rules.

## Appendix A. Elementary normalization estimate

Here is a direct proof of (2.1) requiring no asymptotic enumeration. We show that under the reference law a valid word with $Y_t\le C t^{1/3}$ throughout has probability at least $\exp(-O(n^{1/3}))$. The bound means the mass of a set of words. The constants depend only on $k$.

Choose a large integer $B$ and a fixed integer $j_0\ge B+2$ sufficiently large. First prescribe $B j_0$ leaves. For successive indices $j\ge j_0$, start in $I_j=[Bj,(B+1)j]$, take a block of length between $j^2$ and $4j^2$, require the endpoint in $I_{j+1}$, and require all intermediate displacements to have absolute value at most $Bj/2$. For all sufficiently large $j$ the endpoint alone has probability bounded below by a constant depending only on $k$, uniformly in the starting point and the allowed lengths. Indeed its required displacement interval has length at least $j$, lies in $[-2j,3j]$, and the standard deviation is between $\sqrt b\,j$ and $2\sqrt b\,j$. The central limit theorem for this fixed increment law applies uniformly on bounded standardized intervals by continuity of the limiting distribution. By the maximal inequality the intermediate requirement loses at most $16b/B^2$. Choose $B$ large enough first, then $j_0$ large. Each block has conditional success probability bounded below by a fixed positive number. These blocks remain strictly above zero.

To fit every large $T$, put $D_0=2(B+2)$ and take the largest integer $J$ such that
$$ B j_0+\sum_{j=j_0}^J j^2+D_0(J+1)\le T.$$
Add the unused remainder to block $J$. The remainder is less than $(J+1)^2+D_0$, so that block still has length at most $4J^2$ for large $J$. There remain exactly $m=D_0(J+1)$ symbols. At current height $y\in I_{J+1}$ choose $(m+y-1)/k$ merges and the remaining symbols as leaves. The quotient is integral because every increment is $1\bmod k$ and $T\equiv1\bmod k$. It lies between zero and $m$ by the choice of $D_0$. Put all remaining leaves first and then all merges. This forces final height one with no earlier zero and costs probability at least $k^{-m}$. During the tail the height is $O(J)$. Since $J=\Theta(n^{1/3})$ and the time before block $j$ is of order $j^3$ for large $j$, the desired reference event has probability $\exp(-O(n^{1/3}))$ and height bound $C t^{1/3}$.

For a leaf at time $s$ of this event,
$$c_s=1+(s-1-Y_{s-1})/k,\qquad 0\le m_j-c_s\le 1+Y_{s-1}/b$$
using $j$ for its leaf index. As $m_j\ge c_*s$, the factor $c_s/m_j$ is at least $1-O(s^{-2/3})$ for large $s$. The finitely many initial ratios are bounded below by positive constants. Multiplication gives $w/M\ge e^{-O(n^{1/3})}$. Hence $\mathbb E_{\rm ref}[\mathbf1_{\rm valid}w/M]=p_n r_{k,n}/M\ge e^{-O(n^{1/3})}$ as required.

## Limits of the claims

The results control the logarithmic orders of typical and mean expansion. They do not identify the constants in the exponential or prove that the mean itself is typical up to a bounded multiplicative factor. A uniform chain, a uniform ordinary tree before compaction, and a uniform graph after compaction are different probability spaces. The result for unrestricted compacted trees cannot be substituted into Wallner's chain formula. The application to relational generation concerns the intrinsic proof tree of the instance. A program with memory may process the same instance without traversing that tree.
