# Hankel rank at a fixed alphabet size for two-way unambiguous automata

审查稿 · Working paper　[TW · 双向无歧义自动机的 Hankel 秩](../units/TW.md) · [版本与勘误 · Edition notes](../EDITION.md)

**TW3–4. Audit draft, 22 December 2026 UTC.** This paper closes the fixed-window question at the level of the leading exponential base. The finite-n optimum remains open here. Read [TW1–2](TW_HANKEL.md) for definitions and the preceding block lemma. [Checks and related work](../TW_REVIEW.md). Evidence C for the proof, subject to independent verification. No claim of originality.

## Abstract

For every fixed alphabet of size $a\ge2$ the largest Hankel rank over a characteristic-zero field of an n-state two-way unambiguous finite automaton is $3^{n+o(n)}$. The same exponential base holds for deterministic automata. A terminal graph describes first-exit traversals of a fixed word. Unambiguity forces the used through traversals to give an induced matching. A short list of named terminals restricts the graph to bounded degree, and opposite traversals then share few first-arrival labels at a suitably chosen cell. The resulting crossing records factor through the familiar single-cycle permutation matrices. The lower bound is realized over two letters by a deterministic partial-injection scanner.

## 1. Definitions and statement

An n-state machine has one two-way input head, starts on the left endmarker, always moves by one cell, never crosses the endmarkers and can accept only on the right endmarker in a designated final state with no further transition there. Multiple initial states are allowed for an unambiguous machine. Every input has at most one accepting list of configurations. See [Petrov–Okhotin, Definition 2, pp.3–4](https://arxiv.org/pdf/2412.06283#page=3). The deterministic subclass has a single initial state and at most one transition for any state-symbol pair.

For a language L its Hankel matrix has entry $[xy\in L]$ at row x, column y. Its rank is the supremum over finite submatrices. Let $U_a(n,K)$ and $D_a(n,K)$ be the maxima over the unambiguous and deterministic classes on a fixed alphabet of a letters. The results apply also when unreachable states are allowed to bring the count to n.

**Theorem.** For every fixed $a\ge2$ and every field K,
$$
 D_a(n,K)\ \le\ U_a(n,K)\ \le\ 3^{n+O_a(n^{4/5}\log(n+2))}.
 \tag{W1}
$$
In characteristic zero,
$$
  D_2(n,K)\ \ge\ 3^{n-O(\log(n+2))}.
 \tag{W2}
$$
Thus for each of the two models the nth root of the maximum tends to 3 in characteristic zero. This result concerns rank. In particular the upper bound does not give a one-way unambiguous automaton of that size.

The block ingredient used below can be stated separately. Suppose every accepted entry has exactly one feasible alternating path with right labels from r possibilities and left labels from l possibilities, from a formal start s to a formal end t. Suppose further that the left and right local relations are determined by the row and column separately, there is no successful nonsimple walk and every feasible walk is an acceptance. The indicator has rank at most
$$
 \sum_{k\ge1}\binom rk\binom l{k-1}\operatorname{rank}_K(P_k)\le 3^{r+l}.
 \tag{W3}
$$
Indeed the two local path matchings are bijections between the used sets of sizes k and $k-1$ with s and t inserted. A single cycle after identifying t with s is precisely the condition for one path. The matrix $P_k$ tests this condition. Take the two containment matrices of these bijections on either side of each block, as in [TW1](TW_HANKEL.md). The integer count equals the indicator by uniqueness. Over any field the rank of the integral matrix $P_k$ is at most its characteristic-zero value $\binom{2k-2}{k-1}$, calculated by [S. Petrov, F. Petrov and A. Okhotin, Theorem 1, p.11](https://arxiv.org/pdf/2312.05909#page=11). Bound this by $2^k2^{k-1}$ and sum over all pairs of subsets to get (W3).

## 2. Fixing a window

Let $w,d\ge1$ be integers. Short rows of length less than w contribute at most $\sum_{i<w}a^i$ to rank. Partition the other rows by their last w letters W. For this row group the input looks like $xWy$. Both sides may use the fixed W in their local relations.

An entry port of W gives the entering side and the state on the first cell just entered. An exit port gives the side and the state on the first exterior cell just reached. Each pool has $2n$ ports. Include the two exterior endmarkers among possible exterior cells, even when x or y is empty. Make a bipartite graph G from all entry to all exit ports. An edge means that there is a finite traversal starting at its entry and ending on its first exit, including the exit move. This uses only letters of W. A traversal is **through** if the sides differ and is **returning** otherwise. Retain both edge types in G.

In an accepting computation, cut at all entries to and first exits from W. It starts on the left exterior and ends on the right exterior, so at least one through traversal occurs, and their directions alternate, beginning and ending rightward. A configuration cannot repeat on the computation because the intervening loop could be repeated before acceptance.

**Lemma W-a.** The used through entries X and through exits Y induce exactly their matching of through edges in G. Each matched edge has exactly one local realizing traversal.

**Proof.** The used through entries are distinct, and so are their exits, by the no-repeat property. A second realization of the same first exit could be substituted to give another accepting computation. If an edge led from the entry of one through traversal to the exit of another, replace the intervening part by its witness, retaining the prefix up to the chosen entry and the suffix from the chosen exit. If that exit is later, the old part visited the exterior earlier and the new first-exit part does not. If it is earlier, the new list contains the start of the chosen traversal again later, because the old suffix from the earlier exit goes through that start. Either case contradicts uniqueness. This includes a returning shortcut. There is no acceptance strictly inside W. $\square$

## 3. Reducing the degree of the terminal graph

**Lemma W-b.** There is a family of at most
$$
 \sum_{j=0}^{\lfloor4n/d\rfloor}(4n)^{2j}
$$
transcripts. A transcript specifies allowed vertices on both sides of G and a mandatory subset of at most $2\lfloor4n/d\rfloor$ vertices within them. The allowed induced graph has maximum degree at most d. Each pair X,Y inducing a matching that covers X and Y fits **exactly one** transcript, where fitting means all its vertices are allowed and all mandatory ones occur.

**Proof.** Order the $4n$ vertices once. Begin with all active. For a given chosen set $Z=X\cup Y$, take the first active vertex v of degree greater than d that belongs to Z, if any. Record v and its unique partner u in Z. Delete all earlier high-degree vertices, then delete all neighbors of v except u, using the neighborhood **before** either deletion. This deletes at least d distinct vertices, none in Z. Degrees refer only to the active graph. Repeat. When no high-degree vertex belongs to Z, delete all high-degree vertices and stop.

Replay a transcript by exactly these operations, retaining only well-formed records with the designated v active of degree greater than d, u a current neighbor, and both vertices of each recorded pair still present at termination. Declare all recorded vertices mandatory. The bound follows by the deletion count. The original matching fits the resulting transcript. Conversely, if a matching fits, its mandatory recorded v and u must be partners by the induced matching property. All earlier high-degree vertices at that step were deleted and therefore could not have been chosen. Inductively the next recorded choice is forced. The final deletion forces the stopping rule. This proves uniqueness. $\square$

For each transcript count accepted inputs whose through endpoint set fits it. Forcing each mandatory endpoint can be implemented by inclusion-exclusion over the missing mandatory vertices. Each summand thus only restricts all through endpoints to fixed allowed sets, with maximum degree still at most d. There are at most $2^{2\lfloor4n/d\rfloor}$ terms per transcript. The equality is over the integers, so the same identity is valid after any change of field. Transcript uniqueness prevents a multiplication of the desired indicator by the number of possible containers.

## 4. Choosing a cut after the restrictions are fixed

For one such summand take the individually unique through traversals whose endpoints are allowed, in both directions. These are candidates, regardless of whether they extend to an accepting computation. By W-a all through traversals that actually occur in counted computations are among them. The candidate count is at most $2nd$. For each candidate P of one direction there are at most $d^2$ candidates Q of opposite direction that share an interior configuration with P. Indeed following P to a common configuration and then Q to its exit gives a return edge from the start of P to the end of Q. That end is among at most d neighbors. At most d possible starts meet each such end. Uniqueness for each candidate pair of endpoints is essential here.

For a cell j of W, mark on every candidate the state at its **first** visit to j. Each candidate visits all w cells by unit motion. Two opposite candidates P,Q can have a common mark at at most one cell. If there were such marks at $j<k$, first visits to j and k would occur in the order $j,k$ on P going right and $k,j$ on Q going left. Follow P between the marks and Q back. This is a nonempty closed walk inside W. Inserting it at the j mark of P contradicts the uniqueness of P as a first-exit traversal. No conclusion about arbitrary later visits to these cells is needed.

Let $R_j,L_j$ be the sets of states marked on rightward and leftward candidates. For each state in $R_j\cap L_j$ select one opposite pair witnessing it. Such a pair cannot witness a different cell and has just one mark on this cell. Therefore
$$
 \sum_{j=1}^w |R_j\cap L_j| \le 2nd^3.
$$
At some fixed cell j, depending on W and the summand alone,
$$
 |R_j|+|L_j|\le n+2nd^3/w. \tag{W4}
$$

## 5. Factoring a summand

In every through traversal cut immediately at its first visit to j. Keep both the state and the direction of the through traversal. They need not determine which letter was just read or which side the very next move will take. The two label sets are separate copies of $R_j,L_j$.

The left relation on x starts either at the left marker in an initial state or at the mark of a left-going traversal. In the latter case it must first complete a traversal inside W to its first exit on the left, through an allowed exit. This continuation is **not** required to avoid j. Once on the exterior, it may make any left-exterior moves and any number of returning excursions into W, remaining on this side between excursions. It then enters W through an allowed left entry and stops at its first visit to j before any exit, with a right-going label. A first visit may be the entry itself. The right relation on y completes the rightward traversal, permits exterior motions and returns on the right, and then either reaches a right-marker acceptance or begins an allowed leftward traversal and stops at its first j visit. These are existence relations on finite pieces. Returning excursions are not filtered by the terminal restrictions, which concern only through traversals.

Every counted computation supplies one alternating walk. Conversely, concatenate arbitrary realizing pieces of any alternating walk from s to t. A first-visit prefix and the next continuation join at exactly the same configuration. The latter exits on the opposite side before any other exit. The through traversal thereby obtained satisfies both endpoint constraints. No extra requirement connecting its entry to its exit needs to be stored. A genuinely used edge is individually unique by W-a. Each full accepting computation has a unique segmentation by its through traversals and their first visits to j, so two different feasible walks cannot give that same computation. Repetition of a directed mark would repeat a configuration. This proves all hypotheses of (W3) for the summand.

By rank subadditivity the bound is
$$
 U_a(n,K)\ \le\
 \sum_{i<w}a^i+
 a^w\left(\sum_{j=0}^{\lfloor4n/d\rfloor}(4n)^{2j}\right)
 2^{2\lfloor4n/d\rfloor}3^{n+2nd^3/w}.
$$
Choosing $w=\lceil n^{4/5}\rceil$, $d=\lceil n^{1/5}\rceil$ proves (W1).

## 6. A binary deterministic witness

Choose even $m\ge4$ with $3\nmid m$. Use m forward states $F_0,\ldots,F_{m-1}$, three auxiliary forward states $u,v,w'$ and $m-1$ left-moving states $L_1,\ldots,L_{m-1}$. One extra initial state gives $2m+3$ states. On the left marker the initial state moves right in $F_0$ and $L_i$ reflects to $F_i$ moving right. On the right marker $F_i$ for $i>0$ reflects to $L_i$ moving left and $F_0$ accepts. The left-moving states are unchanged on ordinary letters as they move left. All ordinary transitions on forward states move right, as follows.

* Letter A cycles the m real states and independently cycles $u,v,w'$.
* Letter B interchanges $F_0,u$, cycles $F_1,F_2,F_3$, fixes all remaining real states and has no transition from v or $w'$.

All unspecified moves stop without acceptance. On real states A and $B^2$ realize an m-cycle and a 3-cycle of consecutive real states. Their conjugates supply successive 3-cycles. These generate the alternating group. Indeed adjacent transpositions generate the symmetric group and any word for an even permutation has even parity. In pairs of adjacent transposition generators $s_i s_j$, insert $s_k^2$ for all intervening indices to write the pair as successive products $s_k s_{k+1}$ or their inverses, each a consecutive 3-cycle. The m-cycle is odd because m is even. Thus all permutations on the real states are available. Their inverses can be written as positive powers.

The word $B A^m B^5$ is the identity on real states other than $F_0$ and undefined on $F_0$. Indeed $F_0$ first moves to u and then to v or $w'$ since $3\nmid m$. All other real states remain real through the initial B and see $B^6$ on the real cycle or fixed points. Conjugating gives arbitrary single erasures. Erase a partial injection's missing domain and apply a permutation extending that injection. Every such code sends surviving real states to real states. Words can be made nonempty by appending $A^m$.

Choose a prefix code for each bijection from $\{0\}\cup V$ to U and a suffix code for each bijection from U to $V\cup\{0\}$, where $U\subseteq\{0,\ldots,m-1\}$ has k members and $V\subseteq\{1,\ldots,m-1\}$ has $k-1$. Use 0 as the start on the left and success on the right. A left pass transports its label unchanged. Each reflection supplies exactly the indicated forward state for the next sweep. Thus the left and right tables on the real labels are exactly these partial injections. Auxiliary labels cannot be reached at a selected boundary, since every complete code returns surviving real states to the real set. The containment matrices on the selected rows and columns are triangular by restriction as in TW1. The rank of their submatrix is
$$
 \sum_{k=1}^m\binom mk\binom{m-1}{k-1}\operatorname{rank}_K(P_k).
$$
For $k=\lfloor2m/3\rfloor$ in characteristic zero, Stirling's formula on this single term gives $3^{2m-O(\log m)}$, using $\binom{m-1}{k-1}=(k/m)\binom mk$ and the central binomial rank. For every sufficiently large n there is such an m with $2m+3\le n$ and $n-2m=O(1)$ by the two permitted residue classes modulo 6. Pad by unused states. Extra alphabet symbols can always be given no moves. This proves (W2).

## 7. Comparison and possible falsification

[Geffert and Okhotin, CIAA 2025, pp.180–192](https://doi.org/10.1007/978-3-032-02602-6_13) already have base 3 in the related simulation of a 2NFA by a one-way NFA over small alphabets, with a four-letter lower example according to the [institutional abstract](https://pureportal.spbu.ru/en/publications/simulating-twoway-nondeterministic-finite-automata-over-small-alphabets-by-oneway-nondeterministic-automata%2813d1d21d-c93c-4ae4-bfde-95d5079c1bb6%29.html). A one-way NFA can count multiple paths for one word, so an NFA upper bound alone does not supply an ordinary Hankel-rank upper bound. Check whether that construction has additional unambiguity properties before assessing novelty. The deterministic full-alphabet rank and single-cycle calculation in TW1 are earlier results. No priority inference is made from a search.

For audit, first test a return edge between nonadjacent through traversals. Then check whether a transcript can be counted twice when vertices on both sides exceed d. Finally try to make two histories meet at the selected state and create an illegal traversal. The continuation is required to reach the opposite exterior before any exit and the preceding portion is required to stop at first attainment, so joining them remains a traversal. The proof fails without uniqueness of accepting lists. No claim is made for a general signed branching program or for an exact subexponential factor.

**中文说明。** 固定成只有两个字符的输入后，可以让处理前半段和后半段的人共享中间一小段文字。一次成功时，穿过它的入口和出口只能按原路线配对，否则就有另一条成功路线。记录少数选择后，能找到一个位置，两个方向需要同时用到的状态很少。最终，确定性机器和每份输入至多有一次成功的机器，在这项矩阵秩指标上的指数底数都是 3。字母表能随机器增长时的底数是 9。两者的适用条件不同，有限规模的精确数值还未确定。
