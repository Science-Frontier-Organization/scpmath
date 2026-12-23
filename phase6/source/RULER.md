# A universal limitation of interval boundaries in DAG query words

审查稿 · Working paper　[RU · 区间前件计费法的极限](../units/RU.md) · [版本与勘误 · Edition notes](../EDITION.md)

Internal note, 22 December 2026. Evidence C for the finite combinatorics. This answers the short-word alternative raised in the first review. There is no claimed priority for the underlying recursive sequence.

Let $G$ be any $m$-vertex DAG of maximum indegree $d$, with $m\ge1$. A word **covers** $G$ if every vertex appears. For a set of positions $I$ put $V(I)$ equal to the letters present, and
$$\partial I=\{u\notin V(I):\text{ some } v\in V(I)\text{ has }u\to v\}.$$
As in [Ia3](INTERVALS.md), presence anywhere in the selected positions counts. There is no requirement that a predecessor be read before its use within the selected positions.

## Ru1. A covering word for every DAG

For each $1\le b\le m$ there is a covering word of length at most $b(2^{\lceil m/b\rceil}-1)$ in which **every contiguous interval** satisfies
$$|\partial I|\le (d+1)b.$$
Its first occurrences are in topological order. One may stop at the first occurrence of a prescribed sink placed last in that order.

**Proof.** Divide a topological list into consecutive nonempty blocks $B_1,\ldots,B_h$ of size at most $b$, with $h=\lceil m/b\rceil$. Put $W_0$ empty and $W_i=W_{i-1}B_iW_{i-1}$. A simple induction proves the length bound and first-occurrence assertion. The sequence of block indices is the binary ruler sequence $1+\nu_2(t)$, for $1\le t<2^h$, where $\nu_2$ is the exponent of 2 dividing the positive integer $t$. This follows by reflection or by subtracting $2^{h-1}$ after its middle term.

If an interval meets one distinct block index, the direct predecessor count is at most $db$. Otherwise, take the two greatest distinct indices met, $i>j$. Between any occurrences of those two blocks there is a complete occurrence of every block numbered $a<j$. Indeed their positions are distinct multiples of $2^{j-1}$, and immediately after the earlier multiple, at distance $2^{a-1}<2^{j-1}$, the index is $a$. These intervening blocks are fully included even if either endpoint block was only partly touched. Every touched vertex in blocks of index below $j$ therefore has every predecessor present. For touched vertices of block $j$ only absent positions of their own block can contribute, at most $b$. Touched vertices of block $i$ have at most $db$ predecessors in all. This proves the assertion, including for a truncation. ∎

## Ru2. Time, cuts and the square root

For a union $U$ of $k$ intervals, $\partial U\subseteq\bigcup_{a=1}^k\partial I_a$, so the same word has $|\partial U|\le k(d+1)b$ even for separately selected intervals. The sum of the individual sizes has this bound as well. Overlaps or a later choice of the intervals change nothing. In particular, for fixed $d$,

* $b=\lceil\sqrt m\rceil$ gives $\log_2 |W|=O(\sqrt m)$ and at most $O(\sqrt m)$ external names per interval on **every** DAG, including nonlayered graphs of high pebbling price.
* $b=\lceil m/\log_2 m\rceil$ for $m\ge2$ gives a polynomial length covering word of boundary $O(m/\log m)$. A lower bound ruling out every such short word at this order, without tracking the constant, is false. For every fixed positive constant multiplying $m/\log m$ one can enlarge the fixed polynomial exponent accordingly.
* For a constant alphabet, any argument that only forces information proportional to the number of exterior letters and pays a full pair of state indices per interval cannot force a larger universal order by adding intervals. More precisely, the maximum over these words' $k$-tuples of the ratio $\sum_a|\partial I_a|/k$ is $O(\sqrt m)$ in the first choice. No bound on the number of tuples or on residual compatibility is assumed.

Conversely, the [stack lemma](STACK.md) with $H=w$ forces either $\log_2 |W|\ge w$ or a boundary $\Omega(w)$ on some graph with $\Theta(w^2)$ vertices and bounded indegree. Thus the worst-graph optimum of $\min_W\max\{\log_2|W|,\max_I|\partial I|\}$ is $\Theta(\sqrt m)$ for a sufficiently large fixed degree bound. It holds already for indegree two by St1 using linear-size indegree-two superconcentrators, retaining the inter-layer endpoints. Extra padding vertices give all sufficiently large sizes. The upper bound is the direct construction above. The lower bound also holds if the second term is the supremum over unions divided by the number of intervals, since one interval is allowed.

## Ru3. What remains possible

[Ia3](INTERVALS.md) also gives $P(G)\le 1+(2r+1)\lceil\log_2 T\rceil$ for any such covering word, where $P(G)$ is the ordinary black pebble price and $r$ the maximum boundary. The present construction bounds the analogous product by $O_d(m+b\log(b+1))$. It does not settle the possible logarithmic gap with maximal black price of order $m/\log m$, nor a sharp product in terms of the price of each individual graph.

The word is a list of names. It does not implement truth evaluation, supply addresses, or determine program states. Reuse of the same data across the recursive appearances could constrain the contexts of the middle blocks. A valid improvement can exploit these constraints, the order of uses relative to reads, or correlations of multiple intervals that cost fewer indices than recording every pair independently. No general branching-program upper bound follows. In particular the result imposes no ceiling on the actual thrifty state complexity of an arbitrary DAG.

## Ru4. Checks

[Enumeration](scripts/audit_reuse.py) and [values](audit/reuse_results.json), evidence F. For the 683 DAGs on one through five vertices with indegree at most two and a given topological order, all choices of b gave 132,629 intervals in the truncated words and 881,508 pairs of observed sets for the union check. The length-one to length-64 chain check in the same audit covers 2,144 possible input changes for [Up3](LAYER_UPPER.md).
