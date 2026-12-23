# Which cycles are really available on a rejecting input?

审查稿 · Working paper　[CY · 反馈与最大通信秩](../units/CY.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. Proof C for review. Uses the lower bound and notation of [Cy5](CYCLES.md). This note concerns the enabled program graph **after** the input has been fixed. The bounds require no restriction on accepting inputs. Write $m=S-2$ for the number of states other than s,t. Remove self-loops and arcs entering s or leaving t throughout.

**中文说明。** 程序图上画出一个环，未必有一份输入能把整个环接通。即使真的接通，也可能从起点走不到那里。下面只检查答案应为“到不了”的输入，并且只看起点能走到的地方。若所有这些地方都没有环，求 n 点有向连通性仍要至少常数倍的 $n\log n$ 个状态。即使每次允许许多彼此分散的小环，只要每个能互相往返的区域都只有常数个点，同样结论仍成立。换句话说，靠接近 n 个状态解决这个问题的程序，必须在某些否例上真的能进入相当大的循环区域。这里允许沿一条可用的环无限走下去，判定标准仍然是能否找到一条有限的通过路线。

## Cs1. Selecting parents and excluding false reachable sets

Fix a bipartition of the inputs. Put each arc under Alice or Bob, allowing parallel arcs. For $R=\{s\}\cup H$ with H any subset of the m internal vertices, impose closure, meaning every arc from R to its complement is absent. This is a rank-one or zero condition. Use arcs internal to R for parent choices. For each $v\in H$ choose a canonical incoming arc, giving priority to an available Alice arc and otherwise taking an available Bob arc. Within each party use fixed tie breaking. Leave the parent missing if none exists.

Take the square matrix indexed by H whose row v is $e_v-e_{p(v)}$ where $p(v)$ is the canonical parent and $e_s=0$. Use a zero row for a missing parent. Its determinant is 1 if all chains of parents lead to s, and zero otherwise. In the first case order vertices by distance along the chains and use triangularity. In the other case there is a zero row or the rows of a cycle sum to zero. These arguments hold in every characteristic.

The determinant times closure is a matrix of rank at most $4^{|H|}$ as a function of the two parties. Guess the subset I of rows for which Alice supplies the parent. Alice checks on her input that precisely these rows have an Alice choice. With I fixed use Laplace expansion on those rows. There are $\binom{|H|}{|I|}$ products of an Alice and a Bob determinant, and the check and closure factor across the parties. Sum over I and use $\sum_i\binom ai^2=\binom{2a}a\le4^a$. A requirement that each chosen parent obey an additional fixed local predicate can be imposed by zeroing a row when the **original** chosen parent fails it.

Whenever the determinant times closure is nonzero, R must be precisely the true reachable set. Indeed every vertex in it is reachable, and closure forbids reaching anything else. In particular the input is negative. Conversely on a negative input, if the reachable region is acyclic, at its true R every non-source vertex has a parent and every parent chain ends at s. All other R give zero. Summing over H therefore gives the exact rejection matrix and
$$
 \operatorname{rank}(\mathrm{reject})\le \sum_H 4^{|H|}=5^m .
 \tag{1}
$$
One may replace the acyclicity premise by the requirement that the particular canonical choices give a rooted tree on each true R for negatives. It is insufficient simply to assert that some tree exists.

By Cy5, formula (1) gives $m\ge\log_5((n-2)!)$ for ordinary directed n-vertex connectivity. In particular it applies if every computation on every negative input halts, even if the positive inputs have infinite as well as finite computations. Unreachable cycles cause no difficulty. The test is stronger than merely asking for a simple accepting path on every positive, which holds for every correct reachability program.

## Cs2. Many possible cyclic sites

For a fixed R and $B\subseteq H$, leave all incoming arcs at vertices of B available, but at the other vertices keep only their canonical incoming arcs. Define $g_B$ to be one if R is closed in the original graph and all of R is reachable in this restricted subgraph, zero otherwise. We first bound the rank of $g_B$ without a promise. Let $a=|H|$, $b=|B|$ and $q=a-b$.

The q fixed-parent vertices must lead by their parent chains to $\{s\}\cup B$. Enumerate their candidate roots, $(b+1)^q$ possibilities. Use the determinant of Cs1 on those q vertices with all roots deleted, checking that each canonical parent carries the same root as its child. Each root has its own name. The determinant costs at most $4^q$ rank per candidate map. This test rejects cycles even if a constant root name has been assigned around the entire cycle. For a forest exactly one root map survives.

Now contract the parent forests to their roots. Each active arc into a member of B gives an arc to that member from the root of its tail. For a fixed root map, absence of prescribed arcs in this graph still factors across the parties. Reachability of all b vertices from s is equivalent to there being no proper closed subset containing s in this graph. Expand its indicator by all strict chains of such proper subsets including the empty chain, with sign $(-1)^{\text{length}}$. If any proper closed subset exists, toggle the least one to cancel. Otherwise the empty term survives. There are at most
$$
 D_b\le\sum_{i=0}^b(i+1)^b\le (b+1)^{b+1}
$$
chains, by recording for each point when it enters the chain, including the option never. Thus
$$
 \operatorname{rank} g_B \le [4(b+1)]^{a-b} D_b .
 \tag{2}
$$
This combines the product expansions term by term. It does not assume that contraction is known to either party in advance.

On closed sets other than the true R all $g_B$ vanish. At the true R, the function of B depends only on vertices lying on directed cycles of the active subgraph of R. In fact a noncanonical choice can only be relevant at a cyclic vertex where there is an alternative parent. To see this, reachability of all vertices is equivalent to some choice of one incoming arc per non-source vertex with no cycle. Changing a parent outside all cycles cannot introduce a cycle. Reverting every such vertex to its canonical choice therefore preserves existence. Multiple copies of an arc from the same predecessor do not count as an alternative parent here.

Suppose on each negative input there are at most c cyclic vertices in its true reachable set with at least two distinct available parents in that set. The vertices can vary arbitrarily with the input. For each entry of the matrix, $B\mapsto g_B$ has multilinear degree at most c in the membership bits, since it depends on at most c such bits. The value at all bits one is
$$
 g_H=\sum_{\substack{J\subseteq H\\ |J|\le c}}\sum_{B\subseteq J}(-1)^{|J|-|B|}g_B .
$$
This is the subset expansion of the coefficients of its unique multilinear polynomial. Collect equal B before counting ranks. Since $D_b\le[2(b+1)]^b$ also at $b=0$, (2) and the binomial theorem imply
$$
 \operatorname{rank}(\mathrm{reject})
 \le\sum_H\sum_{\substack{B\subseteq H\\ |B|\le c}}
 [4(c+1)]^{|H|-|B|}[2(c+1)]^{|B|}
 \le [1+6(c+1)]^m.
 \tag{3}
$$
This holds over every field. In particular an $O(n)$-state program for the single-input-graph example of Cy5 requires some negative input with $n^{\Omega(1)}$ distinct reachable cyclic vertices offering alternative parents. One cycle can be very long, and these vertices need not lie in a single component.

## Cs3. Any number of small strongly connected components

Suppose for **each negative input** every strongly connected component of the active graph inside its reachable region has at most h vertices, $h\ge1$. There is no fixed list of components and there can be arbitrarily many. For every prime $p>(2h)^h$ we claim
$$
 \operatorname{rank}_{\mathbb F_p}(\mathrm{reject})\le(1+p^2)^m .
 \tag{4}
$$

For a candidate R as before, at each non-source vertex in R give each party separately its first h distinct available predecessors in R, or all if fewer. Merge the two lists as a multiset. Form the matrix L with row v the sum of $e_v-e_u$ over retained incoming arcs $u\to v$, with the source column deleted. Write $L=A_X+B_Y$ using the parties' matrices. By row multilinearity and Cs1, its integer determinant counts the choices giving an s-rooted spanning tree of R, with multiplicity. This is the needed form of the directed matrix-tree identity. A false closed R has zero determinant.

At the true R on a negative input the trimmed arcs still reach every vertex. Otherwise take a source strongly connected component J in the induced trimmed graph on the unreachable vertices. There is no retained incoming arc from outside J, and J is contained in an original component of size at most h. Each vertex of J has at most $h-1$ distinct possible predecessors inside J since loops were deleted. If a party had discarded any predecessor there, it would have retained h distinct ones and at least one would be outside J. Hence none was discarded there. The original graph could not have reached J either, a contradiction.

Order the vertices by the original strongly connected components, so L is block triangular. Its determinant is a product of positive integers at most $(2h)^h$ each. Indeed the determinant of a diagonal block again counts choices of one parent per vertex of that block with no cycle inside it, treating all outside predecessors as a common root. At most $2h$ choices are offered per vertex. Global reachability gives a tree and hence a positive count in every block. This proves that the product is nonzero modulo p, regardless of the number of factors.

Over $\mathbb F_p$ nonsingularity is indicated by the **number of kernel vectors modulo p**. This number is one for a trivial kernel and zero in the field for a nontrivial kernel. With $a=|H|$, the identity
$$
 \mathbf1[L\text{ nonsingular}]
 =\sum_{z,w\in\mathbb F_p^a}
    \mathbf1[A_Xz=w]\ \mathbf1[B_Y z=-w]
 \quad\text{in }\mathbb F_p
$$
therefore gives rank at most $p^{2a}$. Multiply by closure and sum over H. This proves (4). The prime can be chosen at most $2(2h)^h$ by Bertrand's postulate. Thus for the standard directed connectivity example
$$
 \log_2((n-2)!)\le O(mh\log_2(h+1)).
$$
For fixed h there is an $\Omega(n\log n)$ state lower bound, and for $m=O(n)$ at least one reachable component on some negative input has order $\Omega(\log n/\log\log n)$. The all-fields minor in Cy5 permits the prime to vary with h.

## Cs4. Scope and checks

The determinant is used to test rootedness, not just the existence of an incoming edge. A false closed set can contain an unreachable directed cycle supplying incoming edges to itself. Even for the correct R a naive choice of one parent can make a cycle. For example on $s\to u$, $u\to v$, $v\to u$ a preference for $v\to u$ at u does so. These are exactly the two reasons for keeping the forest test and the separate argument about actual reachable components.

The bounds are for exact correctness. They make no efficiency assertion about recognizing the structural premises. The estimates allow cycles that no input can jointly enable and arbitrary cycles on accepted inputs. A lower bound on the number of reachable cyclic states or on the size of a component does not by itself force a superpolynomial number of states. A continuation of the proof would have to constrain how the **same** states work across many different inputs. See [review and tests](CYCLE_REVIEW.md).
