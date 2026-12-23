# How many states can directed cycles save?

审查稿 · Working paper　[CY · 反馈与最大通信秩](../units/CY.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. Local proof C, finite checks F. A separate [semantic result](CYCLIC_ACTUAL.md) concerns the graph **on an input**. This note concerns the underlying graph before any input is supplied.

**中文说明。** 把每个程序状态看作一个路口，满足条件的边才允许通过。问一张 n 点有向图中能否从指定起点到终点，直接沿图走只需 n 个状态。禁止程序图出现环后，即使可以猜测、查看不存在的边和反复读输入，也至少要用常数倍的 $n\log n$ 个状态。更具体地，可以精确计算允许某种深度的循环时，两人各看一半资料，答案矩阵的秩最大能有多大。这个指标只收状态费，每个状态可以接许多条边。它证明了在这一计费方式下使用环有实在好处。一般多项式大小的程序仍能按时间展开成多项式大小的无环程序。

## Cy1. Model and statements

A program has distinct states s and t and m internal states. It accepts iff the enabled directed graph has an s-to-t path. Parallel edges, free edges, arbitrary signs, repeated tests and ambiguity are allowed. We count all $m+2$ **vertices**. Delete loops, edges into s and edges out of t. This does not change the function. Split input variables arbitrarily between two parties. More generally each edge can be controlled by any predicate of just one party's input. For any two states the condition that the arc between them is absent factors as an Alice predicate times a Bob predicate. A communication matrix has one row per Alice input and one column per Bob input, with the ordinary 0/1 value embedded in any chosen field. We will bound the rank of the matrix of **rejection**.

For a loopless directed graph, its cycle rank is zero on an acyclic graph, the maximum over its strongly connected components if it is not strongly connected, and otherwise one plus the minimum rank after deleting one vertex. See [Gruber, §3.1, Definition 1](https://dmtcs.episciences.org/articles/583/download#page=4). Let h bound the cycle rank of the graph on the m internal vertices. A feedback vertex set of size h suffices by induction, taking a vertex of the set in each nontrivial strongly connected step.

On functions on positive integers use the operator
$$
 (Tg)(j)=(j+1)g(j)+jg(j+1),\qquad
 U_{m,h}(j)=\left(T^{\min(m,h)}\left[i\mapsto(2i+1)^{(m-h)_+}\right]\right)(j).
$$
In particular $U_{m,0}(1)=3^m$. Write $C_m=(T^m 1)(1)$, with 1 the constant function. The first values $C_0,\ldots,C_5$ are $1,3,11,51,299,2163$.

**Theorem Cy.** For each $m,h\ge0$, over every field, the maximum rejection rank is exactly $U_{m,h}(1)$ and the maximum acceptance rank is exactly $1+U_{m,h}(1)$. The same values hold if instead a feedback vertex set of size at most h is required. Both maxima are attained together using single positive literals. Furthermore
$$
 U_{m,h}(1)\le(2h+3)^m,\qquad m!\le C_m\le (m+1)(m+2)^m .
 \tag{1}
$$
For specified sizes $b_1,\ldots,b_l$ of the strongly connected components the corresponding rejection maximum without a bound h is $\prod_i C_{b_i}$. The inequalities are uniform in the numbers of input bits and edges. The extremizers may use two independent input bits per possible arc.

**Consequence for standard directed connectivity.** Let $G_n$ test for a directed path on n vertices between distinct specified vertices, using one variable per directed arc. It has a program with n vertices and no smaller program with literal or free edges. For $n\ge3$ every correct program with m internal states and cycle rank h satisfies
$$
 (n-2)!\ \le\ U_{m,h}(1)\ \le\ (2h+3)^m .
 \tag{2}
$$
In particular acyclic programs require $\Omega(n\log n)$ vertices. In a program with $m=O(n)$, h must grow at least as a positive power of n. See [the semantic counterpart](CYCLIC_ACTUAL.md) for a bound even if the program has unrestricted cycles and only the reachable region on rejecting inputs is controlled.

## Cy2. A recursion with ordered terminals

Introduce any number of terminals bearing levels $0,1,\ldots,j$ with $j\ge1$. Vertices besides the terminals will be called internal. Let E be the event that no path from a terminal to a strictly higher terminal has only internal vertices in its interior. Equivalently one may forbid every ascending path between terminals, because an ascending sequence of endpoints somewhere has an ascending consecutive step. Here “ascending” refers to its two endpoints only. With s at level 0 and t at level 1 as the only terminals, E is rejection.

Eliminating all internal vertices will expand $1_E$ into a signed sum of indicators, each requiring just a set of arcs to be absent. The following identity eliminates v. Regard v as an additional terminal. Sum the new indicator over the $j+1$ existing levels for v, and subtract the sum over the j gaps, inserting a fresh level in each respective gap. The result is the old indicator.

Indeed failure persists, since a violating simple path is either intact or split into two, one of which ascends. In the absence of a violation, take the largest level L reachable from v and the smallest level D from which v is reachable by paths without intermediate terminals. Use defaults 0 and j respectively. Necessarily $L\le D$, since otherwise concatenation gives a violation. The permissible positions for v are the closed interval $[L,D]$. This has one more old level than gap. A cycle beginning and ending at v contributes no condition. The proof works also with empty levels.

**Component product.** Suppose a first set A of internal vertices precedes the other set B with no edges from B to A. The term bound for eliminating A with $j+1$ levels and the one for B with $j+1$ levels can be multiplied. Here is the detail about new levels. Apply the one-vertex operations inside A first. Throughout, all vertices of B still remain internal. After the last elimination in A, pay the direct terminal-to-terminal arc prohibitions in the current order. No path with nonempty interior in B can finish at a vertex of A. The only possible destinations for such paths are old terminals. For those comparisons every vertex of A may have its level rounded down to the nearest **old** level. Equivalently keep the vertices of A as source terminals only with those rounded levels, dropping all arcs to them for the remaining computation. The direct prohibitions already paid are retained at their original levels. Hence no inserted level is carried over to B.

This operation also works recursively when a part of A is eliminated. Regard the current terminals, including ancestor pivots, as the old terminals of that recursive call. Its later components, including any pending B, cannot lead back to its finished prefix through still internal vertices. No arc prohibition adjudicated earlier is undone. This proves the product rule by following a topological order of the strongly connected components. With no internal vertices only direct arc prohibitions remain. With m acyclic internal vertices the resulting count is at most $(2j+1)^m$.

## Cy3. The extremal recurrence

For fixed j and h, $U_{m,h}(j)$ is log-convex in m and starts at one. To see this first use $g_a=T^a1$, $r_a(j)=g_{a+1}(j)/g_a(j)$. At $a=0$, $r_0(j)=2j+1$. The next ratio $r_{a+1}(j)$ is a positive weighted average of $r_a(j)$ and $r_a(j+1)$, with weights $(j+1)g_a(j)$ and $jg_a(j+1)$. Hence the ratios increase both in j and in a, by induction. Through $m=h+1$ the desired sequence coincides with $g_m(j)$. For $m\ge h$ it is a positive weighted sum of $(2i+1)^{m-h}$ at fixed $j\le i\le j+h$, hence log-convex by Cauchy–Schwarz. The pieces agree at h and $h+1$. Nondecreasing successive ratios give
$$
 U_{a,h}(j)U_{b,h}(j)\le U_{a+b,h}(j).
$$

Prove the term bound by induction on m. For h zero use the acyclic case. If the graph is not strongly connected, apply the product rule and this inequality. Otherwise in the cyclic case choose v leaving cycle rank at most $h-1$. The new term count is at most $T(U_{m-1,h-1})(j)=U_{m,h}(j)$ by the elimination identity. This proves the upper bound. It is a statement about the number of signed terms even before taking matrix ranks. Every term has rank at most one because arc absences factor, and changing rejection to acceptance costs at most the all-ones matrix. The bound $(2h+3)^m$ follows directly since each elimination has at most $2h+3$ choices starting at $j=1$. For unrestricted component sizes use the product rule with $h\ge m$ separately on each component.

## Cy4. Attainment and the exact unrestricted count

Choose $a=\min(m,h)$ vertices for a core. Include both arcs on each pair of distinct core vertices and both directions between each core vertex and each remaining vertex. There are no arcs between the remaining vertices. Add every s-to-internal arc, every internal-to-t arc and the direct s-to-t arc. Give each possible arc e two parallel positive tests, one controlled by Alice's independent bit $x_e$ and one by Bob's independent bit $y_e$. Deleting the core leaves an acyclic graph.

Eliminate the core first in a fixed order. Starting at levels 0,1 of s,t, the choices correspond bijectively to ordered partitions on the core with s in the first block, t in the last, and every intervening block nonempty. The endpoint blocks may have no core vertices. To invert the choices remove core vertices in reverse order, deleting newly empty intermediate levels. For final levels $0,\ldots,j$, the number of choices on each remaining vertex is $2j+1$. These remaining vertices can be eliminated separately, using the same order on the core each time. Since they have no mutual arcs, the final forbidden arcs are exactly the ascending ones between core terminals, or between an individual remaining vertex and a terminal, including s and t throughout.

Different choices give different forbidden-arc sets. Ascending internal core pairs recover the order and ties there, and arcs from s and to t distinguish the endpoint levels. For each remaining vertex the ascending incident arcs determine its place at or between terminal levels. Each level has a terminal, and the two endpoint comparisons that can be strict are present. This also covers an empty core. Thus there are exactly $U_{m,h}(1)$ distinct forbidden-arc sets, none empty since all include $s\to t$. Their signs are $\pm1$.

For each forbidden set D the term is
$$
  \prod_{e\in D}(1-x_e)\ \prod_{e\in D}(1-y_e).
$$
The evaluation matrix of all squarefree monomials on a binary cube in absence variables is the inclusion matrix of subsets. Ordering by size gives a triangular matrix with diagonal ones. Hence both families of factors have full column rank over any field. The sum has precisely the stated rank, even in characteristic two. Acceptance adds the independent empty monomial. For given component sizes use disjoint complete bidirected blocks with the same s and t and no arcs between blocks. Rejection is the conjunction of the rejections on the blocks, and a single direct arc is enough. The same argument gives exactly the product.

For the full core, $C_m$ counts just those ordered partitions, without remaining vertices. Taking all m internal vertices at distinct intermediate levels gives $m!$ possibilities. There are at most $m+1$ possible numbers of levels and at most $(m+2)^m$ assignments to them. This proves (1). Another description of the signed sum uses nonempty strictly nested chains of closed s-to-t cuts. A chain with j cuts has sign $(-1)^{j+1}$. If the family of closed cuts is nonempty it has a minimum, the reachable set of s. Pair chains by toggling this minimum, leaving only the singleton minimum. An ordered partition is the list of successive layers of such a chain. The identity with this sign works as an integer equality.

## Cy5. A single directed-edge input per arc

Use the ordinary $n=m+2$ vertex complete directed graph with independent bits per arc, after removing loops, arcs into s and arcs out of t. Number the internal vertices. Give Alice the arc $u\to v$ when $u<v$ and Bob the opposite arc. Split the incident arcs of s and t in any fixed way.

Expand rejection in **absence** monomials by Cy4. Work with its coefficient matrix, row monomials on Alice's variables and column monomials on Bob's. The two independent Boolean evaluation matrices are invertible, so its rank equals the communication rank. For every permutation $\pi$ of the internal vertices use the ordered partition with s alone first, those vertices singly in order $\pi$, and t alone last. Select its row and its column. Both uniquely encode the permutation, since one gives the noninversions and the other the inversions with respect to the fixed numbering.

At the row of $\alpha$ and column of $\beta$, a nonzero coefficient requires
$$
 \operatorname{Inv}(\beta)\subseteq\operatorname{Inv}(\alpha).
$$
Indeed otherwise some unordered pair would require both directions to be ascending. Order the permutations by inversion count. This gives a triangular submatrix with diagonal $\pm1$, because the prescribed full order is unique. Thus rank is at least $m!$ in every characteristic. The same minor works for acceptance, since every selected row-column pair includes the direct s-to-t arc in the combined mask. For (2) only rejection is needed.

In the ordinary program model the graph itself with its positive arc tests uses n states. An input consisting of a Hamiltonian s-to-t path is minimal positive. Any accepting simple program path must test all $n-1$ of these positive literals, since otherwise disabling a missed arc preserves acceptance. Removing program cycles on that input is harmless. This gives at least n states. The corresponding example with two independent bits per arc has the same minimum by restricting one party's bits to zero. Formula (2) now follows from the upper bound on rejection rank for any state representation. In the acyclic case it gives $m_{\rm prog}\ge\log_3((n-2)!)$ internal states. The simple unfolding by length costs $O(n^2)$ states. No matching upper bound for the acyclic simulation is proved here.

## Cy6. What the parameter controls

- The argument applies to all directed literal programs in the stated model, including nonuniform ones. The communication cut is a partition of input coordinates. It never partitions the visits of an accepting path, which may visit the two parties alternately.
- The extremal assertion is for **communication rank**, not for the minimum number of acyclic states needed by every program with a given cycle rank. The lower bound on eliminating cycles is superlinear in the number of original vertices. The example has quadratically many input bits and may have quadratically many edges. The proof does not give a superlinear bound in the number of input bits, nor the same gap when size counts wires or branching is bounded.
- Ordinary communication rank across a partition of N binary input bits is at most $2^{\lfloor N/2\rfloor}$. Inverting this universal rank bound alone cannot give a superpolynomial state lower bound. A time-unfolding of any polynomial-state program remains polynomial. The result separates resource costs within nonuniform graph models and leaves P versus NL open.
- [Semantic extensions](CYCLIC_ACTUAL.md) prove a stronger consequence for reachable cycles on negative inputs. [Original literature and reproduction notes](CYCLE_REVIEW.md) distinguish the lower bound from older communication results. No claim of priority or external peer review is made.
