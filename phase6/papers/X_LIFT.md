# One-bit XOR search, partial coverage and paired path and cut certificates

审查稿 · Working paper　[X · 单比特 XOR 提升与路径、割的联合代价](../units/X.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Draft X, from [Xr](../source/XOR_LIFT.md) and [Xc](../source/XOR_CUTS.md). All ranks and identities are over $\mathbb F_2$ or a stated extension. Rates use real logarithms to base two. The involution, rectangle rank method and reversible pebbling connection have precedents in [KRW composition via lifting, §2.5](https://jakobnordstrom.se/docs/publications/KRWcomposition_CompCplx.pdf#page=16) and [TR19-186 rev. 4](https://eccc.weizmann.ac.il/report/2019/186/revision/4/download/).*

## 1. The finite inequality

Let subcubes $Q_j$ cover $\{0,1\}^n$. Write $k_j$ for their codimensions. Let $d$ be the least $r$ for which 1 is a linear combination of
$$
 1_{Q_j} z^A,\qquad A\cap\operatorname{fix}(Q_j)=\varnothing,\quad k_j+|A|\le r .
$$
Use multilinear representatives on the Boolean cube. This equals the Boolean Nullstellensatz degree for the incompatible system excluding each subcube, using the equations $1_{Q_j}=0$. Expand multipliers, substitute fixed bits and reduce repeated variables. Conversely each multilinear reduction can be lifted with multiples of $z_i^2-z_i$ without increasing the degree. A representation exists at degree $n$ by separate point indicators.

Alice has $x\in U$, Bob $y\in V$. They must return a specified $Q_j$ containing $x\oplus y$. If $d>0$ and there is a deterministic protocol with $L$ leaves, then
$$
 (|U|+|V|-2^n)_+\le L R(n,d),\qquad R(n,d)=2\sum_{i=0}^{\lfloor(n-d)/2\rfloor}\binom ni .
$$
The same holds for a cover by $L$ valid rectangles of odd multiplicity.

By finite dimensional separation there is a function $w$ summing to one and orthogonal to every displayed generator of cost $<d$. The matrix $W_{xy}=w(x\oplus y)$ satisfies $W^2=I$. Diagonal entries sum squares, and off-diagonal terms cancel in pairs by the nonzero XOR translation. Deleting rows and columns therefore leaves rank at least the left side. On a subcube of codimension $k$, restrict $w$ to its $n-k$ free bits, obtaining $g$. The coefficient of $z^B$ equals
$$
 \sum_{z}g(z)\prod_{i\notin B}(1+z_i)
$$
over free positions. For $|B|>n-d$ this vanishes by orthogonality as $k+n-k-|B|<d$. On a valid nonempty rectangle the fixed input coordinates have fixed values separately on each side, by holding the other side fixed. Expand $g(x'\oplus y')$ on the remaining bits. Each product has row or column degree at most $\lfloor(n-d)/2\rfloor$. Group by the monomial on that side. This gives at most $R(n,d)$ rank-one matrices. Zero extend each rectangle to the original domain and add. Odd multiplicity suffices to recover $W$ restricted to $U\times V$. Ordinary existential coverage does not suffice. When $V$ is full and depth is $D$,
$$
 |U|/2^n\le 2^{D+1}\exp(-d^2/(2n))
$$
by the lower binomial tail, for example by optimizing the centered exponential moment bounded by $\exp(nt^2/8)$.

## 2. Agreement search on a DAG

Let $z_v=[x_v=y_v]$ at each vertex of an $n$-vertex DAG with sole sink $t$. Use the cubes $z_v=0,\ z_{P(v)}=\mathbf 1$ where $P(v)$ is the set of predecessors, together with $z_t=1$. Complementing coordinates preserves degree. Here $d=p$, the reversible pebble price of visiting $t$ from empty, requiring parents present to insert **and** erase. Indeed monomials indexed by sets of size at most $r$ are vertices of the configuration graph. The generators for an ordinary cube are sums of the endpoints of one legal toggle. The sink cube gives unit vectors at configurations containing $t$. A path to such a configuration gives the constant monomial by summation. In its absence the sum of coefficients over the empty component kills all generators and detects the constant. Fixing $x_t=1,y_t=0$ gives degree at least $p-1$ on the other $n-1$ coordinates. Multiply any restricted identity by $1+z_t$, restore the sink violation, and add $z_t$.

Indegree-two families with $p=\Omega(n/\log n)$ follow already from high black price, for instance [Pp1–3](../source/PORT_PEBBLING.md) with a binary collector, cleaning after reaching the target. A polynomial-time layout can replace random slots by the support of a fixed power of the lazy torus in [the routing construction](../source/ROUTING.md). Pad to a square $R_0=\lceil\sqrt{512h}\rceil^2\le2048h$ and take the nontrivial eigenvalue bound strictly below $1/256$. The transition mass between two $8h$ sets is at least $64h^2/R_0-8h\lambda>0$. Use fixed-size private rows, keeping duplicate slots or replacing dummy slots by a real source. Sizes at neighboring scales differ by a bounded factor and a final unary chain can fill the remaining budget. Thus exact deterministic communication on all label pairs costs $\Omega(n/\log^2 n)$. With constant error, binary search for the first unequal label in topological order by independent public random inner products on each tested interval. With error at most $1/(4\lceil\log(n+1)\rceil)$ per test this uses $O(\log n\log\log(n+2))$ bits.

### Monotone consequences

For independent permissions $X_{v,a,b}$ define
$$
 R_v(b)=\bigvee_a\left(X_{v,a,b}\wedge\bigwedge_{u\in P(v)} R_u(a_u)\right),\qquad F_G=R_t(1).
$$
On $A_x$ activate only each actual entry and answer. On $B_y$ deactivate only the opposite answer at each actual entry. By induction only the prescribed value is possible. All vertices are ancestors of $t$, so $A_x$ is minimal positive. Positive differences from $A_x$ to $B_y$ give exactly agreement violations. A fan-in-two monotone circuit accepting fraction $\rho$ of the $A_x$ and rejecting all $B_y$ yields a protocol of its depth by letting the positive player choose at OR and the negative player at AND. Thus a linear-size monotone function can require monotone depth $\Omega(n/\log^2 n)$, with exponentially small coverage below a sufficiently small multiple of that threshold. Directed monotone reachability by repeated squaring yields a program bound $\log(S+2)=\Omega(\sqrt n/\log n)$ for full coverage, counting states and edges.

For undirected monotone networks choose a path for each positive and a reachable cut for each negative. Each edge gives a rectangle of users and crossings. Their multiplicity is odd for each pair, giving an edge lower bound $2^{\Omega(n/\log^2 n)}$ for full coverage. For directed networks forward crossings alone need not be odd. With at most $b$ such crossings use rectangles indexed by nonempty sets of at most $b$ edges, requiring simultaneous path use and forward crossing. Multiplicity is $2^a-1$ at a pair with $a$ forward crossings. Thus $L$ may be replaced by $\sum_{j=1}^b\binom{|E|}j$.

On ordinary tables the two permission bits at each address are complements. Every monotone separator of these $A_x,B_y$ is forced to compute ordinary DAG evaluation there by containment. In particular one can adjoin a universal circuit-value interpreter of comparable size to a high-price graph. For each of $j$ circuit gates use two lists of $j$ candidate inputs, retaining only earlier gates, with constant-zero or projection selectors and binary OR trees, then a local table. Pad unused entries by constants. Connect unused branches by projections and select the interpreter at the final gate. This costs $O(j^2)$ vertices and is logspace indexable by gate and slot counters. A high-price part of comparable size can be indexed by recursive level, node and constant walk slots of the fixed-power square graph above, including duplicates, or given a fixed block of zero tables with known offsets in the reduction. The graph structurally still requires the hard branch to reach its output in the pebbling game. On the interpreted tables any such separator solves circuit value. A uniform NL algorithm for this particular extension would imply $\mathrm P=\mathrm{NL}$. This observation does not assert hardness of every high-price topology.

## 3. Coordinated completions of ordinary Boolean tables

Use ordinary independent Boolean cells $D_{v,a}$, $M=\sum_v2^{|P(v)|}\le4n$. A value labeling $x$ fixes exactly the cells $I_x=\{(v,x_{P(v)})\}$ to $x_v$. All other entries are free, so uniform tables yield uniform labels. A correct signed directed program provides on every positive completion some enabled simple path, and on every negative completion some closed vertex cut containing the start but excluding the terminal. Fix the actual cells. Each possible path's enabled condition, or cut's closed condition, is empty or a subcube of the remaining coordinates. Let $a_x,b_y$ denote their respective cover degrees as in §1. Equivalently choose
$$
 \sum_\pi A_{x,\pi}=1,\qquad \sum_C B_{y,C}=1
$$
supported termwise on enabled paths or closed cuts and of degrees at most $a_x,b_y$. A nonzero polynomial supported on a subcube equals its indicator times its restriction there. The degrees add because the full fixed-coordinate monomial times a highest free monomial cannot cancel.

On sets of positive and negative labels of respective fractions $\rho_+,\rho_-$ satisfying $a_x\le a,b_y\le b$, put $L_M(k)=\sum_{j=0}^{\min(k,M)}\binom Mj$. Then
$$
 \rho_++\rho_-\le1+
 2^{D+1}L_M(a)L_M(b)
 \exp(-(p-1)^2/(2(n-1))),\qquad
 D=O(\log^2(S+2)+\log(M+2)).
$$
For a missing cover one may use infinite degree and exclude that label.

Write $x^\circ$ for the actual table extended by zero. On the positive side fill all free cells from $y^\circ$, and on the negative side fill them from $x^\circ$. The two resulting tables $D^+,D^-$ differ only at jointly actual cells. Separately run a protocol on unrestricted pairs $(x,\pi),(y,C)$ without testing compatibility. Pad the path to a public power-of-two length with terminal repetitions. Alice sends a midpoint state and Bob reports side of cut. Keep a half with endpoints inside then outside. No monotonicity of cut membership is needed. At the resulting real edge Alice reports the literal or constant. Each transcript is a rectangle $P_\ell\times Q_\ell$ within this enlarged input space. Define
$$
 H_\ell=\sum_{\pi:(x,\pi)\in P_\ell} A_{x,\pi}(y^\circ|_{\overline I_x}),\quad
 K_\ell=\sum_{C:(y,C)\in Q_\ell} B_{y,C}(x^\circ|_{\overline I_y}) .
$$
Their ranks are at most $L_M(a), L_M(b)$ by row and column expansions in common features. The sum of their entrywise products is the all-ones matrix by the partition into transcripts. A nonzero entry implies an actual passing path and closed cut. The chosen literal passes in $D^+$ and fails in $D^-$. Thus it fixes both sides' bits at one vertex and all its parents. The support lies inside that conflict rectangle, though it need not itself be rectangular. Multiply entrywise by $W$ from §1 on the $n-1$ coordinates. Restrict $W$ to the conflict rectangle before multiplying. Product ranks multiply as an upper bound by rank-one expansion. Summing proves the inequality, with a trivial estimate if $p=1$.

For the high-price graphs, $\log(S+2)\le c_0\sqrt n/\log n$ and $a=b=\lfloor c_1 n/(\log^2 n\log\log n)\rfloor$ with small constants give $\rho_++\rho_-\le1+2^{-\Omega(n/\log^2 n)}$ by $L_M(k)\le(eM/k)^k$ for $1\le k\le M$. This is a sum bound. If on one side every filling of $k$ designated free bits has a witness using only those bits and actual entries, its degree is at most $k$ by point indicators. An odd cover by paths of width at most $k$ also suffices. On a negative labeling keep paths consistent on actual cells and make an edge of a hypergraph from the free cells tested both ways on each such path. A transversal $T$ is equivalent to rejection for every filling of $T$ after releasing both signs on the other free cells. A surviving path would be consistent on $T$, and any unhit path can be realized there. Assign the reachable cut to each filling, so $b_y\le|T|$.

## 4. A second inequality and a counterexample to inferring size from rank

Stop at first acceptance, unroll for $S$ steps and give the terminal a single waiting transition at each remaining layer. Assign each layered edge an independent indeterminate $w_e$ over $\mathbb F_2$ and use the rational function field. Paths have distinct monomials. Let $P_D(u)$ and $Q_D(v)$ be the forward and backward total weights, $F_D$ the complete weight and $\chi_e$ the literal indicator. Telescoping the successive transitions gives
$$
 1=\sum_{e=(u,v)}
 \frac{P_{D^+}(u)}{F_{D^+}}\,w_e
 (\chi_e(D^+)-\chi_e(D^-))Q_{D^-}(v).
$$
Indeed the sum before division is $F_{D^+}-F_{D^-}$, with first term nonzero and second zero. Any weights preserving these two conditions suffice. Do not omit prefixes that themselves lack a positive continuation. Sum first over every occurrence testing a given cell $i$. Split the resulting matrix by the two conflict directions $x_v=b,y_v=1-b$ and zero extend, obtaining $H_i^b$. Each matrix is supported in the corresponding actual conflict rectangle. Over the extension field binary matrices keep their rank. As in §3, with $\lambda=n-1$,
$$
 (|U|+|V|-2^\lambda)_+\le R(\lambda,p-1)\sum_{i,b}\operatorname{rank} H_i^b .
$$
Thus some merged contribution has exponential rank on high-price graphs with all labels. On each rectangle the literal difference is constant. If each normalized forward term has degree at most $a$ in the free cells for each positive label and each backward term degree at most $b$ for each negative label, the rank per edge contribution is at most $L_M(a)L_M(b)$ on the standard coordinated filling. Merging parallel identical tests between identical layered endpoints costs only addition of weights. There are $O(S^3(M+1))$ types. Under these additional degree assumptions, at the preceding small thresholds the log state lower bound improves to $\Omega(n/\log^2 n)$. Neither degree assumption is a consequence of small path and cut cover degrees.

**Chain counterexample.** On a chain of $n\ge2$ vertices use the deterministic program remembering only the current bit and the position. Each table is unary after the source. Every query is at its true address. The path and cut degrees vanish, using the actual run and the cut along the rejecting run. Nevertheless the source cell already has merged rank at least $2^{n-2}$ in direction one, for every coordinated completion and all weights giving nonzero total on all positives. Restrict to $x_1=x_n=1$, $y_1=y_n=0$. The first transition contribution equals the acceptance weight after changing only the negative source to one, divided by the positive weight. Until the two label sequences meet, their previous bits are different and both unary cells agree across the coordinated tables. The modified run follows $x$ until a meeting, then follows $y$ to rejection. If there is no meeting the positive run occurs exactly, including its weight. Hence the restricted matrix is
$$
                 \prod_{i=2}^{n-1}[x_i\ne y_i],
$$
a permutation matrix. This program uses $O(n)$ states and has neither rereading nor irrelevant contradictory branches. It refutes a general polynomial raw-rank upper bound in terms of state count. It does not test a relative rank bound adapted to the particular hard graph.

High polynomial degree alone is also cheap. An optional preliminary deterministic conjunction followed by the same computation in both outcomes produces a high-degree prefix with linear overhead. Conversely the bounded-width violations in §2 cover all assignments yet can have high identity degree. They can be guessed and tested by a linear-state tautology program. No conclusion here separates general signed programs from polynomial time.
