# Coefficients of dual directed connectivity on acyclic graphs

审查稿 · Working paper　[DG · 对偶连通多项式的系数](../units/DG.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. Evidence C for proofs, G for the two universal extensions refuted below, F for enumeration. Not externally reviewed. The chronological notes (omitted) retain an unsuccessful cancellation argument before the counterexamples.

**中文说明。** 把某条边的开关置为 1 表示删掉这条边。剩下的路能不能把起点和终点断开，可以唯一地写成一个每个开关至多用一次的多项式。2023 年的文章报告了在作者考察的图上出现的两个规律。我们找到一张八个点的图，有一项的系数是 2。另一张十个点的图中，有两项没有唯一的最小共同上界，连格的基本条件也不满足。进一步，给定一项求系数可以编码两组计数之差。这些结论涉及对偶多项式。原论文关于“开关置 1 表示有边”的主结果仍然有效。系数难求也没有证明判断连通性本身需要大空间。

## Dg1. The question and a reduction

[Iraids and Smotrovs, Representing polynomial of ST-Connectivity, DMTCS 25:2, #22 (2023), §6, p.11](https://dmtcs.episciences.org/12772/pdf#page=11) describe two observations about the **dual** of acyclic-quiver connectivity for examples they analyzed. They concern the coefficient set $\{0,1,-1\}$ and whether the support augmented by the empty set forms an Eulerian lattice under inclusion. They explicitly did not establish these assertions for all quivers. The statements below disprove those extensions. Their theorem on the original connectivity polynomial in edge-presence variables is a different claim.

Write $d_G(z)=1$ when deleting all edges e with $z_e=1$ destroys all directed s-to-t paths. Every arc has its own Boolean variable. Use the unique multilinear expansion over the integers
$$
 d_G(z)=\sum_{F\subseteq E} c_F\prod_{e\in F} z_e,\qquad
 c_F=\sum_{J\subseteq F}(-1)^{|F|-|J|}d_G(1_J).
 \tag{1}
$$
In particular variables outside F can be set to zero to compute this coefficient. They represent edges that are **present** in these evaluations.

For any finite simple bipartite graph $H=(A,B;E_H)$ with no isolated vertices, use the four layers $\{s\},A,B,\{t\}$. Insert all $s\to a$, all $a\to b$ for $ab\in E_H$, and all $b\to t$. This is a simple acyclic graph with a single source and a single sink. Every edge lies on a path of length three. Identify the first and last layer arcs with $V(H)$. If the middle-layer deletion variables are zero then $d_G$ is precisely vertex cover on H. For any set F of outer arcs put $J=V(H)\setminus F$. Let $N[J]$ be its closed neighborhood, and $I(K;x)=\sum_{L\ \mathrm{independent\ in}\ K}x^{|L|}$. Then
$$
 c_F=
 \begin{cases}
 0 & J\text{ contains an edge},\\
 I(H-N[J];-1)& J\text{ is independent}.
 \end{cases}
 \tag{2}
$$
Indeed take complements of the vertex covers in (1). If J is independent, the possible complements are exactly $J\cup L$ with L independent outside $N[J]$, and the sign is $(-1)^{|L|}$. There is no additional parity factor. In particular the coefficient of the set of all outer arcs is $I(H;-1)$.

## Dg2. Magnitude two, all integers and the Eulerian obstruction

Take $H=C_6$. Its independent sets have counts $1,6,9,2$ by size. The coefficient of all six outer arcs is $1-6+9-2=2$. G has eight vertices and twelve arcs. Taking k disjoint copies of H before attaching the same s and t yields coefficient $2^k$. Each internal vertex still has total degree three. More generally take $K_{r,r}$ with a perfect matching removed, $r\ge2$. Its independent sets are subsets of either side, counted just once at the empty set, and the r matched pairs. The alternating sum is $r-1$. A disjoint single edge changes the sign by multiplicativity. A four-vertex path gives zero. All integers thus occur.

For any monotone Boolean function vanishing at zero let $\mathcal P$ consist of the empty set and the sets with nonzero integer coefficients. At each nonempty $F\in\mathcal P$,
$$
  \mu_{\mathcal P}(\varnothing,F)=-c_F.
$$
Indeed the function must take value one at $1_F$, else all its values below would be zero and (1) would give $c_F=0$. The sum of coefficients up to F is therefore one. This is exactly the Möbius recursion with initial value one after negating the nonempty coefficients. In the cycle example the bottom interval to the outer-arc set has Möbius value $-2$. This is impossible in an Eulerian poset, where every interval has Möbius value of magnitude one. All subsets of the outer-arc set are still outer, so no mixed terms can change this interval.

## Dg3. Even the lattice property can fail

Take $A=\{a,b,c,d\}$ and $B=\{u,v,w,z\}$ with edges
$$
 au,\ av,\ aw,\ bu,\ bz,\ cv,\ dw .
$$
This middle graph is a tree. The two outer-arc sets $X=\{a,b,v,w\}$ and $Y=\{u,v,w,z\}$ are minimal covers, each with coefficient 1 by (2). Write $Z=X\cup Y$. Its missing vertices are c and d. Removing their closed neighborhood leaves the path $a,u,b,z$, of order four. Removing just the closed neighborhood of c or just that of d leaves a six-vertex path. Using $I(P_j;-1)=I(P_{j-1};-1)-I(P_{j-2};-1)$ with initial values $1,0$ gives
$$
 c_Z=0,\qquad c_{Z\cup\{c\}}=c_{Z\cup\{d\}}=1.
$$
Both larger sets are upper bounds of X and Y in the full support. Their intersection is Z. Any least upper bound would have to equal Z. Hence this poset is not a lattice. Variables on the middle arcs are present as independent inputs of the full graph throughout this argument.

## Dg4. Exact coefficient evaluation is GapP-complete

Use polynomial-time **value-preserving** reductions of integer-valued functions. GapP can be defined by differences of two counts of polynomially checkable, polynomial-length witnesses. See [Fenner, Fortnow and Kurtz, Gap-Definable Counting Classes, Proposition 3.5](https://www.cse.sc.edu/~fenner/papers/gaps.pdf). Membership follows immediately from (1), by counting the contributing subsets separately for the two parities. Reachability is polynomial-time decidable.

Here is a direct proof of hardness. First consider the signed sum over satisfying sets L of a positive CNF, giving each set weight $(-1)^{|L|}$. Its bipartite incidence graph H has one left vertex per variable and one right vertex per clause. Then
$$
 I(H;-1)=\sum_{L\text{ satisfies all clauses}}(-1)^{|L|}.
 \tag{3}
$$
In fact after choosing the left part of an independent set, each unhit clause is a freely optional right vertex. Even one unhit clause cancels the sum for this choice.

Starting with a Boolean CNF, replace the positive and negative literals of each variable by distinct positive variables a and b. Add a private variable u and three clauses
$$
 (a\vee b),\quad (a\vee u),\quad (b\vee u).
$$
If both a and b are selected the two options for u cancel, including in the presence of any other clauses avoiding u. Otherwise exactly one is selected, u is forced and the pair of selections contributes sign $+1$. The signed sum hence equals the ordinary number of satisfying assignments.

To encode the difference of two witness counts, use a selector bit with value zero for the first predicate and one for the second. Use a fixed polynomial number of witness bits padded by forced zeros, and require the selected predicate on that register. A polynomial verification algorithm can be unrolled into its deterministic gate computation in polynomial time. At each time step encode the bounded tape, head and state, and compute the next configuration by local gates. Introduce one variable per gate and impose the two directions of its defining equivalence by clauses, plus the output condition. Within fixed selector and witness values there is exactly one extension if the verifier accepts, none if it rejects. Thus the two selector slices have precisely the two prescribed cardinalities. Fan-in two and unary gates suffice, with clause width at most three.

After the positive transformation above, let q be the positive variable for selector value one. Add two new variables l and r and clauses
$$
 (l\vee r),\qquad(q\vee l),\qquad(q\vee r).
$$
If q is zero both new variables are required, giving signed sum one. If q is one the allowed sets give $-1-1+1=-1$. This change still permits cancellation at every original private u. Thus (3) is exactly the required difference. Equations (2)–(3) produce a single coefficient of the dual on a four-layer simple graph. All right and left vertices have positive degree, and clause size at most three can be retained. The two sides of the reduction do not identify presence variables with deletion variables. This proves the completeness assertion.

One consequence is that an integer of bit length b, with either sign, can be represented by a coefficient on $O(b+1)$ vertices and arcs. A comparator on b witness bits accepting those strings whose binary value is less than the desired magnitude uses $O(b)$ gates by a single scan with equality and less-than flags. Use the positive construction alone, adjoining a disjoint edge to the middle graph if the sign must change. Conversely $|c_F|\le2^{|F|}$ directly. These observations describe coefficient size. They do not imply a space lower bound for evaluating $d_G$ on an ordinary input.

## Dg5. Relationship to other results

The value $I(H;-1)$ has been studied independently as the alternating number of independent sets, for instance by [Cutler, Kahl and Zielonka, 2024 preprint](https://arxiv.org/abs/2409.14576). Neither this invariant nor signed enumeration is claimed as a new concept. The elementary restriction, the examples and the full integer reduction above are local derivations. The search so far has not established priority. The rank expansion in [Cy](CYCLES.md) counts signed terms **before** equal masks are merged. Its proof allows precisely the cancellations and multiplicities seen here. The sharp $3^m$ bound for acyclic skeletons is consistent with these examples.

[Independent replay](scripts/audit_dual_dag.py) · [data](audit/dual_dag_results.json). The eight- and ten-vertex counterexamples can also be checked using only (2), with no reliance on the search. The general completeness assertion has not been formalized in Lean.

## Dg6. Kernel-checked portion

[DualDag.lean](lean/DualDag.lean), Lean 4.19.0 and Std. A word assigns deletion bits to natural-number arc IDs. Each triple lists the three IDs of one path. The cycle uses the bipartite graph on two sets of three vertices with the three diagonal edges removed. The tree uses the displayed seven arcs in order. The translation from labelled graph to these exhaustive lists of paths is by inspection. The program evaluates the conjunction of the corresponding three-bit disjunctions.

The theorem extract identifies an iterated difference with the sum of coefficients of all monomials having the prescribed set of variables, allowing repetitions in the representation. The theorem realizes constructs a polynomial for every such list of paths. The results nonunit and no_join_poly apply to **any** representation of the two functions. The theorem certificates includes their existence. In the second case Word predicates are required to vanish outside indices 0 through 14. The two upper bounds exclude every least upper bound among all allowed sets, including sets using middle edges. The computations magnitude_two and values use kernel reduction. Neither the proof of the general graph translation nor Dg4 has been checked by this module.
