# Increasing the program-size range for Odd

审查稿 · Working paper　[N · 普通图与二分图上的 Odd](../units/N.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026, local evidence C, with the expander embedding method from [Krivelevich, Expanders – how to find them, and what to find in them, §8.1 pp.18–19](https://www.claymath.org/wp-content/uploads/2022/03/Krivelevich-Clay-Lecture.pdf#page=19). Keep [T1–7](ODD_LINEAR.md) as a separate earlier proof.

## Te1. Conclusion

The whole assertion of T1 still holds on both $K_{2n}$ and $K_{n,n}$ with the larger range
$$
 \log_2(S+2)\le c_0 \frac{n^{1/6}}{(\log_2 n)^{5/6}}.
 \tag{1}
$$
Here S counts vertices of an arbitrary signed directed nondeterministic program sound on the Odd negatives. In particular on a uniform perfect matching the probability of even one accepting walk testing at most $c_1n^2$ different absent edges is at most $2^{-c_2n}$. As in T7 the exponent of the tail has optimal order at a fixed small constant cost fraction. If one wants to use only the $2^{h^{1/3-o(1)}}$ form of the monotone circuit lower bound for separating matchings from odd cuts, take $\log(S+2)\le n^{1/6-\xi}$ for any fixed $0<\xi<1/6$. This also strengthens the Odd component of [W3](INTERPOLATION.md), where the RELGEN exponent range is larger still.

## Te2. A deterministic embedding fact

Let $0.98a\le v\le a$ and let J be a graph with v vertices and an edge between every two disjoint sets of size at least $a/10$. For all large a, **every graph T of maximum degree at most three on at most $c a/\log_2 a$ vertices is a minor of J** for an absolute $c>0$. In particular the same assertion holds for topological minors. This is the separator-or-minor algorithm of the reference, specialized to the sizes of T3. We give its short proof to make the expansion hypothesis and constants unambiguous.

Keep a partition into discarded vertices A, the union B of already used branch sets, and the remaining vertices C. Initially only C is nonempty. We maintain
$$
 |N(A)\cap C|\le |A|/10,\qquad |B|\le a/10 .
$$
The branch sets are disjoint, connected, and of size at most $100\log_2 a$ each, supporting the induced list of chosen target vertices (extra edges ignored). Choosing $c=1/2000$ suffices for the second invariant. If all vertices of T have models we are done. Otherwise choose one without a branch set.

* If any of its already represented neighbors has no outside neighbor in C, move that entire neighbor's branch set to A and drop that neighbor from the represented list.
* Otherwise, if there is a nonempty $U\subseteq C$ of size at most $|C|/2$ with $|N(U)\cap(C\setminus U)|< |U|/10$, move U to A.
* Otherwise J on C has diameter at most $2\lceil\log_{1.1}a\rceil+2$. Indeed a ball grows by a factor at least 1.1 until its size is above half of C. Two such balls intersect. For each of the at most three represented neighbors choose one neighbor vertex in C. Connect the choices inside C by at most two shortest paths, or take an arbitrary singleton if there were none. This uses at most $100\log_2 a$ vertices for large a. Move that set to B to represent the new vertex.

The first invariant survives every step, since C only shrinks and the new discarded sets pay for their own neighborhoods in C. C never empties. More precisely, if $|A|$ first reaches $a/10$, then $|A|\le0.55a$ at that moment. This follows from discarding either at most half the remaining vertices or a single logarithmic branch set. Then
$$
 |C\setminus N(A)|\ge0.98a-0.55a-0.1a-0.055a>a/10.
$$
This contradicts the assumed edge between large sets. Thus A is always smaller than $a/10$. The process terminates as $2|A|+|B|$ strictly increases and is bounded by $2v$. At termination each edge of T can be assigned a single edge between the corresponding branch sets. Inside each branch set, connect at most three contacts by a tree and take their median as center. With two contacts take either endpoint, with a repeated contact take the repeated vertex, and with no contacts use any vertex. The paths to the contacts share only their center. Thus the model is a subdivision.

## Te3. Substitution and audit of the exponent

Use T3 steps 1–4 up to the sentence just before the application of the Alon–Seymour–Thomas separator theorem. They yield, except with probability $\exp(-\Omega(M))$, a simple auxiliary graph $J[A'\setminus D]$ satisfying Te2, with
$M/(2K)\le a\le 2M/K$. Its edges retain the private records of auxiliary vertices. No additional conditions on the erased set D are needed. Apply Te2 **directly to the desired subcubic target**, without embedding a clique first. The prescribed path replacements of T3 step 5 still allow every target edge to have odd length in the physical graph, because every used auxiliary edge has its own private group and is used at most once. Fixing the host graph by averaging works as before. Thus in T3 we may take
$$
 u_M=\left\lfloor\frac{M}{5000 K\log_2 M}\right\rfloor .
$$
Indeed $c a/\log_2 a\ge M/(4000 K\log_2 M)$. The constants $C,q,d,K$ of T3 remain unchanged.

In T5 the selected subcubic target has $2h(2h-1)$ vertices with $h=\lfloor\sqrt{u_M}/3\rfloor$. It fits this bound, and $h=\Theta(\sqrt{n/\log n})$ since T6 has $M=\Theta(n)$. A single selected physical port per model vertex still suffices, since the degree is at most three. The perfect matching implementation uses the fact that each original edge is replaced by a path of odd length, without imposing any length on unused edges. The restriction in T5 therefore remains a separator of all perfect matchings and all Odd negatives. Its monotone circuit has size at most $O(S^3\log(S+2))$ after Boolean reachability squaring, with the fixed polynomial input and edge overhead absorbed at the stated cutoff. In particular use $\log(S+2)+O(\log n)$ if S counts only vertices and parallel edges are free. The [Cavalar et al. separation bound as audited in O2](ODD.md) rules this out for sufficiently small
$$
 \log_2(S+2)\ \le\ c\frac{h^{1/3}}{(\log_2 h)^{2/3}}
 =\Theta\!\left(\frac{n^{1/6}}{(\log n)^{1/6+2/3}}\right).
$$
This is (1). T2 gives the same exponentially small shattering failure probability, and T6 transfers it unchanged. The shattering, deletion, and hidden-template constants are independent of S at this cutoff. The small parameter $c_0$ in (1) and the large-length threshold absorb floors and the fixed polynomial overhead. $\square$

## Te4. Scope

The improvement here uses minor universality, a published graph-theoretic argument. It does not improve the underlying circuit lower bound for matching against odd cuts. [Krivelevich–Nenadov, arXiv:2503.06826v2, Definition 1.1 p.1, Theorem 1.4 pp.3–4](https://arxiv.org/pdf/2503.06826v2#page=3) also give a sharp universality result for strong small-set expansion. Our large-set crossing event alone need not imply expansion at singleton scale, which is why Te2 includes discarding and rebuilding. No theorem about vertex-cover negatives has been substituted for one about odd cuts.
