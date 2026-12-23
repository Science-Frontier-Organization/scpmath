# A common promise with two algorithms and the cost of a single extension

审查稿 · Working paper　[S · 单调承诺问题与不相容的全域扩展](../units/S.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review draft S. [Original record](../source/INTERPOLATION.md). The extension equivalence concerns this particular promise. Compare the distinct total construction in [Q](Q_AFFINE.md).*

## 1. Statement and exact separation

Let $A(x)=\mathrm{RELGEN}_m(x)$ for $m\ge2$. Each edge of $K_{m,m}$ is encoded by an OR of $m$ bits of $y$, giving graph $\bar y$. The input has $2m^3$ bits. Require acceptance when $A(x)=1$ and $\bar y$ is exactly a perfect matching, and rejection when $A(x)=0$ and $\mathrm{Odd}(\bar y)=0$. The positive promise can also be enlarged to all cases where both functions give one. The negative promise is downward closed.

There is a uniform L algorithm by computing only Odd with block scans. A separate logspace-uniform polynomial-size monotone circuit unrolls only the generation function. They need not agree off the promise. Further computable polynomial-width OR lifting preserves both algorithms, and a restriction to one slot per block preserves depth lower bounds.

**Depth.** Every binary monotone separator has depth $\Omega(H(m))$, $H(m)=(m/\log^2m)^{1/3}$. Indeed suppose its depth is at most $cH(m)$. Unfold it into a formula of size below $2^{cH(m)+1}$. For each fixed negative $x$, allowing only the first bit in each block gives an Odd-sound circuit. By the separator lower bound [N §1](N_ODD.md) and the orbit argument [L §4](L_PROJECT.md) it accepts at most a $2^{-\gamma H(m)}$ fraction of uniform matchings for small enough $c$. Draw $m^3+1$ independent matchings. With positive probability every one of the at most $2^{m^3}$ negative $x$ has a rejection somewhere in this list, by a union bound. Every positive $x$ is accepted everywhere on the list. Conjoining these instances computes $A$ at depth $cH(m)+O(\log m)$, contradicting the depth $\Omega(\sqrt m)$ obtained by embedding L §6 at scale $w=\Theta(\sqrt m)$ with one slot per input and sufficiently small constant. This list may depend on the separator.

## 2. One-sided coverage and zero queries

Take independent minimal generating samples from [M variants §2](M_VARIANTS.md) in the version **without** orbit conditioning, and uniform bipartite matchings with one uniform active slot per present edge. This is a common efficiently samplable distribution, minimal relative to either positive promise. It need not consist of prime implicants of every extension. We claim that a signed directed program rejecting the negative promise with
$$\log(S+2)\le c\,m^{1/24}/(\log m)^{2/3}$$
has probability at most $2^{-\Omega(m)}$ of any successful walk with at most $c'm^3$ distinct negative coordinates.

Fix the hidden generation layout, leaving at most $C_xm$ candidate variables. Fix the graph template and permutation of N §§3–4 and one representative per candidate block, leaving at most $C_ym$ further variables. Only the independent label words $a,t$ remain random. For a sound monotone program $P$ on the restriction, at each negative assignment to the free generation bits, acceptance over $t$ is at most $2^{-\delta_y m}$ by N §3. Take constant integer $r$ with $r\delta_y>C_x+1$. Conjoin $r$ copies with independent $t_j$ and common generation bits. By a union bound this fails soundness on the restricted generation problem with probability at most $2^{-m}$. Otherwise Boolean squaring and the balanced conjunction cost depth $O(\log^2(S+2)+\log m)+\lceil\log r\rceil$, within [M §3](M_RELGEN.md) after its table substitution. Thus the accepted fraction over $a$ is at most $2^{-\delta_x m}$. Writing $p(a)=\Pr_t[P(x(a),y(t))=1]$ gives
$$
 (\mathbb E_a p(a))^r\le\mathbb E_a p(a)^r\le2^{-m}+2^{-\delta_xm}.
$$
Hence coverage on the product is at most $2^{-\delta m}$ at every fixed layout.

In reverse reveal only the actual input and the used generation roles and wiring. Select one cheap accepting walk if present. On the generation side each queried zero is a candidate with conditional probability $O(m^{-2})$ by the hidden slots of M. A zero in a present matching block cannot be its representative. For an absent edge the probability of template membership is $O(1/m)$ by the stabilizer argument of N, followed independently by probability $1/m$ for the correct slot. Thus expected hits are $O(c'm)$. For small enough $\varepsilon$ the number of ways of forcing at most $\varepsilon m$ of the candidates to zero is at most $2^{\delta m/2}$. Choose $c'$ small so all hits fit that budget with probability at least one half. For fixed zeroings remove the remaining variable negative edges. Soundness follows from downward closure of the negative promise. Union over the zeroings and multiply by two, giving the claim. There are correct deterministic small programs by the first paragraph. This estimate deliberately uses the earlier adequate size threshold.

## 3. A uniform list independent of the separating circuit

**Lemma.** Given constants $a,b>0$, there is a fixed integer $k$ and a logspace-enumerable multiset of at most $n^k$ bipartite perfect matchings for every large $n$, such that every binary monotone circuit of size at most $n^a$ rejecting all Odd negatives accepts at most an $n^{-b}$ fraction.

Let $q=2^{\lfloor(\log_2 n)/2\rfloor}$, $h=q^2\in(n/4,n]$. Index the first $h$ vertices on each side by pairs in $\mathbb F_q$, keeping the remainder as fixed paired vertices with no cross edges. A polynomial representation can be obtained in log space by enumerating monic degree $\log q$ binary polynomials and testing divisibility by monic nonconstants of degree up to half. Existence follows for example from the $2^e$ roots of $X^{2^e}-X$ in a splitting field, $e=\log_2 q$. They form a field, and the union of proper subfields has size at most $\sum_{j\le e/2}2^j<2^e$ for large $e$. Trial division and arithmetic use a fixed number of logarithmic registers.

Enumerate pairs $P,Q$ of polynomials of degree below $k$ and match
$$
 (i,j)\longmapsto(i+Q(j+P(i)),j+P(i)).
$$
The two successive translations give a permutation. There are $q^{2k}=h^k$ seeds. In a specified set of $k$ compatible edges inside the first $h$ positions, the first polynomial is prescribed on $r$ distinct input rows, the second on $s$ distinct output columns. If consistent, the intermediate positions are distinct and $rs\ge k$. Interpolation gives probability $q^{-r-s}\le h^{-\sqrt k}$. Inconsistency gives probability zero. The same upper bound holds for any larger set by retaining $k$ edges.

Fix $k>(a+b+4)^2$. Use this list as positives. As negatives independently color the first $2h$ vertices with two fair colors conditioned on the first color having odd size, opening exactly same-color legal edges there. The two odd color classes force an odd component. Evaluate the padding constants in advance.

Approximate each gate by a disjunction of partial matchings of length at most $k$. Leaves are exact. OR takes a union, AND takes all unions of two terms. Deduplicate and discard nonmatchings and terms longer than $k$. The former lose no positive. Each latter term costs at most $h^{-\sqrt k}$ positive mass. The following compression ensures at most $L=(\log n)^{O_k(1)}$ terms per gate, allowing dependence on $a,b$.

Set $t=\lceil 2^k(a+b+6)\ln n\rceil$, $p=2^{(2k)^2}t$. More than $u!(p-1)^u$ distinct $u$-sets contain $p$ sets with a common pairwise intersection. Indeed, absent $p$ disjoint sets, the union of a maximal disjoint subfamily hits all sets and has at most $u(p-1)$ points. Some point is frequent enough for induction after removing it, starting from $u=0$. Apply this sunflower argument at one term length to the sets of its incident vertices. A support has at most $(2k)!$ possible terms. Pigeonhole the pattern of edges internal to the common core to retain $t$ petals with identical internal edges. Thus $L=(k+1)((2k)!)^2p^{2k}+1$ suffices, handling an empty term directly as true.

Replace the $t$ terms by their common internal edges alone. This only increases acceptance. Before conditioning on parity, fix core colors satisfying those edges. Each petal succeeds with probability at least $2^{-k}$ since its remaining matching edges each use a fresh endpoint. Different petals depend on disjoint outside vertices. The probability of an erroneous increase is at most $\exp(-t2^{-k})$, doubled at most by conditioning. Every compression strictly reduces term count. Each gate therefore requires $O(L^2)$ local operations including deletions.

Monotonicity traces any output loss on positives or gain on negatives to some local error of that direction. Union over gates, counting each once even in a DAG. The positive loss is at most $O(n^aL^2h^{-\sqrt k})<n^{-b}$ for large $n$, and negative gain at most $O(n^aL^2e^{-t2^{-k}})=o(1)$. If the final approximation contained even one partial matching of length at most $k$, it would accept at least $2^{-k}$ negative mass. One unused vertex pairs the two color parities without changing the term. This contradicts the negative estimate and exact rejection by the original circuit. The final approximation is therefore false and the positive loss bound proves the lemma.

## 4. What extending both algorithms would entail

Suppose a single total separator $F$ has polynomial-size monotone circuits, possibly nonuniform. Choose an exponent $a$ bounding them at large lengths $2m^3$ in terms of $m$. Fix $x$ negative, retaining the first slot in each graph block. By §3 at least one matching on the uniform list is rejected. Every positive $x$ is accepted with every list member. Hence
$$
 \mathrm{RELGEN}_m(x)=\bigwedge_{j\in\mathcal L_m}F(x,y_j).
$$
This is a logspace-generated conjunctive truth-table reduction for all $x$, using no access to the circuits. The fixed exponent, seed count parameter and finitely many exceptional cases can be hardwired. If $F\in\mathsf{NL}$, sequentially run the machine for each query with input bits recomputed on demand, advancing only upon acceptance. A single successful computation exists precisely when all calls have one. Space is reused and computations can be cut off at a polynomial configuration bound. The deterministic case is identical without guessing.

By the logspace many-one P-completeness in L §5 a single extension in $\mathsf{mP}\cap\mathsf{NL}$ exists exactly if $\mathsf P=\mathsf{NL}$. Replacing NL by L gives the corresponding equivalence with $\mathsf P=\mathsf L$. The converse in each case uses $F(x,y)=A(x)$. Advice versions give containment in the corresponding nonuniform space class by packing advice for the polynomially many needed lengths. The equivalence yields no unconditional class separation. It places no restriction on total functions built by a different construction. The approximation method and odd-cut distinction have antecedents in [Cavalar et al. §3](https://arxiv.org/pdf/2507.16105v2#page=5).
