# A distribution on one orbit of minimal generating relations

审查稿 · Working paper　[M · 生成关系上的线性负查询代价](../units/M.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review draft M. The underlying records are [TIME](../source/TIME.md), [ROUTING](../source/ROUTING.md), [SHARP](../source/SHARP.md), [MINIMAL](../source/MINIMAL.md), [ORBIT](../source/ORBIT.md) and [SATURATED](../source/SATURATED.md). Separate variants appear in [the companion](M_VARIANTS.md). The probability statement is one-sided. This is a paper argument awaiting review.*

## Abstract and theorem

RELGEN has $N^3$ free ordered triples. Start with 1, and close under every present triple whose first two entries are available. Accept if $N$ belongs to the least closure. Fix $0<\eta<1/4$. There are $c,\gamma>0$ and, at every sufficiently large $N$, a polynomial-time constructible relation $X_N$ with exactly $N-1$ triples. All vertices are generated, each nonsource has one production, dependencies are acyclic and every rule is necessary. Uniformly permute the internal names, keeping 1 and $N$ fixed. For every directed signed nondeterministic branching program rejecting all negative relations with $\log_2(S+2)\le N^{1/4-\eta}$,
$$
 \Pr_\sigma[\exists\text{ an accepting walk on }\sigma X_N
   \text{ testing at most } cN^3\text{ distinct zeros}]\le2^{-\gamma N}.
 \tag{M}
$$
One can count states alone after eliminating duplicate parallel labels. The same bound holds for binary De Morgan circuits of depth at most $N^{1/2-2\eta}$, counting distinct negative leaves by variable in a true proof tree. All constants may depend on $\eta$ and the distribution is independent of the program. For any correct polynomial-size programs this would force worst cost $\Theta(N^3)$ even on minimal positives. The existence of such programs for the full problem is not established. The distribution is uniform on one orbit, with no assertion of uniformity over all prime implicants or of optimality of its tail.

The proof first obtains an exponential one-sided coverage bound on a directed system of tables. A random layout conceals the unused rules. A second-moment argument conditions the samples to have one common shape, without conditioning the tables in the coverage lemma.

## 1. A polynomial-time family of directed graphs for the time coordinate

Fix a small rational $0<\xi<1/2$ to be specified at the end. For $n=2^\ell$ construct a DAG with $s=\Theta(n\ell)$ vertices and $O(s)$ edges such that removing any $\kappa s$ vertices still leaves a path of at least $n^{1-\xi}$ vertices, for some constant $\kappa>0$.

First use a doubly stochastic matrix on every square order $R=l^2$ whose zero-sum norm is at most any specified fixed $\lambda>0$. Use the eight neighbors given by the maps $(x,y)\mapsto(x+2y+i,y),(x,y)\mapsto(x,y+2x+i)$ for $i=0,1$ and their inverses on $\mathbb Z_l^2$. The second eigenvalue bound $5\sqrt2$ of [Hoory, Linial and Wigderson, Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69) gives the desired norm by taking a fixed power of the lazy walk. Positive support has constant degree. Between subsets $U,V$ the total transition mass differs from $|U||V|/R$ by at most $\lambda\sqrt{|U||V|}$ by centering their indicators.

On $n$ ordered vertices take all aligned dyadic splits into two halves of $h$ vertices. In each split place support edges from the first half to the second, using the first $h$ positions in copies of order $\lceil\sqrt h\rceil^2\le4h$. If $\lambda<\alpha/8$, two sets each of size at least $\alpha h$ have mass at least $\alpha^2 h/8=a h$, hence at least that many edges. In- and outdegree are each at most $D\ell$ for a fixed integer $D$.

Remove at most $\delta n\ell$ edges. Label each vertex by its longest surviving path length ending there, counting vertices. Heights increase strictly on surviving edges. Call a split bad if at least $ah$ of its edges were lost. For a uniform vertex $V$ the expected number of bad splits on its descent is at most $2\delta\ell/a$, since each edge is charged to a unique split. At a good split the least of the largest $\lceil\alpha h\rceil$ heights on the left is strictly below the greatest of the smallest $\lceil\alpha h\rceil$ on the right. Otherwise all intervening edges were removed. Predict left at or below the former threshold and right above it. The error is below $\alpha$ even with ties. Given the prefix specifying this split and the height of $V$, the next bit has entropy at most $h_2(\alpha)$ since its error flag suffices, where $h_2$ is binary entropy. Bad splits cost at most one. If $d$ is maximum height, the chain rule gives
$$
 \log d\ge H(\mathrm{height}(V))
 =\ell-H(V\mid\mathrm{height}(V))
 \ge\ell(1-h_2(\alpha)-2\delta/a).
$$
Choose $\alpha$ and then $\delta$ small enough that this is at least $(1-\xi)\ell$.

To convert vertex losses to edge losses, use [Blocki and Cinkoske, ITCS 2021, Construction 15 and Theorem 16, p.64:8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.64/LIPIcs.ITCS.2021.64.pdf#page=8). There are DAGs of $O(k)$ vertices and edges with $k$ inputs and $k$ outputs where deleting $j\le c k$ vertices leaves subsets of at least $k-j$ inputs and as many outputs with all-to-all reachability. Disjoint paths are unnecessary. Private terminal extensions, if needed, lose at most one more terminal per deletion on such extensions. We use only existence. For $k=\lceil\sqrt{D\ell}\rceil$ enumerate successively for integers $A\ge1$ the labeled DAGs with at most $Ak$ total vertices plus edges, testing all sets of $j\le k/A$ deletions and terminal subsets by ordinary reachability. Existence bounds the first successful $A$ uniformly. This costs $2^{O(k\log(k+2))}=\mathrm{poly}(n)$ and uses no numerical estimate of the existence constant.

Arrange three layers of $k$ copies. Connect output $j$ of block $i$ to input $i$ of block $j$ at each interface. The resulting $k^2$-port device has linear size in the port count. For any fixed $\sigma>0$, deleting at most $\rho k^2$ vertices for sufficiently small fixed $\rho$ leaves at least $(1-\sigma)k^2$ terminals on either side with all-to-all reachability. Indeed mark a block bad above $\theta k$ deletions for fixed small $\theta<c$ within the tested tolerance. There are at most $(\rho/\theta)k$ bad blocks. In each other block fix good terminal subsets, losing at most $\theta k$ terminals per side. At most $e k^2$ bridges per interface are unusable for $e=2(\rho/\theta+\theta)$. Discard first or last blocks losing at least $k/4$ respective bridges, at most $4ek$ on each side. Each surviving pair has a common usable middle block. Loss is at most $(4e+\theta)k^2$ terminals per side, small by choosing $\theta$ then $\rho$.

Replace every dyadic vertex by one such device, assigning external edges distinct ports. If $x$ vertices are deleted, discard every edge incident to blocks losing over $\rho k^2$ vertices and every other edge using an unavailable terminal. At most $2x/\rho+2\sigma k^2n$ edges are lost. Since $k^2\le4D\ell$, choose $8D\sigma<\delta/2$, then $\kappa$ small for $x\le\kappa s$. The long coarse path therefore lifts through distinct devices. This proves the claimed time graph.

## 2. Routing when a random subset survives

Take $K=4^7$, $\tau=1/(2K)$, and a matrix $P$ from §1 with norm bound $\lambda<\tau^2/10^4$. Put $R=\lceil n^{(1-\xi)/2}\rceil^2$. Each time has seven layers of size $R$, numbered 0 through 6. For each time edge $i\to j$ and $a=1,\ldots,6$ connect
$$
 (i,0)\to(j,a),\quad(i,a)\to(j,a),\quad(i,a)\to(j,0)
$$
by the support of $P$. This DAG has $m=7Rs=\Theta(n^{2-\xi}\log n)$ vertices and $O(m)$ edges. Retain each vertex independently with probability $1/K$. A time fails if a layer retains fewer than $\tau R$. Its failure probability is at most $7e^{-R/(8K)}$. Failures at different times are independent. The probability of more than $\kappa s$ failures is at most $2^s(7e^{-R/(8K)})^{\kappa s}=2^{-\Omega(m)}$.

On the surviving long path take a main layer 0 every $L=\lceil C_L\log(R+2)\rceil$ steps. In the intervening times use only the six direction layers on their respective tracks. Use only these prescribed adjacencies when cleaning. Thus each layer has at most twelve neighbors. Iteratively remove vertices with transition mass less than $\tau/4$ to some remaining neighboring layer, transposing in reverse. At the first attempted drop below $\tau R/2$, the adjacent surviving sets still have size at least $\tau R/2$. Deletions charged to any one such set have mass below $\tau/4$ per deleted vertex into its current subset, so mixing bounds their number by $16\lambda^2R/\tau^2$. Twelve times this is below $\tau R/2$, a contradiction.

For adjacent remaining sets $U,V$ of sizes $u,v$, there is a coupling $M$ of their uniform laws supported on surviving edges with $M_{ij}\ge P_{ij}/(2R)$ there. Reserve these lower bounds first. Residual demands on either side are between $1/(2R)$ and $2/(\tau R)$ with equal totals. Put $\rho_0=\tau^2/512$. For $0<|X|\le\rho_0R$ inside one side, at least $(4/\tau)|X|$ neighbors remain on the other. Otherwise average mass into the neighborhood is bounded by $4\rho_0/\tau+\lambda\sqrt{4/\tau}<\tau/4$. This proves the small-set flow inequalities on both sides. A larger set misses fewer than $\rho_0R$ vertices on the opposite side by mixing. The reverse small-set inequality applied to this missed set and equality of totals imply its flow inequality as well. Max-flow/min-cut now gives the coupling.

For centered unit-variance $f,g$ on these uniform laws extend by zero. Then
$$
 \mathbb E_M(f-g)^2\ge
 \frac{(\tau/4)(u+v)-2\lambda\sqrt{uv}}{2R}
 \ge(\tau/4-\lambda)\tau/2.
$$
Replacing $g$ by $-g$ bounds absolute correlation by a fixed $\theta<1$. The associated conditional expectation has centered norm at most $\theta$. Compose the kernels along a track, preserving uniform measures. By centered point indicators the endpoint joint law differs from $1/(uv)$ by at most $\theta^L/\sqrt{uv}$ with $u,v$ now the endpoint sizes. Choose $C_L$ so $\theta^L\le1/(2R)$. The joint law then dominates half the independent uniform endpoint law pointwise.

Use the $w+1$-layer odd torus DAG in [L §6](L_PROJECT.md), where $w$ is the largest odd cube at most $(\tau/2048)n^{1-\xi}/L$. Consecutive layers are linked by six directional matchings, after restriction to ancestors of the sink. The long time path has room for $1+wL$ times for large $n$. Choose independent uniform surviving locations on main layers for all logical vertices. Give each edge a private independent seed for a track path sampled conditionally on those endpoints. Its unconditional path law is dominated by twice the original chain, hence any intermediate vertex has marginal probability at most $4/(\tau R)$.

Avoid collisions of two main vertices in a layer and intersections of two paths on a common track in a common segment. In the second event the endpoints are disjoint by the matching property, so the paths are independent. Each bad event has probability at most $4L/(\tau R)$ and uses at most four endpoint choices and two edge seeds. An endpoint participates in at most $13(w-1)$ events, a seed in at most $w-1$, giving dependency degree at most $54w$. We have $e\,4L(54w+1)/(\tau R)\le1$. The symmetric local lemma gives positive avoidance probability. Indeed, with $x=1/(54w+1)$ each probability is at most $x(1-x)^{54w}$. Condition on avoiding nonneighbors first, then bound the inverse conditional probability of avoiding the remaining neighbors by $(1-x)^{-54w}$ by induction on the size of the conditioning list. This bounds each conditional bad probability by $x$. Distinct tracks have disjoint intermediate layers. Thus outside an event of probability $2^{-\Omega(m)}$ the retained DAG contains an internally disjoint directed subdivision of this logical graph with $w=\Theta(n^{1-\xi}/\log n)$. Finding a routing is unnecessary for generating the DAG.

## 3. Directed tables with one-sided depth hardness

Give each vertex a unary table $A_v$ on $[K]$ and each edge a binary table $B_{uv}$. Define
$$
 D_v(b)=A_v(b)\wedge\bigwedge_{u\to v}\bigvee_a(D_u(a)\wedge B_{uv}(a,b)),\qquad
 F=\bigwedge_v\bigvee_b D_v(b).
$$
This has $\Theta(m)$ bits and $O(m)$ binary gates, since $K$ is fixed and there are $O(m)$ edges. Independently choose uniform labels $t_v$ and open just the corresponding entry of each table. These are minimal positives. Removing the only unary entry empties that domain and removing the only binary entry destroys required support.

**Coverage lemma.** There are $c_*,\delta>0$ such that every sound monotone binary circuit of depth at most $c_*w$ accepts at most a $2^{-\delta m}$ fraction of these labelings. No size bound is needed.

For a label family $\mathcal F$, the chance that retention with probability $1/K$ produces a set on which $\mathcal F$ realizes all words is at least $|\mathcal F|/K^m$. The section induction in [N §2](N_ODD.md) proves this by union and intersection of last-coordinate sections. If acceptance exceeds the failure bound of §2, a shattered set contains the desired subdivision. Set all tables except those of the subdivision and its required edges entirely open. A satisfying labeling on the subdivision can be extended to a word of the accepted family by first filling the rest of the shattered set. Its singleton input is contained in the new input, which is thus accepted. If a necessary directed support fails, the input remains rejected. No equivalence between local support and global satisfiability is used.

To see the contradiction, use the four-letter pebbling search problem from [L §6](L_PROJECT.md), with communication lower bound $\Omega(w)$ from [Göös and Pitassi, Theorem 1, Lemmas 9 and 16 and §4.2](https://www.cs.toronto.edu/~toni/Papers/block-sensitivity.pdf). Each $K$-letter symbol carries six parent letters and one output letter from $\mathbb Z_4$. Along a subdivided edge require equality of successive outputs except at the last step, where the arriving output is equated to the designated parent coordinate. A direct edge uses just the last condition. No other restrictions are put on intermediate vertices.

Alice opens a single unary tuple per logical vertex with her actual letters, padding unused coordinates. This has a satisfying labeling. Bob opens all tuples obeying the local implication under the Boolean interpretation $[(a+\beta_v)\bmod4\in\{2,3\}]$ using his corresponding vertex or parent letter $\beta$. At the sink also require false output. Every supported source output must be true. Inductively the paths transmit true parent outputs, so every supported logical output must be true. The sink has none. Extra edges cannot remove a necessary support requirement. Descending the circuit from Alice-true and Bob-false values, Alice chooses at OR and Bob at AND with one bit per level. Any difference leaf is a logical unary entry revealing a violated clause, with at most one more bit from Bob at the sink. This contradicts the communication bound for sufficiently small $c_*$. The coverage lemma follows.

## 4. Turning words into physical rules

Here and below a slot is a distinct physical vertex for a particular letter or ordered pair of letters at a specified role. Disjoint roles use disjoint vertices. The candidate triples of a layout are fixed before choosing the word. A sample activates precisely the triples indexed by the actual letters, in addition to the designated fixed triples.

* For $v,b$ create two data leaves $A_v(b),T_v(b)$, and for $e:u\to v$ and $a,b$ create $s_e(a,b)$. Their productions use a pair of supply vertices as specified below. Each edge provides support for $b$ via $(z_{u,e}(a),s_e(a,b),p_e(b))$.
* Combine $A_v(b)$ and its incoming supports $p_e(b)$ by a fixed binary conjunction tree to give $z_v(b)$, using the single input itself if appropriate. The unlettered check $r_v$ is produced by $(z_v(b),T_v(b),r_v)$. Supply $z_{v,e}(b)$ to each outgoing edge by a binary copy tree, using the original if there is only one outgoing edge. Each logical copy arc has its own fixed partner $c_\ell$ produced from $(1,1)$ and its physical rule is $(x(b),c_\ell,y(b))$. Two distinct moving slots are important here. Each conjunction has two distinct inputs.
* Every slot occurs in only a bounded number of candidate rules, as does every check or copy partner among variable rules. The trees have size linear in their numbers of leaves. The total number $D$ of candidate slots and number $A$ of active slots are both $\Theta(m)$, independent of the actual letters. There are $a=2m+|E|$ active data leaves. Use two disjoint supply pools of size $n_0=C a$ each with fixed source rules $(1,1,z)$. Give every candidate data leaf an independent uniform pool pair as its antecedents.
* Add $n_0-a$ extra leaves with private results. Each has $k$ independent uniform candidate **pairs**, one chosen by a uniform index. There are no cross combinations. Repeated triples represent one physical bit. Finish with a fixed binary tree conjoining all $r_v$, all copy partners and all extra leaves to produce $h$. The pools are used through the leaves. Choices of $C\ge4$ and $k$ will be fixed in §6.

For arbitrary logical tables, substitute $A_v(b)$ for the two data leaf bits of that type and all unary-indexed copy, conjunction and check rules. Substitute $B_e(a,b)$ for the corresponding edge leaf and support rule. Open all extra-leaf candidates. If $h$ is derived then each $r_v$ is derived, and induction on the DAG shows that derivable $z_v(b)$ entails $D_v(b)$. Thus $F=1$. The substitution has no additional circuit depth. With singleton tables we obtain precisely the active logical part and all extra-leaf options. Every active logical vertex is needed by $h$, since every copy leaf supplies a real edge.

## 5. Filling every unused position

Put $r=D+m$ and $L_0=A+r$, with $L_0/r\le2$. Randomly place all $D$ candidate slots and $L_0-D$ distinct dummy names by a uniform bijection in an anonymous set $V$ of size $L_0$. Let $U$ be the $r$ positions left after the $A$ active slots are placed. Introduce three disjoint pools $P',Q',B'$ of $r$ vertices each produced by fixed $(h,h,x)$ rules.

At every position of $V$ draw $k'$ independent uniform pairs in $P'\times Q'$ as possible productions. Choose one uniform index per position but open the selected rule **only** in $U$. For each of $r$ new ordered check vertices draw $k'$ independent pairs in $V\times B'$, choosing and opening one by index. Use a fixed binary tree to conjoin $h$ and all new checks. Fill any spare budget with serial copies $(x,x,y)$ ending at $N$. Relabel all physical vertices uniformly, fixing source and final target. All choices are independent before imposing the following events. Let $\Lambda$ denote the layout, including the two permutations and every candidate draw, excluding the word and the option indices.

1. $W_0$ requires the $a$ active data pairs together with the $n_0-a$ selected extra pairs to traverse both old pools once each.
2. $W_1$ requires the selected late pairs on $U$ to traverse each of $P',Q'$ once.
3. $W_2$ requires the selected check pairs to traverse $U,B'$ once.

Under $W=W_0\cap W_1\cap W_2$ the logical part derives $h$ first. All subsequent pools, positions and checks then become available. Each nonsource has one actual production. Every old supply is used by a required leaf and every late supply, check and residual position is on a chain to the target. Thus deletion of any actual triple blocks the target. The abstract shape is fixed. Each active slot corresponds to the same role at the standard word. Each old supply corresponds to the leaf that uses it. Each new check has its own residual position and private supplies leading back to $h$. The unknown role name of a residual position has no effect. These identifications extend to a directed ordered isomorphism. The last independent permutation therefore gives exactly the uniform orbit of a single relation. To construct a representative, take standard labels, standard positions and bijective supplies in order. There is no rejection sampling on $W$.

With $\Lambda$ fixed let $X^+(\Lambda,t)$ enlarge the actual relation by opening all extra, late and new check candidates, keeping the actual old logical part. This contains the actual input for any index choices. It is used **only after monotone conversion**. Under the table substitution of §4 and these additional openings the final target still requires $h$. Before the first derivation of $h$ none of $P',Q',B'$ can have been derived. No late production can help derive $h$ for the first time, even if the union of candidates contains cycles. Thus derivability still implies $F=1$.

For every layout-dependent sound monotone program at the required size, or monotone circuit at the required depth, §3 now gives under the **unconditioned** word law
$$
 \Pr_t[\text{accept }X^+(\Lambda,t)]\le2^{-\delta m}. \tag{1}
$$
The program goes through Boolean matrix squaring as in [L §3](L_PROJECT.md). With parallel labels deduplicated its depth bound is $O(\log^2(S+2)+\log N)$. The parameter check is in §8. No choice of option index may enter the event in (1).

## 6. The cost of the three conditioning events

Fix the anonymous bijection, word and physical permutation. For each group $i$ let $D_i$ be the probability of $W_i$ over indices at the given layout and word, divided by its unconditioned probability $p_i$ over both draws and indices. Those probabilities are
$$
 p_0=(n_0!/n_0^{n_0})^2,\qquad
 p_1=(r!/r^r)^2,\qquad
 p_2=(r!/L_0^r)(r!/r^r).
$$
They are constant with respect to the fixed data. The three candidate sources and their indices are independent conditionally on those data. The density of $(\Lambda,t)$ given $W$ is $D_0D_1D_2$.

Take two independent copies of the index choices on the same candidates. In group 0 they share $c=a+X$ random pairs, where $X\sim\mathrm{Bin}(n_0-a,1/k)$. Accidental equality of distinct draws is not sharing. Given a successful first permutation, the other must complete it with $n_0-c$ fresh values on each side. Dividing by the unconditioned probability gives
$$
 \mathbb E D_0^2=\mathbb E\left(\frac{n_0^c}{(n_0)_c}\right)^2 ,
$$
where the subscript denotes a falling factorial. For any $s$ write $g_s(c)=\ln(s^c/(s)_c)$. An increasing-integrand left sum gives
$$g_s(c)\le\int_0^c-\ln(1-x/s)\,dx\le c,$$
including $c=s$ by the improper integral. When $c\le s/2$ the bound is also at most $c^2/s$. On $X\le a$ use $2g_{n_0}(c)\le8a^2/n_0$. On $X>a$ use $2g_{n_0}(c)\le4X$ and
$$
 \mathbb E[e^{4X}1_{X>a}]\le e^{-a}\mathbb E e^{5X}
 \le\exp(-a+(n_0-a)(e^5-1)/k).
$$
Choose $C$ with $8a/C\le\delta m\ln 2/8$ using the fixed upper bound on $a/m$, then $k\ge2C(e^5-1)$. For large $m$ the second moment is at most $2^{\delta m/4}$.

The shared count for each other group is $c\sim\mathrm{Bin}(r,1/k')$. The same ratio in group 1 is $(r^c/(r)_c)^2$ and in group 2 it is $(L_0/r)^c(r^c/(r)_c)^2$, since the first coordinates must fill a specified subset of size $r$ in $L_0$ positions. Both ratios are at most $e^{3c}$. Each expectation is at most $\exp(r(e^3-1)/k')$. Choose fixed $k'$ so their product is at most $2^{\delta m/4}$. The estimates are uniform in the fixed data and conditional independence gives
$$\mathbb E(D_0D_1D_2)^2\le2^{\delta m/2}.$$
By Cauchy–Schwarz, every event depending only on layout and word of original probability at most $2^{-\delta m}$ has conditional probability at most $2^{-\delta m/4}$. In particular this applies to (1).

## 7. Revealing the input first

Work conditionally on $W$. Reveal the word, indices, fixed physical roles, physical names of $V$, active slot locations and all selected **open** wiring. This determines the actual input. Choose a cheap walk if it exists by a fixed rule based on that input and the program. Inactive slot names and dummy names remain a uniform bijection onto $U$. The conditions do not use the private names within $U$. The unselected pairs remain independent uniform draws. In particular do **not** reveal the value of the indexed late candidate of an active position. No condition has used its value.

Assume $m=\Theta(N)$ as established below. For any specified actual zero, the probability that it is a variable candidate is $O(N^{-2})$ under this revelation.

* Each inactive data leaf requires a hidden target and two independently drawn supplies, hence costs $O(N^{-3})$ in probability per candidate over $O(m)$ leaves. Each old extra leaf has at most $k-1$ unselected pairs at its known target.
* In a nonleaf old logical candidate differing from its actual version at least two distinct endpoints are hidden. Changing the parent letter changes both the copy and edge leaf. Changing the child letter changes both the edge leaf and support output. Copy, conjunction and check rules have the same two-slot property. If all three are hidden sum $O(N^{-3})$ over $O(m)$ candidates. If two are hidden the specified third endpoint occurs in only boundedly many candidates of this type.
* The result of a late or check candidate fixes its position or check. The at most $k'$ unexposed options hit a specified pair with probability at most $k'/r^2$ or $k'/(L_0 r)$ in total. A selected open pair cannot be a true zero.

Duplicate triples are charged once. With at most $C_*m$ distinct variable bits, take $z=\lfloor\varepsilon m\rfloor$ small enough that $\sum_{j\le z}\binom{\lceil C_*m\rceil}j\le2^{\delta m/8}$, by binary entropy. At cost at most $cN^3$, the expected number of distinct candidate hits is at most $(z+1)/2$ for sufficiently small fixed $c$. With probability at least one half there are at most $z$ hits.

For each fixed layout order the variable triples and enumerate index subsets of size at most $z$. Force their bits to zero, remove remaining variable negative edges and evaluate all constants. If the monotone result accepts, the old program accepts the smaller input with the chosen coordinates zeroed. This proves soundness on the template. The branch that zeros the hits preserves the chosen walk. If it accepts the actual sample, it also accepts $X^+$. For each preassigned index subset this last event depends only on $\Lambda,t$. By §§5–6, a union bound and the one-half survival probability give
$$ 2\cdot 2^{\delta m/8}2^{-\delta m/4}=2^{-\Omega(N)}.$$
For circuits replace a remaining negative literal by false and evaluate forced bits. The selected proof tree survives under exactly the same condition.

## 8. Scale and scope

All role and rule budgets before padding are bounded above by fixed multiples of $m$ and vertices are bounded below by a positive multiple. Choose the last feasible dyadic $n$ before the first budget failure, counting roles directly. The two-sided bounds on $m$ and bounded change of scale under doubling give $m=\Theta(N)$. Only fixed rational powers, port searches and the host graph need to be generated. The proof-only paths and conditionings need not be computed. The chosen constants are existential fixed integers, so this is an asymptotic construction, without practical numerical thresholds.

Since
$$
 \lim\frac{\log\sqrt{w}}{\log N}=\frac{1-\xi}{2(2-\xi)},
$$
choose a fixed rational $\xi$ making this strictly larger than $1/4-\eta$. The repeated-squaring depth and the direct circuit depth both fit §3 for large $N$. Sampling by a uniform permutation is exact in expected polynomial time from fair bits. Capping elementary rejection samplers after $N^2$ trials changes total variation by at most $\mathrm{poly}(N)2^{-N^2}$, negligible here.

All triples of an actual sample lie in its full closure. There are no escapes from that closure. Thus (M) cannot be read as a cost lower bound on escape rules on these same inputs. A single fixed labeled representative can have a short positive-only shortcut. The quantifiers refer to each program before drawing the permutation.
