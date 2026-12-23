# Surface evaluation, polarity layers and a common-source search

审查稿 · Working paper　[T · 曲面上的并行单调求值](../units/T.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review draft T, companion to [Sf1–Sf6](../source/SURFACE.md) and [the planar parity test](../source/PUNCTURES.md). The [earlier applications](../source/SURFACE_APPLICATIONS.md) include two finite failure cases. Throughout, genus $h$ denotes Euler genus unless a number of handles is specified.*

## 1. A separate orientation reduction

[Datta and Gupta, ECCC TR22-147 rev.3, Theorem 1 and §4](https://eccc.weizmann.ac.il/report/2022/147/revision/3/download/#page=3) give LogDCFL for constant orientable genus and constantly many input faces and NC when both are polylogarithmic. The nonorientable case is asked about on [p.14](https://eccc.weizmann.ac.il/report/2022/147/revision/3/download/#page=14). The following reduction uses actual circuit inputs at sources and a supplied embedding. It is separate from the interval argument. It does not count arbitrary local data occurrences as lying on one face.

For a connected single-sink monotone circuit described by a signed rotation system, make two copies of every vertex, one with reversed cyclic order. Untwisted edges connect like sheets and twisted edges connect opposite sheets. Set all new signs untwisted. Keep logical directions, gate types and port roles. Each input occurs with its original value in both sheets. This is the orientation cover of a ribbon neighborhood. Every boundary circle has an annular collar and admits two independent lifts. The numbers of vertices, edges and capped faces double. For a nonorientable original the cover is connected, since separate sheets would give a consistent local orientation. Its orientable handle count is $h-1$ by Euler characteristic. At most $2k$ faces cover the inputs when $k$ originally suffice. Both copies of every gate compute its original value by induction.

Combine the sinks by a single OR. Choose corners at them, connect by an untwisted band and insert the new gate on it, both logical edges directed inward. A common face splits in two, requiring at most one additional input face. Distinct faces merge at cost at most one handle. Thus the final orientable handle count is at most $h$ and the input-face count at most $2k+1$. For an orientable original the two connected sheets can also be joined, with handle counts summing to $h$. A singleton can be evaluated directly. This version needs no orientability test.

Numbering copies and updating ports are local operations. Face walks follow band sides in log space. For fixed parameters one may enumerate a covering list, and a supplied list can be lifted and updated by identifying affected boundary walks. The cited theorem yields LogDCFL at constant parameters, NC at polylogarithmic parameters with the stated data. Sf6 independently handles the NC conclusion without a face count for a supplied map. No unrestricted-face LogDCFL claim follows.

## 2. When a bounded embedding is promised but absent

Let $G$ be connected and $U$ its marked source vertices. Add one new vertex adjacent to every member of $U$, obtaining $G^+$. If $G$ admits an embedding of Euler genus $h$ with $k\ge1$ input faces, $G^+$ admits one of Euler genus at most $h+2(k-1)$. Place a star on each covering face, assigning each marked vertex once and using a single corner when a vertex repeats. Join centers by at most $k-1$ handles using small free sectors at their ends and contract a tree of these connections.

Conversely from any embedding of $G^+$ of Euler genus $H$, delete the star and cap the ribbon neighborhood of $G$. Outside that neighborhood the star center and its shortened arms lie in one complementary component. Each marked vertex is incident to a boundary circle touching it. For $p$ complementary components and $b$ circles, cutting and capping gives $2(b-p)\le H$ by the formula of Sf4 with one connected graph piece. Each other component uses at least one circle, so at most $1+\lfloor H/2\rfloor$ circles of the distinguished component suffice and the capped genus does not increase.

Use the bounded Euler genus embedding algorithm of [Elberfeld and Kawarabayashi, STOC 2014](https://doi.org/10.1145/2591796.2591865), also used in [FSTTCS 2025, §4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol360-fsttcs2025/html/LIPIcs.FSTTCS.2025.23/LIPIcs.FSTTCS.2025.23.html). The required interface outputs a readable bounded-genus map in log space at a **fixed** bound. Parallel edges may be subdivided or reinserted locally. Applying this to $G^+$ and then §1 gives LogDCFL for the promise of an embedding with both parameters bounded by fixed constants. For fixed genus alone one can use Sf6 with an embedding of $G$. The cited embedding search is not a polylogarithmic-genus algorithm.

Deletion need not give a single common face. In the example of the source record, three sources each point to $x,y$, with an edge $xy$ and three added star edges. Number edges in that order, half-edges $2i,2i+1$ starting at each source on star edges. Cyclic lists
$$
 (14,0,2),(16,4,6),(8,18,10),(1,5,9,12),(3,13,11,7),(15,17,19)
$$
with no twists have six vertices, ten edges and four faces. After star deletion there are five vertices, seven edges and four faces, with no face common to the three sources. The two-face bound can be attained.

## 3. Preserving proof costs under bounded internal negation depth

For a single-output AND/OR/NOT DAG allow literal inputs anywhere. Write $d$ for the maximum number of internal negations along a directed path, $m$ for description size. Use independent input bits $p_i,n_i$ for the two polarities. Duplicate gates recursively in the two polarities, dualizing AND and OR on the negative track and exchanging tracks at NOT. Only substitution $p=x,n=\neg x$ forces complementarity.

The resulting pair of functions has polynomial-size binary monotone circuits of depth $O((1+h+d)\log^4(m+2))$. Partition by maximum internal negation count up to each gate. Each NOT takes its input from a strictly earlier part. Within one part apply Sf1 separately in each polarity and component, treating earlier values as local parameters. The two tracks need not be drawn together. By disjoint neighborhoods in Sf4 the sum of the capped genera of the parts' components is at most $h$ for one copy. There are at most $d+1$ successive parts and two polarities run in parallel. Summing their depth bounds proves the claim.

For any assignment and allowed set of literals enable precisely the true allowed literals on the independent tracks. On a monotone circuit a true output on these restricted bits is equivalent to a proof tree using only enabled input leaves, by gate induction. Equality of the two constructions on **all independent inputs** preserves this property for every allowed set, hence preserves minimum distinct negative cost. Even if choices at a shared OR must agree, choose the same true child at that gate on the restricted input.

On the orbit of [M](M_RELGEN.md), for any fixed $0<\epsilon<1/2$, fixed polynomial size budget and $1+h+d\le N^{1/2-\epsilon}$, the probability of a proof of cost at most $cN^3$ is at most $2^{-\Omega(N)}$ for circuits rejecting all RELGEN negatives. Take $\eta=\epsilon/4$ in M, absorbing polylogarithmic overhead by the exponent margin. In the fully monotone case [L §6](L_PROJECT.md) alone gives $(1+h)\log^4(m+2)=\Omega(\sqrt N)$ by a packed table circuit at scale $\Theta(\sqrt N)$. Each drawing crossing can be eliminated by a handle. These restrictions concern the structural wires of the implementation, independently of the graph encoded by its input.

## 4. A communication application

On a fixed binary DAG two parties have vertex sets $A,B$ both containing a target $t$. Find $w\in A\cap B$ with no predecessor in that intersection. Remove nonancestors of $t$ and duplicate a sole parent when necessary. At a source the local bit is $[w\in A]$ on Alice's input and $[w\notin B]$ on Bob's. For each other $w$ with parents $l,r$ use four independent local bits $T_{w,\sigma}$, $\sigma\in\{A,B\}^2$. On Alice's input such a bit is one exactly when $w\in A$ and all parents labeled A are outside $A$. On Bob's it is zero exactly when $w\in B$ and all parents labeled B are outside $B$. Define
$$
 W_w=(T_{w,AA}\lor(T_{w,AB}\land W_r))
 \lor(W_l\land(T_{w,BA}\lor(T_{w,BB}\land W_r))).
$$
On Alice's side if $w\in A$ choose the term labeling absent parents A and present parents B. It is true by induction. On Bob's side if $w\in B$, each term either uses a parent in $B$ as a factor or has all its B-labeled parents outside $B$ and a false local bit. Thus the root has opposite values. Apply Sf1 to the bounded local functions, or Sf3a in an ordered noncrossing layered layout. Descend the monotone circuit with one bit per gate from Alice at OR or Bob at AND. A difference bit specifies the required vertex. The cost is $O((1+h)\log^4(m+2))$, or $O(\log^3(m+2))$ for the ordered layout. Each party computes its local bits privately.

Consequently these low-genus structures cannot furnish a superpolylogarithmic deterministic lower bound for this particular search at polylogarithmic genus. Polynomial OR blocks add logarithmic depth only. The statement cannot be transferred to interacting channels whose expanded structural graph has high genus. The separate annular example in [Pu4](../source/PUNCTURES.md) prevents using the single-component word criterion as a solution of the entire marked planar parity problem.
