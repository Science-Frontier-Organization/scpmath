# A local pebbling lemma using private binary trees

审查稿 · Working paper　[A · 语义增量生成程序的状态规模](../units/A.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. This is a second proof of the combinatorial input to the optimal semantic-incremental lower bound. Its five links have bounded indegree before binary compilation. It does not use a black-white pebbling theorem, vertex-disjoint paths or a relay projection. The earlier [K](LOCAL_PEBBLING.md) and [Q](OPTIMAL.md) remain available for comparison.

## Pp1. Network and implementation

Take $H=2^j$. A complete recursive binary decomposition has weights H at its root, h at the two children of a node of weight $2h$, and 1 at the leaves. A node D of weight w has two disjoint lists of $256w$ distinct ports $I_D,O_D$. At an internal node of weight $2h$ with children A and B in that order impose the following directed links.

$$
 I_D\to I_A,\quad I_D\to I_B,\quad I_D\to O_D,\quad
 O_A\to I_B,\quad O_B\to O_D.
$$

In each link a target has at most 8320 incoming slots from that link. Any $8h$ targets together have edges from all but fewer than $8h$ sources. Indeed pad both lists to $512h=64(8h)$ and independently sample $64\cdot130$ source slots at each target. The probability that two particular $8h$-subsets miss each other is at most $(63/64)^{64\cdot130\cdot8h}\le 2^{-130\cdot8h}$. There are at most $2^{128\cdot8h}$ ordered subset pairs. Use a successful slot matrix and discard dummy targets and dummy sources. Missing real sources and targets would also be missing in the full matrix. One may supplement by one edge to every target from the first source of its link. One successful matrix per scale suffices for all five links. The matrix can be chosen before the vertex names, the program and the input. This existence argument supplies no efficient deterministic search procedure. At each leaf every output receives every input. The order of evaluation is $I_D$, the A network, the B network, $O_D$. This order checks all five links. There is no directed cycle.

Each target receives all incoming occurrences in its own private binary tree. All points on each source-to-target path after the source belong to this target alone. Put these private trees, including their target ports, in the block of that target's node. Ports in $I_D$ count in D even if their incoming slots are chosen by the parent. The root inputs are initial gates in the root block. A block of weight w has at most $Cw$ vertices for a fixed C. To implement a single-valued GEN table, use a fresh constant per incoming occurrence. Compute its private copy at cell (source,constant), and combine these copies in a binary tree at distinct pairs of private child names, identifying the final result with the target. One occurrence can itself be the target. Give each root input one fresh cell (1,constant). Finish with a binary tree over **all** the ports, using fresh occurrence copies as well. Its root is the designated target. This last tree and the constants are outside the charged blocks. Every result name other than 1 has a unique producing cell. The constants start at (1,1) and continue at (previous constant,1). Thus the cell types cannot collide. Every constant is used and all named vertices are required. Give all remaining cells answer 1. Charged cells here mean **result names**, not table locations.

For example, each port has at most $2(8320+1)$ slots or 256 leaf prerequisites. A tree of d private occurrence copies and $d-1$ internal nodes costs $2d-1$ names. Hence $C=512\cdot 33284$ suffices. There are $2H-1$ blocks and $\sum_D w_D=H(\log_2 H+1)$. The full count of names is $\Theta(H\log(2H))$. The constants and final tree have linear overhead in the total port and slot count.

## Pp2. Cost and transmission

Let $P_i$ be the set of occupied vertices at integer time i. Write $T_X[a,b]$ for the number of distinct ports in list X occupied at some point of $[a,b]$. The sole temporal assumption for a directed edge $x\to y$ is

$$
 y\text{ touched in }[a,b],\quad y\notin P_a\cup P_b
 \quad\Longrightarrow\quad x\text{ touched in }[a,b].
$$

Black placements verified by predecessors satisfy this using first appearance. In ordinary black-white play, if the first appearance is white, its removal must be verified. Rules on all vertices exist in the ambient graph, although the proof below only needs this assumption on private tree edges. Multiple changes in occupancy at once are allowed if the assumption holds.

For a subtree D define
$$
 p_D(i)=\sum_{U\text{ in D}}\big(|P_i\cap C_U|-\lfloor w_U/32\rfloor\big)_+.
$$
In particular $p_D\ge p_A+p_B$. A target touched in $[a,b]$ whose private group is empty at both endpoints forces every incoming source port to be touched there, by the edge condition backwards down the private tree. If $p_D$ is at most $6h$ at both endpoints, every link of D has at most $2(6h+2h/32)\le13h$ obstructed targets. The target groups in that link are pairwise disjoint within a single charged block. Therefore at least $40h$ touched targets force at least $504h$ touched inputs of D for each of the first three links, and at least $248h$ touched source ports for each of the other two. Endpoint occupancy of the original source port is allowed. This feature is why the group on an incoming wire must be charged to its target.

## Pp3. Interval theorem

In a subtree D of weight w, assume an interval $[a,b]$ with endpoint costs $p_D(a),p_D(b)\le3w$ and $T_{O_D}[a,b]\ge80w$. There is a closed subinterval on which $p_D$ is always at least w and where at least $180w$ input ports of D are touched.

**Leaf.** At most six private output trees have an occupied point at one of the given endpoints. Choose a touched output in a remaining tree and a time of touch. Starting there extend the interval to the nearest zero-cost time on each side or the original endpoints, whichever comes first. Fees have no free allowance at a leaf. The chosen tree is clear at both new endpoints. Hence all 256 inputs were touched. Delete both endpoint times. Each can account for at most three input ports. The remaining interval is nonempty and its cost is at least one.

**Internal step.** Write $w=2h$ and call a time high when $p_D\ge3h$. If any consecutive high interval anywhere in the original window touches at least $40h$ ports of any one of $O_D,I_A,I_B$, extend it outwards to the nearest strictly low times or the original endpoints. The new endpoints both have cost at most $6h$. By Pp2 at least $504h$ input ports of D are touched. Remove both endpoint times, losing at most $7h$ ports per endpoint. At least $490h$ remain. The open interior therefore contains times, and all are high. This proves the desired conclusion. In particular high intervals inside a child **do not need** bounded parent costs at their own endpoints.

Exclude this case. Any subinterval touching at least $160h$ of any one of these three target lists has a first and last low time. The parts strictly before and strictly after them are high, each contributing fewer than $40h$ ports. Thus between the two low times inclusively at least $80h$ remain. Apply this rule first to $O_D$. Pp2 on $O_B\to O_D$ gives at least $248h$ touched outputs of B. Both B endpoint costs are at most $3h$. The induction hypothesis gives a subinterval with $p_B\ge h$ throughout and $180h$ touched B inputs. Inside it apply the low-time rule to $I_B$. The link from $O_A$ and induction on A give a further interval with $p_A\ge h$ and $180h$ touched A inputs. Apply the rule once more to $I_A$. The first link supplies at least $504h$ inputs of D, and throughout this final interval $p_D\ge p_A+p_B\ge2h$. This closes the induction without a continuity condition on the costs.

## Pp4. From a peak to a short description

If the two endpoint fees vanish and every root output port is touched then Pp3 gives some t with $p_{\rm root}(t)\ge H$. Select the mask L of just those blocks exceeding their free allowances there. Write n for the number of candidate names in these blocks and d for the occupied names there. Then $H\le d$ and $n\le32Cd$ since every selected weight is at most 32 times its occupancy. There are at most $2^{2H-1}$ masks. For each mask, before seeing any input, fix

$$
 k(L)=\max\{H,\lfloor n/(32C)\rfloor\}.
$$

We have $H\le k(L)\le d$ and $n\le 64C k(L)$ since k is positive. Retain any k of the occupied names, listed in pool order. This uses at most $2^{64C k}$ subsets conditional on the mask, with no additional variable-length summation. The next step is to apply this counting device to actual semantic-incremental computation paths.

**Earlier formal status.** [Band](lean/Band.lean) proves the open-interior argument and nested induction. [Visits](lean/Visits.lean) proves the universal matrix existence, private-route transmission and the occupancy accounting. [LocalPrice](lean/LocalPrice.lean) derives the interval and peak statements under explicit route-network hypotheses. [Packing](lean/Packing.lean) proves the code extraction. The construction of the full family from labels, its size calculation and the link between full tables and traces are separate obligations. The earliest note (omitted) is historical. Its low-boundary prescription must use the whole original window on both sides, as in Pp3.

## Pp5. The actual cut states

Take the base table g just constructed, source s, target z. Write n for the number of its **internal** labels and h for the number of available internal labels of the large table. Thus $h=N-2$. These two letters are local to Pp5–7. Endpoints map to 1 and N respectively. Every injection f on the remaining labels gives an input table agreeing with g under f and returning 1 on addresses outside its image. The image is closed. A state of the program may have many outgoing edges with inconsistent answers.

Use GKM's semantic condition on consistent arrival prefixes. Equivalently one may require only that every **actually followed** edge has both arguments in the full closure of the witnessing input table, for every compatible prefix, including prefixes on unsuccessful attempts. Here is a direct proof of the nontrivial implication. Let K contain 1 and be closed under the table t witnessing arrival at a state. If an outgoing test of answer b has at least one argument outside K, change every cell whose arguments are not both in K to b. Each previously traversed edge had both arguments in K, so the prefix still works and the new edge is executable. K remains closed on the changed table. This contradicts the stated actual-edge condition. To recover the prefix closure, complete unqueried cells by 1. Conversely the prefix closure is contained in the full closure. This argument is for arbitrary tables, including the altered ones. Restricting the hypothesis to complete accepting paths would invalidate it.

On any accepting computation on the lifted g, all tested arguments are in the image. Write down the corresponding address sequence in base coordinates. For a suffix of this sequence define need to be the set of names occurring as an argument before their next production. Equivalently, start at the empty suffix with the empty set, and on prepending (a,b) replace L by
$$
 \{a,b\}\cup(L\setminus\{g(a,b)\}).
$$
All tests, including those returning 1, are retained. The initial need set is contained in $\{s\}$. Indeed, for every other label x replace every occurrence of its **answer** by 1. Before the first such answer this leaves the computation unchanged. No prefix compatible with the changed table can next use x because the set excluding x is closed. The same reasoning applies if there is no production of x anywhere on the computation. Soundness forces a first production of z since removing its answers otherwise preserves acceptance. Count time from zero at the start, use these need sets up to just before that first production, and use the singleton $\{z\}$ from the very next slot on. The suffix need sets here are computed on the original complete walk.

A newly appearing vertex y can only be a result of the just-read cell. All its required predecessors were present in the preceding need set. This includes the transition to the singleton. A required predecessor is a name occurring as one of the two arguments of **every** producing cell for y. In Pp1 each non-source has exactly one such cell. Thus Pp2 holds on private edges, by first appearance. Every root output port is a necessary ancestor of z, with a chain of such dependencies never going through s. Hence every root output was touched, by iterating the same first-appearance argument. No charged cell equals s or z. The two endpoint costs are zero. Pp4 supplies a peak necessarily before the last slot. All chosen labels are therefore in a genuine suffix need set at a real reached state.

## Pp6. Integer accounting and asymptotics

Fix a mask, a k-subset of its pool, the cut state and the injection on the other $n-k$ labels. At most $k!$ injections on our sample yield this record. To see this directly, keep any subfamily remaining after some of the k images have been fixed. Let J be the set of j remaining positions. At j zero the extension is unique. Otherwise try one representative suffix from the common cut state. There is a first query using an argument outside the fixed image because of the need condition for every member of J in this representative. Before that query all answers are common. If the answer had been a member of J before any use of J, that position would not have been needed. The common prefix of the trial therefore reaches the same query state from each member's own cut. Every outgoing edge there has arguments in the closed image of every member. In particular the selected new name is supplied by one of the j positions in every extension. Branch on which position and take a fresh representative from the original cut in each resulting subfamily. This gives at most $j!$ extensions by induction, with no constraint on the number of inconsistent graph paths.

With $D=2^{64C}$ and falling factorial $(h)_j$, an upper bound per state per mask is
$$
 w(k)=D^k(h)_{n-k}\,k!.
$$
Assume $1\le H\le n\le h$, $Dn\le h-n$. Whenever $H\le k<n$, the ratio $w(k+1)/w(k)=D(k+1)/(h-n+k+1)\le1$. Thus a sound program with S states accepts at most $2^{2H}S w(H)$ of the $(h)_n$ injections. For every integer K satisfying $4DKH\le h-n$ we have
$$
 K^H 2^{2H}w(H)
 =(h)_{n-H}(4DK)^H H!
 \le (h)_{n-H}(h-n+H)_H=(h)_n .
$$
The acceptance probability is at most $S/K^H$. In particular a correct program requires at least $K^H$ states.

Take the largest dyadic H with $C_0 H\log_2(2H)\le h/(D+1)$, where $C_0$ bounds the full construction. For sufficiently large N this gives $H=\Theta(N/\log N)$, $H\le n$, $Dn\le h-n$ and $K=\lfloor(h-n)/(4DH)\rfloor=\Theta(\log N)$. Both constants are absolute, though very large. The lower bound becomes $2^{\Omega(N\log\log N/\log N)}$. The standard black marking simulation supplies the matching upper bound as in [Q5](OPTIMAL.md). The label permutation distribution is independent of the program. No statement about unbounded-address nondeterminism follows.

## Pp7. What is verified

[History.account](lean/History.lean) builds the sequence of actual cut states under the semantic condition and derives the required record. [Charges](lean/Charges.lean) contains the exact integer envelope, including the cancellation of the falling factorial. [Optimum.compatible_iff](lean/Optimum.lean) proves the full-table and prefix condition equivalence. Optimum.optimal derives $K^H\le S$ under the finite numerical hypotheses, a generated base target, complete enumeration of base and available internal labels and [History.Frame](lean/History.lean). The latter requires a recursive network with the five specified routes, ancestry of the output ports, the capacity bound and disjoint internal block lists. There is no assumption of a large pebbling price or of a small set of cut positions. Visits.universal_links proves the slot matrices can be fixed before the topology. The assembly of all slot matrices into the concrete GEN table with that frame, asymptotic parameters, average and upper-bound interpretation and the truth of cited external theorems are not included in this finite Lean statement.

## Pp8. Later verification

The private trees of Pp1 remain a paper implementation. [Assembly](lean/Assembly.lean) gives a different implementation using private intervals on a common chain. It discharges the network and frame obligations for all heights. [AssemblyRate.gen_lower](lean/AssemblyRate.lean) specializes the lower bound to arbitrary sufficiently large finite universes. See [the numerical proof and model boundary](ASSEMBLY.md). This update does not cover the upper bound or the citation correspondence.
