# Exponential state complexity for nondeterministic thrifty evaluation of Boolean DAGs

审查稿 · Working paper　[B · 只查真实地址的布尔 DAG 求值](../units/B.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Independent working paper, 22 December 2026. Internal proof review only. The finite theorem and a promise separation are accompanied by Lean 4.19 proofs. Priority and publication status have not been independently established.*

## Abstract

There are explicit directed acyclic graphs on $m$ vertices of indegree at most two on which a nondeterministic thrifty branching program for Boolean evaluation needs $2^{\Omega(\sqrt m)}$ states. The address condition is imposed on every successful computation, with no condition on unsuccessful computations. Arbitrary order, repeated reads, and cycles are allowed. On a particular promise of encoded inputs an unrestricted decision tree reads one fixed bit, while the same state lower bound holds for the restricted programs. We first find a contiguous interval of a computation that uses a large set of predecessor values without reading their producers. A pair of endpoint states forces agreement on these values once the remaining values have been fixed. The interval comes from a stack of bipartite graphs, and the compiler to two inputs per gate uses the actual address condition on a unary data gate. A separate finite counting proof constructs the graphs without a spectral assumption.

## 1. Model and results

Let $G$ be an acyclic graph, with all arcs directed from a predecessor to a consumer. At each source the input gives one bit. At every other vertex $v$ the input supplies the entire table of a Boolean function of its ordered predecessors. Evaluating in topological order assigns a bit to every vertex. The question is whether the designated output evaluates to one.

A branching program has a finite set of states, initial and final states, and directed transitions testing a bit at a specified table address for a specified answer. Unconditional edges are permitted. A computation is a finite directed walk whose tests are satisfied on the input. The program accepts if at least one such walk runs from an initial state to a final state. It is **thrifty on successful computations** if every table address used by every accepting computation is the vector of the actual predecessor bits at that vertex, on that input. A promise can restrict both correctness and thriftiness to its members. Parallel edges, cycles, and inconsistent graph walks are allowed. State-labelled programs translate by moving the test onto the outgoing transitions. All logarithms in complexity bounds are binary.

**Theorem 1.** For a family of $m$-vertex Boolean DAGs with indegree at most two, every correct nondeterministic branching program thrifty on successful computations has more than $2^{c\sqrt m}$ states for an absolute $c>0$. The family can be constructed in deterministic polynomial time. A promise on these instances has the same lower bound even when both requirements are imposed only on the promise, yet one fixed input bit gives the answer there. A finite thrifty program exists on this promise.

**Finite version.** For every positive integer $r$, put $w=64r$. There is a promise as in Theorem 1 with at most
$$
 (w+2)(w+1)(2^{8321}\cdot8324+1)
$$
physical vertices and state complexity strictly larger than $2^{17r}$. The graph existence proof for these particular constants is a counting argument. The explicit polynomial-time version can use different constants.

Wehr's [2011 paper, §5](https://arxiv.org/pdf/1101.2705#page=9) poses the question for nondeterministic thrifty evaluation of general DAGs, alongside a question about semantic-incremental GEN. The accepting-computation convention is the DAG extension of [Komarath and Sarma, Definition 7](https://arxiv.org/pdf/1301.1425#page=6) for trees. The result here uses substantial sharing. It leaves the corresponding question about complete binary trees separate. The companion [GEN paper](INCREMENTAL_PAPER.md) addresses a different restriction on compatible prefixes.

## 2. A contiguous interval in an arbitrary word

There are $H+1$ disjoint layers $A_0,\ldots,A_H$, each with $w$ designated vertices. Every consecutive pair is joined by arcs directed forwards. Assume that for every set of at least $r$ vertices of $A_i$, its predecessors include at least $w-r$ vertices of $A_{i-1}$. Extra vertices and arcs are harmless. A word lists vertex names or blanks. An interval reads the set of names appearing in its consecutive positions. A boundary vertex of the interval is a vertex absent from it with an arc to some vertex present in it.

**Lemma 2.** Suppose $2r\le w$, the word reads all of $A_H$, and its length is less than $2^H$. There is an interval reading at least $r$ vertices of some $A_i$, $i>0$, and fewer than $2r$ vertices of $A_{i-1}$. It has at least $w-3r$ boundary vertices in $A_{i-1}$.

*Proof.* Otherwise an interval with at least $r$ vertices of a layer above layer zero always contains at least $2r$ of the preceding layer. If it reads at least $2r$ distinct vertices of the higher layer, cut it just after the $r$th distinct first occurrence. Both subintervals read at least $r$ different higher-layer vertices, hence at least $2r$ lower-layer vertices. Iteration from the full word gives $2^H$ disjoint nonempty intervals, a contradiction. The final assertion follows by subtracting at most $2r$ read predecessors from the $w-r$ required predecessors. ∎

Only a word of queried vertices has been used. It need not be a valid pebbling. A related layer construction occurs in the superconcentrator stacks of Lengauer and Tarjan, as described by [Nordström, §10.1](https://people.csail.mit.edu/jakobn/research/PebblingSurveyTMP.pdf#page=77). The simple interval assertion here uses the absence of producers within the interval.

## 3. Constant logical tables and the state pair bound

First allow a bounded but potentially large indegree. Assume every logical vertex is an ancestor of the output $z$, and $z$ is outside the designated layer sets. Write $B$ for all vertices except $z$. Independently assign a fair bit $a_v$ to each $v\in B$ and put $a_z=1$. Set the entire table at each vertex equal to its assigned bit. A source is included with its single entry. Require rejection of all constant inputs with $a_z=0$ and thriftiness on all accepting walks on constant inputs. Positive constant inputs need not all be accepted.

Every accepting walk reads $z$, since otherwise changing just the output table to zero preserves the walk. If it reads $v$ without reading a direct predecessor $u$, flipping the constant at $u$ preserves the entire walk, including the address at $v$. This address then cannot be correct on both assignments. By backward induction every vertex is read. This argument only uses soundness on the negative inputs and the universal quantifier over accepting walks on positive ones.

Let $S$ denote the state count, and assume $S<2^H$. For each accepted assignment choose a shortest accepting walk. Removing a state cycle keeps a walk accepting, so its length is at most $S$. Write its queried vertices in order and use blanks for unconditional steps. Apply Lemma 2 and choose any $l=w-3r$ boundary vertices in the indicated lower layer as a set $L$.

Record the ordered pair of endpoint states for the interval, the index of the lower layer, the set $L$, and the values of every vertex of $B\setminus L$. This record identifies the accepted assignment. In fact, given two assignments with the same record, insert the interval from the first walk into the context of the second. It is feasible on the second constant input since every table actually read in it has exactly the same constant answer. If any assigned bit at $u\in L$ differs, the interval reads some consumer of $u$ at an address giving the first value of $u$. The resulting accepting walk on the second input violates thriftiness. Repeated states after insertion are allowed by the definition. There is no need for the chosen intervals to have the same lengths or to occur at the same times.

The resulting probability bound is
$$
 \Pr[\text{accept}]\le H S^2\binom{w}{l}2^{-l}. \tag{1}
$$
Set $H=w=64r$, $l=61r$. The integer inequalities
$$
 \binom{64r}{61r}16^{61r}\le17^{64r},\quad
 17^{64}\le2^{20}16^{61},\quad 64r\le2^{6r}
$$
give $\binom{w}{l}\le2^{20r}$. If $S\le2^{17r}$, the right side of (1) is at most $2^{-r}$. Correctness on all constant inputs therefore requires $S>2^{17r}$. No bound on the number of accepting walks is used. If only one thrifty accepting walk were required, the inserted walk could be a different, unrestricted one. The inference would fail.

## 4. A layer construction

Choose $w=64r$ and give each right vertex $64\cdot130$ independent uniform left predecessors, sampled with replacement. For any two fixed sets of at least $r$ vertices per side, the probability of missing all edges between them is at most
$$
 (63/64)^{64\cdot130r}\le2^{-130r}.
$$
There are at most $2^{128r}$ pairs of sets, so a common successful choice exists. Every right set of at least $r$ vertices then has more than $w-r$ left neighbors. The same choice is used on every consecutive pair.

For the exact finite count consider $w+2$ rows with $w+1$ columns. Take the first $w$ positions of each of the first $w+1$ rows as our layers. Also add an arc from each position to the next position in its column. In the last row collect all positions of the preceding row by a chain from left to right, starting with a copy of its first position. Every vertex reaches the final output. The indegree is at most $8321$ even when redundant list positions are retained. The constructed graph has $(w+2)(w+1)$ logical vertices.

For a polynomial-time explicit family, use square widths divisible by $64$. On the square torus take the lazy walk $T$ on the Margulis–Gabber–Galil graph. Its restriction to the orthogonal complement of constants has norm at most $\lambda=(1+5\sqrt{2}/8)/2<1$ by [Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69). Fix $p$ with $\lambda^p<1/64$ and take the bipartite support of $T^p$ including equal indices in the two different layers. For sets of size $r$, their transition mass is at least $r^2/w-\lambda^p r>0$. Degree is at most $9^p$, an absolute constant. This version needs no search over programs or truth assignments.

## 5. Compiling an address into binary gates

Here is the key issue with a table lookup implemented by a circuit. Reading a data item at an inactive address in a normal multiplexer could reveal information without ever reading an incorrect gate address. We put each data item in the address-one entry of its own unary gate.

At a logical vertex $v$ with predecessor list $P_v$ of length $d$, enumerate the $2^d$ patterns of expected predecessor bits. For a pattern $s$ compare the incoming bits against $s$ by a chain starting with the constant bit one. Each step takes the preceding comparison bit and a predecessor bit, and computes their conjunction after checking the expected bit. The final value $b_s$ is one precisely for matching patterns. Allocate a unary data gate with table
$$
 u_s(0)=0,\qquad u_s(1)=a_v .
$$
Combine the data gates by a binary OR chain starting at zero. The output is $a_v$. This also covers a logical source, which has one empty pattern. Redundant entries of a predecessor list can be indexed by sublists of the predecessor names, with membership giving the guessed bit. Repeated patterns are harmless because at least one agrees everywhere, and all address-one cells at this vertex have the same bit.

There are $(d+1)2^d$ comparison vertices including their initial constants, $2^d$ data vertices and $2^d+1$ OR vertices. This gives $2^d(d+3)+1$ in total. Each local chain and the connections to earlier logical vertices follow a topological order. Only the physical tables just described occur in the promise. They are fully specified, including the entries used by an incorrect address.

Given a program on the physical graph, resolve all fixed-answer tests, keeping feasible edges unconditionally. A test of $u_s(1)$ becomes a test of the logical table at pattern $s$. On every constant logical input the feasible edges agree exactly with the feasible physical edges under its encoding. This includes the case $b_s=0$. An accepting logical walk therefore lifts to an accepting physical walk. If that walk is thrifty, every time it asks $u_s(1)$ the actual bit $b_s$ must be one. Thus all the logical addresses are true. The simulation preserves the states and gives all the hypotheses of Section 3. This proves the lower bound, even for programs whose obligations hold only on the promise.

The resulting DAG has $m=O(r^2)$ physical vertices. If a convention requires every physical vertex to reach the output, append a chain of fixed binary projections whose first child is the running output and whose second child ranges through unused vertices. This increases the count by at most a constant factor. All new queries have fixed answers, so the same simulation works. This optional adjustment is outside the exact numerical count in the finite version.

## 6. Nonvacuity and the one-bit separation

One unrestricted query of any designated output data gate at address one returns $a_z$. This works on the promise because its output data entries are linked. It does not solve arbitrary DAG evaluation.

There is a finite thrifty program on the promise. Guess the entire assignment with output one. For each vertex choose the pattern matching the guessed predecessor bits and test its address-one data cell against the guessed bit. Require every vertex to be checked. Every completed successful computation has guessed the entire assignment correctly. Its tests all use true addresses. Incorrect guesses are allowed on failed computations. On general finite DAGs a program can also store all true values in topological order and use only true addresses. These arguments separate the successful-computation restriction from unrestricted query access. They yield no separation of P and NL.

## 7. Verification and scope

The entry [Phase6B.EndToEnd.separation](lean/EndToEnd.lean) proves the finite promise version for every positive integer $r$. Its [compiled dependency report](audit/family_dependencies.json) contains the local proof graph and axiom lists. The word and splicing arguments are in [Stack](lean/Stack.lean) and [Thrifty](lean/Thrifty.lean). [Guard](lean/Guard.lean) and [Binary](lean/Binary.lean) check the full encoding, including evaluation, children and state-preserving simulation. [Disperser](lean/Disperser.lean) and [Family](lean/Family.lean) prove the integral counts and assemble the graph. [Honest](lean/Honest.lean) proves nonvacuity. See [reproduction instructions](../REVIEW.md).

The formal statement uses a list covering all states, includes cycles as finite walks, and quantifies over programs on the encoded input family. The explicit spectral construction, ordinary asymptotic notation, optional output-ancestor convention and the interpretation as a restriction of general DAG evaluation are paper arguments. The result is about shared DAGs and the given universal address requirement. The existence of one economical path per input cannot replace this requirement. See also [the separate address-cost analysis](ROBUST_ADDRESSES.md) for quantitative relaxations.

## 8. Full input theorem and size budgets

The new [entry theorem](lean/FullDag.lean) is Phase6B.FullDag.all_sizes. Its statement quantifies over independent Boolean tables on a fixed graph of at most m vertices, for every sufficiently large m. Unlike the earlier finite family statement it includes a full-input program and imposes no promise. The lower bound is still for the successful-address model. Here are the details of the bridge.

*Graph.* Use one vertex per valid gate, identifying duplicate names. Both children of a binary comparison gate are distinct by their types (test and total). The same holds for each binary combining gate (total and data). When the designated total of a block is reachable in reverse, its whole chain of totals is reachable, hence the data gate for every listed pattern. Each of these in turn reaches its full test chain. The chain for even the empty pattern reaches the block outputs for every position in the predecessor list. Induct over the ancestors of the logical output. Every valid physical gate therefore already reaches the final output in this construction. No projection chain from §5 is needed. Order the gates by the logical rank times a strict global bound on the local stage plus that stage. This is strictly increasing on every arc. There are at least two vertices (distinct zero-stage test and total at the root).

*Tables.* For a vertex x, any function from assignments of bits to the vertices to a bit, invariant when its children are fixed, gives exactly a table on the ordered, distinct children. All such tables are allowed independently, including on sources. One can extend any choice of child bits to a full assignment, so the query representation loses no address. Evaluating every table simultaneously from arbitrary initial bits produces the correct value at rank j after at most j+1 rounds. Induction on the rank proves both stabilization and agreement with any other solution. To witness nonvacuity on the entire input space, guess a bit per vertex with root bit one, then check every vertex at its guessed address, retaining the guess and the remaining suffix of the fixed checklist. Any successful computation has checked a full solution. Uniqueness makes all its addresses correct. A positive instance has the correct guess.

*Reduction.* Apply an arbitrary full solver to the encoded tables of §5. They satisfy the child-locality rule even for wrong addresses. Starting states, ending states, steps, silent moves and hence all finite runs are preserved. Every successful run on an encoded input satisfies the promised condition. Replace silent edges by tests of the true nullary comparison gate at the root, for the answer one. These impose no address requirement and leave the state set unchanged. Now §3 applies.

*Budget.* Write $c=66\cdot65(2^{8321}\cdot8324+1)$. For every $m\ge c$ choose $r\ge1$ with $cr^2\le m<c(r+1)^2$. By §4 the compiled graph has at most $cr^2$ vertices. Put $k=17r$. We have $m<c k^2$ and $S>2^k$. This is the integer statement checked in Lean. For exactly m vertices, extend the root by a chain of unary copies. Any full-input solver on this larger graph can be restricted to fixed identity tables there. Replace the extra tests by silence or drop infeasible edges. Every test of an old table keeps its actual address requirement. This gives the same state bound. The exact-size padding argument, spectral explicitness, bibliographical identification, and analytic asymptotic notation remain on paper. See [proof dossier B](B_DAG.md).
