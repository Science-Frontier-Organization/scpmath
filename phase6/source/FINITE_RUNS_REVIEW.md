# Fr   second proof, explicit length bound and adversarial audit

审查稿 · Working paper　[FR · 双向非确定性自动机的有效循环](../units/FR.md) · [版本与勘误 · Edition notes](../EDITION.md)

Local version 1. Evidence C, 22 December 2026 UTC. The [first proof](FINITE_RUNS.md) is the reference for all definitions and Fr1–4. This is a second proof of its geometric part and a finite-length refinement. It also checks the assumptions of the common algebraic and coding parts. It is a self-review. The only imported lower bound for Fr is [OpenAI, complementation, Theorem 2.1, p.4](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/An-exponential-state-lower-bound-for-two-way-nondeterministic-complementation-September-25-2026/paper.pdf#page=4).

## Fr8. Finite tests

Put $P=2(s+1)$ and $Q=2^{P^2}$. There is an absolute constant $C_0$, depending only on the choice of the fixed source compiler, with the following property. If both
$$
 P<2^{\lfloor(h-2)/127\rfloor},\qquad
 2P^3<\binom h{\lfloor h/2\rfloor},
$$
then for every s-state 2NFA, on some binary word of length at most
$$
 D(h,s)=C_0 h^4 P^4 Q^2
 \tag{8}
$$
it disagrees with $L_h$ or has infinitely many first-final accepting lists. More precisely, unless a disagreement occurs among bounded tests, there is a fixed word w for which this infinite multiplicity occurs at one bounded power and, under full correctness, at all larger powers. The dichotomy does not require the target to be correct at other lengths.

### Shortening the switch and the bad padding

A diagram has at most $P^2$ binary entries. In any generated submonoid fix shortest representatives in the chosen generators for each reachable diagram. Each uses fewer than Q generators, since a shortest path in a graph of at most Q vertices starting at the identity has no repeated vertex. Include the empty representative for the identity.

First take the generators to be all code words $C(R)$ of Fr2, one generator per relation. If (4) were impossible even for slots of at most Q generators, map each diagram to the relation product of its representative. Comparison in both directions with a representative followed by **one** additional generator forces equality of the two relation products whenever the diagrams agree. Hence the map respects right multiplication by a generator, and, by iteration, arbitrary products. Its value on each generator is the specified R, as follows by comparison with the one-letter description in generators. It is order-reversing by comparing any two representatives. This gives exactly the surjection forbidden in Fr2. Thus a common switch exists inside this bound. The argument does not need aperiodicity and does not bound the number of different generators by a polynomial. For Fr4 use the shortest representative of the chosen idempotent e in bad blocks. It has fewer than Q blocks.

### First choose one diagonal index

Call a first-entry to first-exit group visit **extra** when the directed endpoint pair is outside $D_*$. This is a property of just that visit in $G_i$. By the off-diagonal argument of Fr6 it touches X and Y of the central block. A visit is **separable** if at some entry to the middle gap cell, its strict prefix has not touched Y and its suffix including this entry never touches X, or with X and Y interchanged. Include in the record the order, two boundary labels and the middle entry label.

Among *all* separable extra visits in the various $G_i$, each record belongs to at most one index i. Otherwise splice the two visits at the middle entry, as in Fr6, to obtain the claimed extra endpoint pair in a bad padded block. The visits need not occur in a common computation, or even in any globally successful computation. There are at most $2P^3$ records. Consequently one can fix an index i such that **no** extra visit in $G_i$ is separable.

Write the visited cell positions in chronological order, omitting the final position outside the group. An extra visit for this i contains both a subwalk of displacement greater than P and one of displacement less than $-P$. Indeed, if no subwalk has a decrease greater than P, X must be touched before Y because their distance is $2P+4$. On the first middle entry after X, the prefix cannot have touched Y and the suffix cannot touch X again since the middle is $P+2$ positions away. This separates the visit. Reflection proves the other direction. Unit steps between successive visited cells hold even when there are stays inside a physical cell.

### A local zero walk can be inserted

Replace all cells by the common w. Work in its graph of P directed labels with displacements $\pm1$. Each subwalk with net forward displacement greater than P contains a positive-displacement closed walk of **labels**. At first attainment of each of $P+1$ consecutive levels starting at the initial position, two labels coincide. The intervening displacement is positive. The negative version follows by reflection. The two closed walks extracted from a single extra visit may overlap in time. Order their *starting occurrences*, calling their labels p and q, breaking ties arbitrarily. In particular p reaches q in the label graph.

If q reaches p, there exists a nonempty closed walk at p of displacement zero with length at most
$$
 b=2(2P^2+3P)^2 .
$$
In their common strongly connected component, erase and decompose each signed closed walk into simple cycles. There are simple cycles of both signs, each of length at most P. For each choose simple paths from p to its base and back of total length at most $2(P-1)$. Use $2P+1$ turns around that cycle between the connectors. This gives walks at p of opposite integer displacements $a>0,-d<0$ and lengths at most $2P^2+3P$. Concatenate d copies of the former and a copies of the latter. The result proves the bound. In particular any occurrence of p at least b cells inside both outer edges of the entire word admits this insertion. There is no need to stay inside one group after passing to the all-w tape.

### Counting disjoint visits

Take $K=P(2P+1)+1$ copies of $G_i$ with D separators. Use b initial and at least b final F cells. The initial padding preserves the source rule since mode 0 can scan across F. Take any accepting target traversal. If it does not exist, we already have a disagreement. If any one group lacks an extra visit, replace it by $E B_0 E$ and replay its endpoint pairs, giving another disagreement. Choose one extra visit per group. They are disjoint temporal intervals, because each runs inside a single group until it exits that group.

Lift the trajectory to the all-w tape. If it has only finitely many accepting runs, the endmarker visits number at most $2P$. Indeed each of the two endmarker segments has at most P entry labels, and a repeated entry to the same marker is a repeatable successful closed segment. The forced success sweep has no such cycle. This splits the interior into at most $2P+1$ temporal intervals without any endmarker entry. Each chosen extra visit lies in one such interval. Two of the K visits must have the same p in the same interval. Between the q of the earlier visit and the p of the later one there is a path in the **same fixed** label graph. The zero walk just constructed can be inserted at the first p by the chosen padding. It can be repeated arbitrarily often. This contradicts finiteness. The argument uses only the order of the starting occurrences of the two signed walks.

### Physical length

A code for one relation costs $O(h^3)$ bits, as each of at most $h^2$ pairs uses $O(h)$ tokens. There are $O(h)$ entries per cell, each with $O(h)$ unary overhead and at most Q codes, so the physical length of *any* test cell is at most $C_1 h^4 Q$. This includes w. A group has $(2|E|+1)(2P+5)$ cells with $|E|<Q$ in blocks. The minimal test has $K$ groups, $K-1$ separators and $2b$ pads. Its number of cells is $O(P^3 Q+P^4)$. The same bound covers every one-group replacement. This proves (8) after increasing $C_0$. Any larger **number of cells** is obtained by appending F. Different substitutions may have different physical bit lengths. No statement about all sufficiently large **bit lengths** is used.

For example, for $L\ge C_2 h^8$, correctness and finite first-final counts on every word up to length L imply
$$
 s=\Omega\left(\min\{2^{\lfloor(h-2)/127\rfloor},\sqrt{\log_2 L}\}\right).
$$
Indeed the second numerical alternative of Fr already gives at least the first exponential scale up to absolute factors, by $\binom h{\lfloor h/2\rfloor}\ge 2^h/(h+1)$. Otherwise $L<D(h,s)$ and $\log_2 L<\log_2 C_0+4\log_2 h+4\log_2 P+2P^2$. Absorb the first two terms by choosing $C_2$ large enough. The square root here is a sufficient estimate from the whole diagram space. No optimality for a length ceiling is claimed.

## Fr9. Attack ledger

| Attempt to invalidate the argument | Resolution or remaining boundary |
|---|---|
| Replace unrestricted computation by simple witnesses | Deleting cycles gives one short run. All alternative runs are still counted. To exclude all long lists by a clock on a given finite range takes only $O(s^2(L+2))$ states. |
| Count distinct names of nondeterministic edges | The pumped lists have different lengths on the same word. Even with indistinguishable edge choices they are distinct. |
| A cycle occurs after first acceptance | In the normalized machine all choices after first success have been deleted. The extra state sweeps strictly right, and a final state enters it by a forced stay. No directed cycle uses this suffix. |
| Concatenating abstract visits may change internal states at the splice | Each recorded label includes the state and directed side. Each complete visit starts at a specified cell edge and ends on a move out. The next physical configuration is thereby determined on the adjoining cell, regardless of physical length. |
| The empty slot would be skipped by the code test | It leaves the A register unchanged, testing the identity. Full cells, groups and endmarkers have positive length. Pumping never counts a traversal of an empty slot as a closed move. |
| Physical machine must know a, b, source and destination simultaneously | Source is consumed before loading a. Consuming b leaves zero before loading the destination. Direction is read after the destination. All other modes and bit offsets have constant size. No pair of h-valued registers is stored. |
| Enlarging the feature set can make a target transition disappear | Inclusion is obtained from the switch on **target diagrams**, independently for every slot. No syntactic monotonicity of the target is assumed. |
| Comparing one changed bad block does not compare arbitrary padded bad words | Every sandwiched bad diagram and the bottom one lie in the same group with identity e. In a finite ordered group, a positive element translated above the identity has a finite power equal to that identity. Antisymmetry collapses the comparison. No assertion for unsandwiched blocks is used. |
| A visit could go directly from X to Y in one step | The recorded steps are first exits of adjacent physical cells. The single read-only head has unit moves. There are $2P+3$ nonempty intervening cells. |
| Two chosen visits could overlap or start on different copies | Different copies are disjoint intervals in space. Entering a second copy ends a first-exit traversal of the first copy. The local splice uses relative positions within the common pattern. |
| A large zero walk may be unusable near the ends | Fr5 deletes a boundary strip. Fr8 adds two sufficient padding strips and proves the numerical radius directly. |
| Infinite multiplicity might be distributed over increasing words | For one fixed w, every sufficiently large exponent admits repetition on that particular tape. Exponent, threshold and w may depend on the target. |
| The proof transfers to polynomial length inputs or general NBP size | The switch and the idempotent can here cost exponentially many generators in $P^2$. A polynomial length clock precludes that conclusion for this type of loop-elimination test. |

## Fr10. Comparison with nearby work

[D'Ambrosio, 21 December 2026, v1, Theorem 1 and §§2–4](https://hexagonmath.org/pdf/2612.05464v1#page=4) uses the comparison trick and two-register code to force exponentially many successful lists as the exponent of a word grows. The source there is one-way, hence can itself have finite multiplicity on every word. We rely on that precedent for the switching idea. Fr uses a two-way source, grouping, a common all-enabled word and a long reversal obstruction to force *infinite* multiplicity on an individual word. The author page [records the preprint and its provenance](https://hexagonmath.org/2612.05464v1).

[Yamakami, November 2026 version, pp.5–7](https://arxiv.org/pdf/2611.20999#page=5) is a reason to keep the exact conventions on the table. A polynomial bound on a shortest accepting computation follows from the number of configurations. A bound on all computations is stronger in this model. For example, [Geffert, Mereghetti and Pighizzini, 2003](https://www.sciencedirect.com/science/article/pii/S0304397502004036) concerns a unary alphabet. It does not by itself furnish the binary all-runs normalization that Fr rules out. This file does not assign a meaning to a named automata complexity class without checking its running-time and promise conventions.

**通俗说明。** 第二个证明先挑出一种必须真正往返的局部测试。给整条纸带换上同一套更宽松的通行条件，原有路线仍全都能走。如果许多局部测试都要往返，有限的内部状态就会在相同环境下重复。把一段往返路接回原位，便能任意多走几圈再成功。这里还算出了多长的纸带一定够用。这个长度可能非常大，正是把结论用于通常空间复杂性时必须面对的限制。

## Fr11. A bounded replacement for the entire minimal ideal argument

**Additional theorem.** Fr4 can be replaced by the following elementary finite lemma. Let A be any alphabet with a distinguished letter 0. Suppose the output of a map on length $n+1$ words is a subset of an n-element set, and replacing a zero at any position by any letter never decreases the output under inclusion. Some word has a zero at a position where **every** replacement preserves the entire output.

Start with all zeros and consider the positions in order. If any change at the current position strictly increases the output, perform one. Otherwise stop at this position. There cannot be $n+1$ strict increases, proving the lemma. The length is optimal for these general hypotheses. On n coordinates output the set of positions with a nonzero symbol on a binary alphabet.

Apply it with $n=P^2$, the possible port pairs. The alphabet consists of the bad blocks and the base letter is $B_0$. The output is the full target diagram. Fr4 supplies monotonicity by the common switch. Thus there are fixed, possibly different, strings A and B of bad blocks with
$$
 |A|+|B|=P^2,\qquad
 \tau(A B_{ij} B)=\tau(A B_0 B)\quad(i\ne j).
$$
Use $A B_{ii} B$ as the good group. The splice and all endpoint tests in Fr6 and Fr8 work without change. In particular no property of an idempotent, of equal left and right padding, or of a special terminal block is required in these tests.

If a comparison switch exists with each slot using at most T relation codes, then (8) can be replaced by
$$
 D'(h,s,T)=C_3 h^4 P^5(T+1).
$$
Indeed each group contains $P^2+1$ blocks of $2P+5$ cells. There are $O(P^2)$ groups plus $O(P^4)$ padding cells, and $O(h^4(T+1))$ bits per cell. In particular the unconditional estimate using Fr2 and Fr8 has just **one** factor $Q=2^{P^2}$. The only remaining potentially superpolynomial length cost in this proof comes from finding the comparison switch. A switch over the full relation alphabet may be used here by applying its bounded order hypothesis to the target diagrams of the **encoded** generators.

An independent semigroup proof, allowing identical left and right padding as originally, also works without choosing idempotent powers. In the finite ordered monoid take e minimal for the preorder $x\preceq y$ meaning x is both a left and a right multiple of y. Then all $eae$ are equivalent under this preorder. If two such elements $u\le v$ are comparable, choose $v=ur$ and $u=lv$. The chain $u,ur,ur^2,\ldots$ is increasing and eventually has a pair of equal consecutive terms. Left multiplication by l takes each noninitial term to its predecessor. Repeating gives $u=v$. This proves Fr4 as stated. For the short length bound use the preceding finite lemma.

## Fr12. Exact finite and mechanical coverage

* [Source realization](scripts/audit_finite_runs.py) fixes the order and encoding of the Fr3 physical compiler. Its alphabet of tokens is the string returned as TOK, coded by the 4-bit index from zero. States in the token machine number $52h+26$. Partial bit buffers of lengths zero to three and six left-shift offsets give an upper bound $21(52h+26)$. Only one index occurs in any state. The initial state on the left marker moves to the first bit, and each token move is resolved by four reads and a bounded number of repositioning steps. In particular no membership test calls a target oracle. The separate test-word generator does choose entries depending on a,b,u,v.
* [Finite record](audit/finite_runs_results.json), evidence F. It covers 19,136 token-state and four-bit combinations across $h=2,3,5,11$ including unused codes, all 528 single relation tables at $h=2,3$, 1,217 two-factor tests, 318 token-level and 12 binary-level whole source word tests, and 1,024 direct checks of the ordinary relation brackets used in [Uf3](NONMONOTONE_SPACE.md). There is no randomization. These are finite implementation checks.
* [BlankSlot.blank_slot](lean/BlankSlot.lean) proves the finite lemma, including the deduction from inclusion to increasing cardinality, with [four named declarations](audit/blankslot_dependencies.json) in its compiled dependency graph. [Sandwich.equalize](lean/Sandwich.lean) separately proves the general ordered-monoid result, with [eight named declarations](audit/sandwich_dependencies.json).
* [FiniteRuns.periodic_bound](lean/FiniteRuns.lean) proves $H\le 2P^3$ from H diagonal samples containing K disjoint extra visits in time, fewer than or equal to E endmarker-free intervals with $K>EP$, and no insertable zero label walk at the chosen start labels. Its [dependency report](audit/finiteruns_dependencies.json) has 22 named declarations. Here H counts indices, not the relation dimension h. The model requires edge locality in the two data positions. The paths are genuine intercell edges from a position and port to a new position and port. A first-exit relation uses edges only from inside the group. The proof even allows arbitrary extra edges obeying locality if the asserted extra pair is still absent from all mixed relations.
* In this formal proof, select the first entry label of each extra visit. Two chosen visits have the same epoch and label. The interval between their starts contains the entire earlier visit. Unless the earlier visit splits, the interval contains two closed subwalks with displacements of opposite signs by first attainment of successive levels. If the entire interval has nonzero displacement, repeat the subwalk of opposite sign inside that interval enough times to produce a closed walk of the other sign at its starting label. Cancel the two integer displacements by positive multiples. This variant avoids strongly connected component decomposition for the **existence** argument. The radius for the finite bound still uses the short simple-cycle argument in Fr8.
* The formal objects $R$ and Along encode strict, nonempty paths in the common background and their integer displacements. Concatenation, absence of zero closed walks at deep selected starts, existence of samples and local edges are hypotheses. Their derivation from the automata, radius estimate, alphabet compilation, binomial parameters, external order theorem and uniform-space consequences are paper proofs. None has been silently added to Lean. The mechanical status H applies to the three indicated finite theorems only.

**通俗说明。** 现在只需在一排失败测试中逐个更换内容。只要每次都让机器多获得一种穿过整排的方式，这个过程就绝不可能超过所有出入口组合的总数。因此必有一个位置，无论换成哪种失败测试，机器看到的出入口关系都保持不变。保留这个位置，就能进行后续拼接。这个简化消除了原证明中一项可能很长的填充。寻找最初那对可替换的文字仍可能很费长度。
