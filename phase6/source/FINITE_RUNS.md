# Infinite multiplicity on a single periodic input family

审查稿 · Working paper　[FR · 双向非确定性自动机的有效循环](../units/FR.md) · [版本与勘误 · Edition notes](../EDITION.md)

**An exponential state bound for eliminating productive loops from two-way nondeterministic finite automata.** Local manuscript Fr, version 1, 22 December 2026 UTC. Evidence C. The only external mathematical lower bound used is explicitly stated in Fr2. No claim of priority or independent review. See [audit and comparisons](FINITE_RUNS_REVIEW.md).

**给非专业读者。** 一台机器只有有限个内部状态，却可以在一条很长的纸带上来回走，还可以在每步任选一种允许的动作。只要有一次能走到接受，就算答案为是。每次已经成功的路线都可以删去绕圈的部分，得到一条短路线。但如果要求换一台机器，让它在每份输入上总共只有有限条成功路线，代价可能大得多。下文构造只用 0、1 的一族语言。原机器的状态数随参数线性增长。任何等价机器如果状态不够多，就会在某一固定小段反复拼成的足够长的每一份纸带上，出现无穷多条成功路线。这里的“固定”指一旦选定模拟机器，就能选定这段文字。证明允许纸带任意长，整篇使用同一台机器应付所有长度。这一条件与一般对数空间计算有实质差别。

## Fr1. Precise statement

Use a read-only input tape with left and right endmarkers, a single head starting on the left marker, a single initial state and a finite set of final states. Transitions depend on state and symbol and move by $-1,0,+1$, without crossing an endmarker. A run accepting a word is a **finite configuration list** from the start up through its first final configuration, including a zero-move success if applicable. The language consists of the words with such a list. Dead ends and infinite computations avoiding a final state do not establish acceptance. Count lists, without multiplying by names of identical moves. The number of states includes the initial and final states.

There is an absolute constant C and an effective family of binary languages $L_h$, $h\ge2$, with the following properties.

* $L_h$ is recognized by a two-way nondeterministic finite automaton (2NFA) with at most $Ch$ states.
* For **every** s-state 2NFA recognizing $L_h$ on all words, at least one of the following holds:
$$
 \begin{split}
 &2(s+1)\ \ge\ 2^{\lfloor(h-2)/127\rfloor}, \qquad\text{or}\\
 &2[2(s+1)]^3\ \ge\ \binom h{\lfloor h/2\rfloor}, \qquad\text{or}\\
 &\exists w\in\{0,1\}^+\ \exists N_0\
   \forall N\ge N_0,\quad
   w^N\text{ has infinitely many accepting runs.}
 \end{split}
 \tag{Fr}
$$

Consequently every equivalent 2NFA having only finitely many accepting runs on **each individual word** must have $2^{\Omega(h)}$ states. This allows any finite growth with word length, and infinite computations that do not lead to acceptance. It applies in particular to machines on which all computations halt. A finite automaton with finitely many accepting runs on each word need not have a uniform finite bound on their number. We do not use the phrase “finitely ambiguous” for this premise.

An equivalent formulation of infinite multiplicity on a fixed word is a directed cycle of configurations reachable before first acceptance and with a continuation to acceptance. Indeed a repeated configuration on a first-final list can be repeated any number of times, and a finite graph has only finitely many simple paths. There is always at least one simple accepting path on an accepted word. The distinction between existence of this path and a guarantee about all runs is central here.

## Fr2. A switch controlled from inside the word

For an alphabet word u, its diagram records a binary relation between ports. With m states there are m left entries (direction $+$) and m right entries (direction $-$), and the same labels for exits, right for $+$ and left for $-$. Each edge records a finite visit from the specified entry until first exit at the specified port. A visit includes the move out of the segment. The empty word is the straight-through identity. In products, adjoining exits and entries with the same directed label are identified. Record all finite traversals from the outer entries to their first outer exits. Runs may use either half repeatedly. Cutting visits into smaller visits and expanding them back proves associativity and monotonicity in both arguments. The order is inclusion of the four relations. Write $\mathcal T_m$ for this finite diagram monoid. It is the partitioned binary relation model of the next theorem.

**External theorem used.** [OpenAI, An exponential state lower bound for two-way nondeterministic complementation, 25 September 2026, Theorem 2.1, printed p.4](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/An-exponential-state-lower-bound-for-two-way-nondeterministic-complementation-September-25-2026/paper.pdf#page=4). If a submonoid of $\mathcal T_m$ maps multiplicatively onto the monoid $\mathcal R_h$ of all binary relations on h points, and inclusion of diagrams implies **reverse** inclusion of their images, then $2m\ge2^{\lfloor(h-2)/127\rfloor}$ for $h\ge2$. Products of relations are in path order. We use the algebraic theorem, not an inference from the state lower bound for the complement language.

For the s-state target add one state moving toward the right, entered by a forced stay at first success. Allow this state alone to exit past the right endmarker. This gives $m=s+1$, and reading a word from the left marker through the right exit in that state is in bijection with the original first-final lists. Each success suffix is forced. The two endmarker diagrams are fixed. Plain words u between them have diagrams $\tau(u)$ with $\tau(uv)=\tau(u)\tau(v)$. This is also the construction in the cited paper, Lemma 2.2 and §5. A path of nonempty segment visits with matching ports can be expanded into an actual run by choosing a realization of each visit separately. If such a successful path repeats a segment entry at the same segment position, a nonempty closed part can be repeated arbitrarily often. The added forced sweep cannot lie on a cycle. The resulting first-final lists have unbounded lengths.

Use a fixed binary code $C(R)$ for every $R\in\mathcal R_h$, described below. A slot u is any concatenation of these codes, including the empty concatenation. Let $r(u)$ be the corresponding relation product. If codes admit several descriptions, treat a slot as a sequence of encoded factors with its indicated realization. Suppose the first inequality of (Fr) fails. Then there are slots u and v and points $a,b\in[h]$ with
$$
 \tau(u)\subseteq\tau(v),\qquad (a,b)\in r(v)\setminus r(u).
 \tag{4}
$$
Otherwise $\tau(u)\mapsto r(u)$ would be well-defined by the two implications from equality, order-reversing, multiplicative, and onto since every relation has a code. This contradicts the external theorem. This is the comparable-segment idea in [D'Ambrosio, v1, 21 December 2026, §§2–4](https://hexagonmath.org/pdf/2612.05464v1#page=4). Our subsequent use differs. The switch $u\mapsto v$ will activate transitions at every position and thereby reveal loops in one uniform periodic background.

**Code.** Index points by residues modulo h. On registers $A_i,B_i$ use four letters: rotate the A indices by one, rotate the B indices by one, keep all registers with the additional option $A_0\to B_0$, or send $B_i\to A_i$ with no move from any A. For each pair $(i,j)\in R$ in lexicographic order rotate by $-i,-j$ on the two registers, use the third letter once, and undo both rotations. The net effect is identity plus $A_i\to B_j$. The new edges cannot compose with one another. Append the fourth letter once, also for the empty relation. On the A registers the action is exactly R and every surviving path ends in A. From $A_a$ the test for reaching $A_b$ after a slot is therefore exactly membership of $(a,b)$ in the product, including for an empty slot. This is the two-register implementation from the same preprint. All letters here and in Fr3 use one common fixed-length binary encoding.

## Fr3. The source machine

The following describes both an abstract machine and its implementation. An abstract cell permits a subset of the features
$$
 F,\ X,\ Y,\ D,\ x_1,\ldots,x_h,\ y_1,\ldots,y_h .
$$
Every transition demands **one** feature. There is no test of absence.

1. Scan right in mode 0, or mode 1 indicating that the current group has passed. In either mode one may advance on F, X or Y, preserving the mode. D allows a move right from mode 1 to mode 0 only. The first cell is entered in mode 0. Arriving at the right end in a scan mode accepts exactly in mode 1.
2. In mode 0, X also allows entry, without moving, to round 1. At the left end of round r either use feature X to go right needing $y_r$, or use $x_r$ to go right needing Y.
3. Move right through F cells. At a cell supplying the needed feature, if $r<h$ move left in the return state for the next round. Pass F cells going left, and on X enter round $r+1$ without moving. In round h, instead move right in scan mode 1 after the needed feature is supplied. There are no other successful transitions.

Write $X(A)$ for X together only with the $x_i$ for $i\in A$, and $Y(B)$ analogously. For any gap length g the block
$$
 X(A)\, F^g\, Y(B)
$$
passes a test started at its X exactly when $A\cup B=[h]$. On these blocks every trip crosses precisely the intervening gap. There is no permission to skip an endpoint during a trip. A group is a nonempty sequence of blocks. On groups separated by the single-feature D cell, with optional F padding after the last group, the machine accepts exactly when **every group has at least one passing block**. No assumption about the behavior on other feature words is required.

**Implementation over two letters.** Construct one machine before selecting u, v, a or b. An abstract position on a test word is represented by a nonempty physical word called a cell below. Delimit the cell, and give each abstract transition a separate entry, in a fixed order, including different entries for transitions demanding the same feature. Each entry has
$$
 \text{opening token},\ \text{source number},\ a,\ \text{slot},\
 \text{end-of-slot token},\ b,\ \text{destination number},\
 \text{direction token},\ \text{closing token}.
$$
Use unary numbers between distinct delimiter types, with the empty run of tally symbols allowed for zero. The four slot letters are disjoint from these tokens. Use the same a and b in every entry. The slot is v if the feature is present, u otherwise. Nothing else in the representation varies with the feature set.

The machine begins a simulated step at the cell's first delimiter in the current abstract state. It scans forward, keeping that state until choosing an opening token in this cell. It checks the source number by decrement to zero with exact end check, then loads a by increment. The slot is traversed with the $2h$ registers above and the end-of-slot token permits only an A register. Check b by decrement and load the destination by increment. The direction token now suffices to return to the first delimiter of this cell and, if needed, to the first delimiter of its preceding or following cell. Use separate return modes for left, stay, and right. Passing the right end in a scan state uses the specified final test. An illegal move past the left end fails. This uses only constantly many modes each with one bounded index of range $O(h)$, plus a constant number of control states. In particular there is no destination index to retain during the slot traversal. The entry being checked supplies that information after the test. A choice with wrong source or failed test stops that branch. When looking for an opening token no search may cross the cell's last delimiter.

There is a constant token alphabet including the four register letters. Fix a distinct binary code of the same constant length for each token. The simulation starts aligned just to the right of the left endmarker. Reading a token, returning to its first bit, and moving one token to either side require a constant factor in states, keeping track of the finite mode, partial token or offset, and the one bounded index. Missing transitions may stop. This specifies an effective ordinary 2NFA of $O(h)$ states. For definiteness number the states of the abstract machine in order of the three rules above, the round indices increasing within each type, use a fixed order of transition entries, and reject attempted decodings with invalid token or counter value. Any fixed implementation with these conventions defines the language of **all** words by the ordinary acceptance rule. It need not verify that the tape contains truthful entries. On the test words constructed here, delimiters, source and destination numbers are truthful by construction. Therefore the projection of every successful physical run is a legal abstract run, and each legal accepting run has a physical realization by (4). The source machine does not compute the target or use advice about the later test words.

Let $D_Z$ be the target's diagram on the full cell for feature set Z. Inclusion $Z\subseteq Z'$ implies $D_Z\subseteq D_{Z'}$ by (4) and monotonicity of diagram multiplication, even if the slot words have different lengths. The all-feature cell is one fixed nonempty binary word w. Every cell visit under any of our tests is still feasible with exactly the same ports when replaced by w. This statement concerns the **target**, independently of how it reads the physical entries.

## Fr4. Equalizing all bad blocks

Let $P=2m=2(s+1)$ be the number of directed entry labels. Set $g=2P+3$ and fix the middle gap cell at distance $P+2$ from each data cell. Index a family by the distinct sets $A_i\subseteq[h]$ of size $\lfloor h/2\rfloor$. Define
$$
 B_{ij}=X(A_i)\,F^g\,Y([h]\setminus A_j),
 \qquad B_0=X(\varnothing)\,F^g\,Y(\varnothing).
$$
Exactly the diagonal blocks $B_{ii}$ pass. Call $B_0$ and the off-diagonal blocks bad. The diagram of $B_0$ is contained in that of every bad block.

Take the finite monoid M of target diagrams of arbitrary concatenations of bad blocks, including the empty word. Choose an idempotent e in a minimal nonempty two-sided ideal I. Such an ideal exists by finiteness. A positive power of an element of I is idempotent, by eventual periodicity. The set $eMe$ is a group with identity e. In fact for $a\in eMe$, the ideal $MaM\subseteq I$ equals I, so $e=xay$ for some $x,y$. Sandwiching gives $e=(exe)a(eye)$. In a finite monoid any element having a right or left inverse is a unit, by injectivity and surjectivity of multiplication. Applying this first to $(exe)a$ and then to a proves the assertion. Finally any comparable elements in the group must be equal. Translate to an inclusion $e\subseteq b$ and take successive powers up to the order of b.

Fix one padding word E of bad blocks realizing e. It may be empty. All diagrams of
$$
 E B_{ij} E\quad(i\ne j)
$$
coincide with a single diagram $D_*=\tau(E B_0 E)$, since they dominate this unit and are themselves units. Here and below $\tau$ applied to groups denotes the diagram on their physical words. Use
$$
 G_i=E B_{ii} E
$$
as a good group. The number of cells of a good or bad padded group is the same. For every input consisting of good groups and optional final F padding, replacing any one group by $E B_0 E$ changes acceptance to rejection. Therefore in **each** good group **every** accepting computation makes at least one visit whose entry-to-exit pair is not in $D_*$. Otherwise leave the rest of that computation unchanged at its group ports and realize all such visits in the replacement group. They need not be realized by the same local path. This would accept the rejected word. This use of local replay is valid even if the target visits both sides of a group arbitrarily often.

## Fr5. A uniform background limits long reversals

The following geometric fact about a periodic tape is the other ingredient. On the tape $w^N$ put vertices at cell entries with positions $1,\ldots,N$ and directed labels among the P ports. The diagram of w defines a fixed directed graph on the P labels, with each edge carrying the displacement $+1$ or $-1$ according to the exit direction. A transition from cell i with that edge goes to the corresponding entry of cell $i+1$ or $i-1$. At either end retain the actual endmarker visits separately. This is a description of visits, so a single edge may represent many physical moves.

Suppose $w^N$ has only finitely many accepting runs. Any sequence of cell visits that can occur in a successful traversal of this tape cannot repeat the same pair (position, label). Nor can one insert any nonempty zero-displacement closed walk at a visited label if all its intermediate positions stay on the tape. Either action gives a repeatable configuration segment and hence infinitely many first-final runs.

Call a label forbidden if it itself is the base of a nonempty closed walk of displacement zero. For each forbidden label choose one such walk. Choose b at least one and at least the largest absolute excursion of any of these finitely many witnesses. It depends only on the diagram, independent of N. A successful traversal cannot visit a forbidden label at a position between $b+1$ and $N-b$, inclusive.

Delete the forbidden labels from the fixed graph. In each remaining strongly connected component, all nonempty closed walks have strictly positive displacement, or all have strictly negative displacement, or there is no nonempty closed walk. To prove this, if there were walks of both signs, use fixed connectors to bring arbitrarily many repetitions of each back to the same vertex. This gives two closed walks there with opposite integer displacements. Repeating them appropriate positive numbers of times gives a zero displacement walk, contradicting deletion. The same argument applies before or after deleting any other labels. In a positive component, every subwalk stays within P positions of being nondecreasing, in the precise sense that for any two positions in chronological order the second is at least the first minus P. Erasing closed subwalks gives a simple path of length at most $P-1$, and each erased part had positive displacement. The reversed inequality holds in a negative component. Either inequality may be used for a component without closed walks.

Thus in a successful cell trajectory, mark all visits to the first and last b positions, at most $2bP$ visits. Discarding these leaves at most $2bP+1$ consecutive intervals of visits in the interior. A traversal to an endmarker must pass through a marked position. Within each interval, the list of strongly connected components in the reduced label graph makes at most $P-1$ changes, since the graph of components is acyclic. Mark the visit on each side of each change, adding at most $2(P-1)(2bP+1)$ marks.

In total there are at most
$$
 M_0=2bP+2(P-1)(2bP+1)
$$
marked visits. Among more than $M_0$ disjoint group intervals some group has no marked visit. Every traversal of that group from entry to first exit then has its sequence of visited cells in a single component, with the bounded reverse displacement just proved. Different traversals of the group may have different signs. In particular nothing assumes a common order across the different passes.

## Fr6. Splicing a single visit

Assume the first inequality in (Fr) fails, and use the common switch and word w from Fr2–3. Assume there is an N at least the number of cells in $M_0+1$ good groups with D separators, for which $w^N$ has only finitely many accepting runs. The group length, the bound b, and hence this lower threshold for N are independent of i.

For each i take $M_0+1$ copies of $G_i$ with single D separators. Pad on the right with F cells to give exactly N cells. This is accepted. Take any accepting target computation. Record its cell-entry trajectory including its exit directions. Replace every cell by w. The same trajectory is realizable by Fr3. Apply Fr5 on this common tape to find a group in the original computation whose visits all have the bounded-reversal property. By Fr4 one visit to this group has a port pair outside $D_*$. This visit has to touch both data cells of its central block. If it misses either one, change just that one to an index different from i. The same visit would exist in a mixed group, giving a pair in $D_*$. The argument uses at least two indices, as holds for $h\ge2$.

The visit is either essentially forward or essentially backward as defined by the inequalities in Fr5. In the forward case it encounters the X data cell before the Y data cell, since reversing that order entails a backward excursion exceeding P. In particular, when first reaching the middle gap position **after encountering X**, the earlier part of the visit has not touched Y. The remaining part cannot touch X again since the distance exceeds P. In the backward case interchange X and Y. Each visit must cross that gap position by unit displacements.

Record the ordered entry and exit labels of this visit, its forward/backward choice and the directed label upon entry to that middle cell. There are at most $2P^3$ possible records. The choice of group in the long test word is not recorded. Each record concerns a visit to a copy of the same group pattern. If distinct i and j yield the same record, take the part before that middle entry from i and the rest from j. In the forward case this is a legal group visit in $E B_{ij} E$, in the backward case in $E B_{ji} E$. The common portions of tape, including the gap and E, agree. The first part never touched the second data cell and the second never touches the first. The two trajectories may overlap in other positions. Equality of the label at the splice suffices. Their entry and exit labels are unchanged, yielding the prohibited pair in $D_*$. This contradiction proves
$$
 \binom h{\lfloor h/2\rfloor}\le 2P^3 .
$$

We have proved that failure of both inequalities makes finite multiplicity impossible for **every sufficiently large N for the same w**. This is (Fr). Since the middle binomial coefficient is at least $2^h/(h+1)$, either numerical alternative is exponential in h. No bound on the time, number of head reversals or nonaccepting computations of the target was used.

## Fr7. Scope

There is no polynomial transformation making every 2NFA have only finitely many accepting runs per input while preserving its language over the fixed binary alphabet, subject to the external theorem of Fr2. This applies to the usual transformation to an always-halting machine as a special case. Conversely an exponential-state lower bound of this sort does not separate languages recognized by finite automata. Every regular language has a one-way deterministic recognizer.

A shortest accepting run always has at most $s(|x|+2)$ configurations. On all words of lengths at most L one can simply add a clock up to $s(L+2)$ and reject runs that overrun the clock. This takes $O(s^2(L+2))$ states and preserves acceptance within the length bound. That elementary operation explains why (Fr) cannot give an exponential separation for a polynomial length ceiling. The switch, the filler and the long periodic words in this proof are not asserted to be short. A configuration graph for a usual logspace machine at a fixed input length admits a polynomial-size time expansion. Neither a separation of uniform space classes nor a superpolynomial state bound for unrestricted branching programs follows.
