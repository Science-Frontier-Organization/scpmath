# How much of the accepting mass can use the true addresses?

审查稿 · Working paper　[I · 真实地址处成功计算的权重](../units/I.md) · [版本与勘误 · Edition notes](../EDITION.md)

Research note, 22 December 2026. Evidence C, subject to independent review. This addresses the proposed relaxation from every successful walk to a fraction of successful walks. The hard inputs are different from the one-bit promise in [the original Boolean DAG paper](BOOLEAN_DAG_PAPER.md). No state bound is claimed for machines allowed arbitrary address behavior.

## Ma1. The result

Fix any $0<\eta<1/2$. There are polynomial-time constructible Boolean DAGs of size $m$, indegree at most two and one output, and a samplable promise of which half the inputs are positive. Some constants in this statement depend on $\eta$. Consider an arbitrary nondeterministic branching program with $S$ states, with the Boolean table access of [St5](STACK.md), rejecting all negative members of the promise. On input $x$ count all accepting walks of at most $T$ edges. They may repeat states and edges. More generally give each edge a fixed nonnegative real weight and weight a walk by the product of its edge weights, optionally multiplied by a nonnegative function of its total length. The weights must be independent of the input. Let $Z_x$ be their total weight and let $F_x$ be the fraction of that weight contributed by walks that query at most $\gamma m$ **different physical gates** at an incorrect predecessor tuple. Set $F_x=0$ when $Z_x=0$.

There is an absolute-for-the-family $\gamma>0$ such that, whenever $\log_2(S+2),\log_2(T+2)\le m^{1/2-\eta}$,
$$
 {\mathbb E}_{x\text{ uniform positive}} F_x
 \ \le\ 2^{-\Omega(\sqrt{m/\log m})}. \tag{12}
$$
This includes uniform counting of walks and conditional probability of bounded-time success for fixed randomized edge transitions. A shorter or a longer accepting walk can have different weights. The bound does not depend on an ambiguity cap or on the total number of accepting walks. It averages the normalized fraction **separately at each positive input**. Programs may miss positive inputs. Markov gives the same form of bound for the fraction of inputs with $F_x$ larger than the square root of the right side. Thus even an inverse-polynomial good fraction on an inverse-polynomial fraction of positives is excluded. All estimates are for sufficiently large sizes.

For an acyclic program take $T=S$ to count all accepting paths. For programs with cycles the bounded count includes nonsimple walks. It would be invalid to count only simple paths in a cyclic program with this proof. If every successful walk is cheap and the program is correct, there is a simple successful walk on each positive input and $F_x=1$ at $T=S$ with unit weights. This also excludes such small programs. At the other extreme a single cheap witness on each positive input is possible on this promise, as shown in Ma6.

## Ma2. Parity makes coverage unconditional

Take a DAG D on s time indices with e directed arcs. Each index is replaced by a group of $w=64r$ Boolean vertices. Replace each arc by the same bipartite adjacency from [St4](STACK.md) or §4 of the Boolean DAG paper. Every set of at least r target vertices has at least $w-r$ distinct predecessors in the source group. Degrees are bounded by a constant if those of D are bounded. Give every group vertex $v$ an independent bit $x_v$. Its whole logical table is the constant $x_v$, including the one-entry table at a source. Join all group outputs to a fixed binary XOR tree, whose tables are ordinary XOR functions. The output is the parity of all $sw$ bits.

Physically compile each group vertex by [St5](STACK.md). Each pattern $a$ has a comparator with output $b_a$, true precisely for that predecessor tuple, and a data gate with table $u_a(0)=0,\ u_a(1)=x_v$. Take the OR of these outputs for v. Sources may remain bare source bits. All group outputs feed the XOR tree. For fan-in exactly two at internal gates, dummy fixed inputs can supply a missing second operand. Fixed cells and all physically inactive data cells remain fully specified. The resulting size is $m=\Theta(sw)$ if time degrees are bounded. Padding by identity gates is harmless.

In a walk, mark a position by v precisely when it reads a copy of $x_v$, i.e. a source bit or the entry $u_a(1)$ for v. All remaining positions are blank. Any accepting walk on a positive input marks **every** group vertex. Otherwise flipping the corresponding bit in all its copies preserves every edge of that walk and gives a negative promise input. This uses neither thriftiness nor a restriction on failed computations. For a marked query at a nonsource, pattern a predicts every logical predecessor bit. A wrong prediction anywhere makes that very physical data gate incorrectly addressed, since then $b_a=0$. In particular, the number of distinct marked logical vertices with at least one incorrect prediction is bounded by the number of distinct incorrectly addressed physical gates. The same prediction may be wrong on many predecessors without affecting this one-way inequality.

## Ma3. A finite inequality

Suppose removal of any at most B time indices leaves a directed path with at least $H$ arcs. Require $T<2^H$. In this paragraph count as cheap any walk with at most $r(B+1)-1$ distinct incorrectly addressed physical gates. The corresponding normalized fraction satisfies
$$
 {\mathbb E}F_x
 \ \le\ 2 e S^2 (T+1)^2
 \binom{64r}{5r} 2^{2r-59r}
 \ \le\ 2 e S^2(T+1)^2 2^{-27r} . \tag{13}
$$
Here e is the number of time arcs. In the numerical inequality use $\binom{64r}{5r}\le(64\exp(1)/5)^{5r}<2^{30r}$.

For such a walk call a target group bad if at least r distinct marked vertices there have a wrong prediction somewhere on the walk. At most B groups are bad. In the remaining time path all groups are good, and the last one is covered. Apply the elementary interval splitting argument of [St4](STACK.md) along this path, using $2r$ instead of r as the small threshold. There is an arc $a\to b$ and a consecutive interval marking at least $2r$ vertices in b and fewer than $4r$ in a. Otherwise a segment with at least $4r$ marks at distinct vertices in a group can be split just after the $2r$th distinct vertex into two segments, each with at least $4r$ distinct marks in the preceding group. Iteration would give $2^H$ nonempty pieces.

From the first marks of the first $2r$ distinct b-vertices in the interval, at least r give correct predictions on every predecessor. Choose r of them. Their neighbors in a number at least $63r$, of which fewer than $4r$ are marked within the interval. Choose a set $L$ of $59r$ of the remaining ones. Encode only the time arc, L, the two endpoint states, and the lengths i and j of the prefix and middle. The long time path, the bad groups, and the choice of correct vertices are not part of this record. The bound on the number of records is
$$e S^2(T+1)^2\binom{64r}{5r}.$$

## Ma4. Normalization and replacement

Fix one record and all bits outside L. Let $\mathcal M$ consist of **all** middle walks of length j between the recorded states which mark no vertex of L, mark at least $2r$ distinct b-vertices, and pass all their tests on the fixed outside bits. Its membership and each weight $v(M)$, the product of the middle edge weights, are independent of $x_L$. Even an incorrect query to a fixed auxiliary cell has a fixed answer. An incorrect data query reading an actual variable is marked regardless of whether it is correct.

For each $M\in\mathcal M$, let $\mathcal D(M)$ be the possible strings on L obtained as follows. Among the first marks at the first $2r$ distinct b-vertices choose any r whose predicted predecessor lists cover L. If they predict inconsistent values on L discard that choice, otherwise keep the resulting string. Then $|\mathcal D(M)|\le\binom{2r}r\le2^{2r}$. Any cheap walk assigned this record has $x_L\in\mathcal D(M)$.

Now fix the entire input x. Let $A_x$ be the sum over all feasible pairs of a prefix and suffix at the specified states with prefix length i and suffix length $\le T-i-j$. Use the product of outside edge weights times the weight factor for the full length. All such contexts combine with **every** $M\in\mathcal M$. Two such concatenations that give the same edge sequence have the same factors, since i and j are fixed. Consequently
$$
 Z_x\ge A_x\sum_M v(M),\qquad
 Z_x(\text{cheap walks assigned this record})
 \le A_x\sum_{M:\,x_L\in\mathcal D(M)}v(M).
$$
A deterministic tie-break assigns each cheap walk one legal record. The upper bound also works when counting all eligible records. If either factor in the lower product is zero the numerator vanishes. Otherwise the normalized contribution of this record is at most the ratio of the two middle sums. This step permits $A_x$ and $Z_x$ to vary arbitrarily from one input to another. The same bound holds if the denominator includes additional successful walks of other lengths and is finite.

Conditional on the outside bits and positive parity, $x_L$ is uniform on $2^{59r-1}$ strings. Average the middle ratio over these strings, keeping its denominator fixed. Interchanging two finite sums gives at most $2^{2r+1-59r}$. The record count proves (13). In particular the chosen good middle was **not** assumed independent of the hidden bits. Independence was proved only for the complete set of permissible replacements. ∎

## Ma5. Two parameter choices

* For a chain of $H=w$ time arcs take $B=0$. The threshold is now $r-1$, hence a sufficiently small constant times $\sqrt m$. For $\log_2(S+2),\log_2(T+2)\le r$ the bound is $2^{-\Omega(\sqrt m)}$. This complements [Ra6](ROBUST_ADDRESSES.md) with a fraction statement on a different promise. The matched state order for the single stack does not improve merely by asking for a fraction.
* For the linear threshold use [V1](TIME.md) exactly as in [Ra2](ROBUST_ADDRESSES.md). Choose a rational $0<\xi<\eta/4$. It gives $s_0=\Theta(n\log n)$ indices and at most $C s_0$ arcs. After deletion of up to $\kappa s_0$ indices a path with at least $n^{1-\xi}$ vertices remains. Delete once and for all indices of total degree greater than $4C/\kappa$, losing at most $\kappa s_0/2$ indices. Use the remaining graph, with $B=\lfloor\kappa s_0/2\rfloor$, $H=\lceil n^{1-\xi}\rceil-1$, $w=64\lceil\sqrt n/8\rceil^2$. Then $s=\Theta(n\log n)$, $e=O(s)$, $m=\Theta(n^2\log n)$, $r=\Theta(n)$, and $r(B+1)-1\ge\gamma m$ for sufficiently small fixed $\gamma>0$. Both $\log S$ and $\log T$ are $o(H)$ and $o(r)$ by hypothesis. This proves (12). Use successive powers of two for n and pad an instance of comparable size by fixed identity gates to obtain every sufficiently large m. Comparability follows from the size bounds, using the largest power of two below a small fixed constant times $\sqrt{m/\log m}$. Added tests read no variable bits. ∎

## Ma6. Counterexamples and meaning

On the promise, a width-two parity scan with layer indices hardwired gives $O(m)$ states. For each v choose a pattern nondeterministically, read only $u_a(1)$ and update the running parity. Sources are read directly. Accept just for odd final parity. On each positive input there is a walk choosing all patterns equal to the true predecessor strings. It is thrifty on every test. Every other choice still gives the correct output on the promise. The good fraction can be extremely small. Selecting one accepting witness and counting it as the whole mass would give a false strengthening. Exact parity of the input copies is in deterministic logspace on this promise.

The XOR collector is purposeful. With a single independent constant output, reading only that bit at a randomly guessed address can be correct on all promise inputs and thrifty with constant probability when indegree is constant. That earlier one-bit promise cannot support (12). Conversely the parity scan need not solve off-promise instances. Correctness on all unrestricted inputs implies the negative-promise reliability used here but does not put mass on good addresses. The theorem therefore improves a restriction on successful walks, without separating P from NL. It does not require uniformity, randomness of the machine, or a bound on its ambiguity.

## Ma7. Local tests and review boundary

[Audit](scripts/audit_reuse.py) and [result](audit/reuse_results.json), F. The weighted comparison was independently instantiated on 154 finite records with 2,794 input completions, allowing irregular suffix lengths, zero weights, and input-dependent outside contexts. On a four-bit promise with two constant two-parent tables and parity, 128 walks accept, of which eight use correct addresses. The seed and every loop bound are in the archive. No finite test replaces the path decomposition or the asymptotic existence theorem.

A randomized procedure which chooses its transitions by normalizing against all *currently feasible* edges does not automatically fit. A transition probability could then depend on unprobed hidden bits. Product weights apply to abstract weighted programs or to random choices of a fixed edge followed by its own test, with failure allowed. A finite-state randomized query machine can also have deterministic bit steps and independent coin steps compiled separately, provided all input accesses are represented and charged. The input is sampled uniformly on the positive promise before normalizing the walk measure. Conditioning the input itself on whether the machine accepts is a different experiment.
