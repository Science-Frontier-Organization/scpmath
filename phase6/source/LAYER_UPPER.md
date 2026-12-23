# Fixed stacks admit a matching deterministic upper bound

审查稿 · Working paper　[B · 只查真实地址的布尔 DAG 求值](../units/B.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. This note checks a suggestion from the first AI review. The upper bound is a direct algorithm, evidence C. It concerns the **number of states**, including the position in the input query schedule.

## Up1. Model and statement

Take a known DAG consisting of $H+1$ layers of at most w vertices each. An ordinary vertex has at most d inputs from the preceding layer. The value alphabet is Boolean and d is constant. One vertex may be replaced by a fixed bounded-size acyclic block reading its predecessor outputs and returning one bit. Internal gates of these blocks may have arbitrary Boolean truth tables in the input. A final bounded-fan-in balanced tree or a left fold of the last row can produce one output. Let m count the physical vertices. All constants in the following bounds may depend on d and the block size. The graph is hardwired, and the input gives values and tables.

A deterministic program, thrifty on **every** computation, has
$$
 S\le (m+2)^{O(1)}2^{O(\min\{H,w\})},\qquad
 \log_2 S=O(\log(m+2)+\min\{H,w\}).
$$
In a full stack with $m=\Theta((H+1)w)$ this is $2^{O(\sqrt m)}$. The polynomial factor can also be absorbed into the first exponential in the balanced regime, or when $\min(H,w)=\Omega(\log(m+2))$. This is not a claim about arbitrary skip connections or about graphs supplied as variable input.

## Up2. Proof

**Layer sweep.** Give each physical query a hardwired schedule location. During an update retain the previous layer, the part of the next layer already computed, and constantly many local bits for the current block. This takes at most $2w+O(1)$ bits apart from the location and gives $O(m)2^{2w+O(1)}$ states. A stored layer can be reduced at the end by the same schedule. At every gate, its actual direct predecessors are known before its input table is queried. The argument works with arbitrary physical block tables, independently of the promised encoding.

**Depth-first recomputation.** For a single ordinary output expand its ancestry into a formula with repeated occurrences, evaluating each occurrence whenever needed. A logical call has a bounded list of predecessor calls and then a bounded local evaluation. The occurrence count is at most $2^{O(H+1)}$ even with sharing. The traversal order and which predecessor returns next are hardwired by the occurrence. Each active call stores a bounded number of Boolean results, so an occurrence has at most $2^{O(H+1)}$ possible histories relevant to the next step. Multiplying still gives $2^{O(H+1)}$ states. A balanced collector tree costs polynomially many extra states and $O(\log(w+1))$ bits of live results. For a long left fold iterate in column order, retaining the one running value while recomputing a fresh last-row output each time. This avoids an exponential charge for the collector chain. A bounded block whose input includes the running value uses the same rule. All table reads again have true addresses.

Choose the smaller program. For a full stack $\min(H,w)\le\sqrt{Hw}$, proving the claim. The same argument applies to a fixed finite alphabet by charging the appropriate constant number of bits.

## Up3. Necessary correction and applications

**Counterexample to omitting the location factor.** A chain of one input bit followed by H unary gates has width one. On the positive input with source 1 and all gates identities, every accepting walk of a sound and complete program must read the source and the address-one entry of every gate. Otherwise change an unread one of those entries to zero. The walk still accepts while the output becomes zero. A shortest accepting walk is simple, hence the number of states is at least $H+2$ in the edge-labelled convention. Thus a pure uniform $2^{O(\min(H,w))}$ upper bound without any size factor is false for arbitrary aspect ratios. This argument even allows nondeterminism. The location is free only if a different width convention is used.

**Balanced stacks.** [St4–5](STACK.md), the rows and final fold of [Family](lean/Family.lean) with its fixed-size physical blocks, and the single-stack three-symbol encoding in [Ra6](ROBUST_ADDRESSES.md) all have $m=\Theta(w^2)$ for the square choice. The unrestricted-table fixed topology has a deterministic thrifty upper bound $2^{O(\sqrt m)}$. Each corresponding promise inherits it. Together with the respective nondeterministic state lower bounds, the optimum is $2^{\Theta(\sqrt m)}$ for these families with their stated successful-walk conditions. Ra6 allows a small constant times $\sqrt m$ misaddressed gates. The same conclusion applies to the fraction condition for the single-chain case of [Ma5](PATH_MASS.md) with the corresponding time convention. The hard promises in these results differ.

The order for exactly padded sizes holds when padding uses a known output chain, which can be streamed. No matching bound follows for nonlayered graphs, the multiple-time-arc construction in Ma5, variable-name GEN or unrestricted Boolean DAG evaluation in general. [Ru](RULER.md) is a separate obstruction about arbitrary covering words and supplies no evaluation algorithm.
