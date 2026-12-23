# Accounting conventions for tree histories and reachability gates

审查稿 · Working paper　[HI · 树历史与预言机深度的计费](../units/HI.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Scope note HI. Sources [HIERARCHY](../source/HIERARCHY.md), [APPLICATIONS A5](../source/APPLICATIONS.md), and the Phase 5 files 05h §1.2, 05m §4 and 05n T5.5 at the [pinned revision](https://github.com/Science-Frontier-Organization/scpmath/tree/0a6c1c63e32bfe34e455c78b06892dc4aecf39506a094905ae31c9f3d21d1807). The scope here is the interface with Phase 6. Earlier word, tree, order and summary classifications retain their original definitions and limitations.*

## 1. Three bounds under a declared charging rule

Let $A_k$ have logspace-uniform layered circuits of polynomial total size and depth $O(k)$, where the constructible parameter satisfies $1\le k\le\mathrm{poly}(n)$. Count each directed reachability query on a polynomial-size instance as one depth unit. Allow ordinary unbounded AND and OR and both polarities at the inputs. Maintain both rails at every stage. Unbounded conjunction and disjunction have series and parallel reachability representations. For a negative reachability output use a machine for nonreachability via $\mathrm{NL}=\mathrm{coNL}$ and take its configuration graph. Every transition tests one input bit, possibly negated, or a constant after elementary subdivision. The rails provide both guards positively. Uniform wiring follows by recomputation of configurations and indices. A positive reachability gate with access only to positive lower outputs could not in general provide the opposite pole this way. Compare the other oracle charging conventions in [Aehlig, Cook and Nguyen, pp.1–2](https://www.cs.utoronto.ca/~pnguyen/studies/rel-web.pdf).

Under these conventions,
$$
 A_k\subseteq \mathrm{SAC}(O(k\log n))\cap
 \mathrm{NSPACE}(O(k\log n))\cap\mathrm{DSPACE}(O(k\log^2 n)).
$$

* Reachability by Boolean squaring with identity costs $O(\log n)$ stages of bounded AND and unbounded OR per layer.
* To check a polarity nondeterministically choose a path in its guarded configuration graph, using a length cutoff at the number of vertices. Recurse on the required bit of each guard before advancing. Correctness follows by induction on depth, since all successful subcalls certify their true polarity and true guards admit some success. Gate and endpoint names and a counter take $O(\log n)$ bits per layer. This space proof allows superpolynomial time for the whole recursion.
* Deterministically evaluate the semi-unbounded expansion by depth-first traversal keeping a gate identifier and a child counter per level. This also gives $\mathrm{SAC}^2\subseteq\mathrm{DSPACE}(O(\log^3 n))$ with the stated uniformity. The earlier claim that this last deterministic inclusion was unknown is withdrawn. The traversal does not put arbitrary $\mathrm{SAC}^2$ in nondeterministic quadratic-log space.

For $k=\lceil\log n\rceil$, bounded-fan-in depth-$O(\log n)$ slices of $\mathrm{NC}^2$ unfold into polynomial formulas. Label each local copy by its short path of child choices. Dualize needed subformulas and use series/parallel realizations. Thus
$$
 \mathrm{NC}^2\subseteq A_{\lceil\log n\rceil}\subseteq
 \mathrm{SAC}^2\cap\mathrm{NSPACE}(O(\log^2 n))\cap\mathrm{DSPACE}(O(\log^3 n)).
$$
Separately $\mathrm{SAC}^2=\mathrm{AC}^1[\mathrm{LOGCFL}]$ under the same unit-depth and uniformity conventions. For one direction slice the layered circuit at logarithmic depth. Use a universal semi-unbounded logarithmic-depth value gate on a canonical padded description with fixed depth constant, layer numbers and earlier output bits. Its uniform simulation multiplexes along the described edges by an OR of guarded source values, evaluating the two AND ports separately and supplying both polarities of slice inputs. A polynomial padding budget fixes the depth constant. Conversely replace each oracle and its complement by uniform $\mathrm{SAC}^1$ circuits and balance large ANDs, at cost $O(\log n)$ per layer. This uses [Venkateswaran](https://www.sciencedirect.com/science/article/pii/0022000091900206) and [Borodin et al.](https://www.cs.toronto.edu/~bor/Papers/two-applications-complementation-via-inductive-counting.pdf). The equality is already discussed in [TR06-009](https://eccc.weizmann.ac.il/report/2006/009/download/#page=20). No arbitrary circuit-value oracle is assumed to be in LOGCFL. Different cost conventions do not alone prove distinct language classes.

## 2. A relational version of the earlier same-shape test

Fix $N\ge2$. In a deterministic bottom-up automaton on ordered full binary trees use states $[N]\sqcup\{L,V,W,A,D\}$ and all these symbols except $L$ as history letters. The only true output state is $A$. Evaluate either with no mark or with exactly one marked node. Leaves give $L$ unmarked. For unmarked internal nodes the following disjoint cases give the full table.

| Children | Result on history letter $x$ |
| --- | --- |
| $L,L$ | 1 for $x=1$, otherwise $V$ |
| $L,V$ | $x$ unless $x=V$, then $D$ |
| $V,V$ | $V$ |
| $i,j\in[N]$ | $x$ if $x\in[N]$ and $X_{ijx}=1$, otherwise $D$ |
| $z\in\{W,A\}$ and $r\in\{N,V\}$ | $z$ |
| all others | $D$ |

A marked node gives $A$ only for children $W,V$, otherwise $D$, including marked leaves. Every state has a witness independent of the relation using one, three or five nodes. Use a leaf for $L$, a cherry for $V$ and a leaf paired with that cherry for the remaining states.

Define $R_{\rm pair}$ by the two unmarked outcomes obtainable on a common ordered shape with possibly different letters. A $V$-capable shape is exactly a cherry or a join of two such shapes. On these shapes, element outcomes belong to the least closure of the relation from 1 by induction. Only $V,D$ can occur in addition. Conversely expand a first-generation proof into a tree, using a cherry at each source and the result letter at each combining node. The same shape with every letter $V$ gives $V$. Hence
$$ (u,V)\in R_{\rm pair}\quad\Longleftrightarrow\quad u\in\operatorname{Cl}(X). $$

If $N$ is generated, use the two same-shape trees for $N,V$ on the right of successive spine nodes starting with a five-node $W$ base. Unmarked spines stay $W$. Marking a spine node reads one bit according to whether its right subtree is $V$. Ancestors propagate $A$ or $D$. For a fixed automaton arbitrary binary strings thus give distinct answer tables at a constant number of nodes per bit. The upper bound is linear by recording the labels. The zero-error summary measure here takes the maximum on shapes up to the size bound, with the shape available to the parties.

If $N$ is absent, a mark giving a true root must sit on the left spine, since only a left $A$ can propagate. Its unmarked outcome there must be $W$, hence the unmarked root is $W$. A $W$ spine starts at a node with children $L,V$ where marking cannot help. At each continuing node the right value belongs to $\{N,V\}$. A right shape permitting $V$ cannot permit $N$ by the equivalence just proved. The base is identified by its left leaf. Thus at a fixed shape the successful marked positions of a $W$ labeling are determined by the shape alone. All other labelings can only differ at the unmarked output. There are at most three response tables per shape. The argument uses budget one and a growing alphabet.

## 3. Which reductions are excluded

Each bit in a standard explicit table with fixed encodings is a constant, a relation bit or its complement. A logspace transformation followed by a word-language NL algorithm can be inlined into a polynomial-size signed program. Count all tests on the *original* bits, including recomputation, checks and terminal decisions. If a proposed correct composition has a path on every positive of total distinct negative cost $o(N^3)$, it contradicts [M](M_RELGEN.md). For instance a product of per-step and path-length upper bounds of that order suffices, when the two budgets hold on the same path. The earlier weaker threshold in A5 remains sufficient as well. Monotonicity of the output function of a transducer is no guarantee on how a particular implementation reads its inputs. Nor does supplying a correct compatibility table for free include the cost of generating or validating its least fixed point.

The pinned single-valued proofs are useful for the transition design. The modified relation table and the uniform complexity statements above have not been derived as Lean theorems here. No unrestricted logspace reduction or general complexity-class separation is decided.
