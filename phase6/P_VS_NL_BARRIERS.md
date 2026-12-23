# Where the P versus NL argument stops

[首页 · Home](README.md) · [目录 · Index](INDEX.md) · [版本与勘误 · Edition notes](EDITION.md)

**Phase 6C · scope report · 23 December 2026 UTC.** This is a retrospective audit. The files decide neither $\mathrm P=\mathrm{NL}$ nor the nonuniform containment question $\mathrm P\subseteq\mathrm{NL}/\mathrm{poly}$. They give no superpolynomial state lower bound against unrestricted signed programs for a language in P. Every proposed implication below is evaluated using the archived model. A reference to a local lower bound retains its [evidence grade](INDEX.md).

## 1. What the endpoints would require

On a fixed binary input length let a signed directed nondeterministic branching program have a finite state graph and start and accepting vertices. Edges test single literals or constants. A word is accepted if some enabled finite walk connects the terminals. Completeness requires a success on every positive. Soundness prohibits every success on a negative. Remove loops on a successful walk in the graph enabled by that word. With $S$ states there is a successful simple path of length at most $S-1$ whenever there is any successful walk. The deleted portion can change quantities defined on whole walks. Simple paths need not be closed under the replacements used in the papers.

A logspace machine gives a polynomial number of configurations for each length and an effective way of describing them. Arbitrary polynomial-state families on binary words correspond to nonuniform NL/poly under this convention. Duplicate literal edges can be discarded, so a polynomial vertex bound also permits polynomial descriptions. For single-valued GEN use level, bit-cost and answer conventions as in [A](units/A.md). Its cells have multiway answers. RELGEN uses $N^3$ independent bits. Neither an address restriction nor monotonicity of edges is part of the unrestricted model.

An explicit total P problem outside the nonuniform model would establish $\mathrm P\nsubseteq\mathrm{NL}/\mathrm{poly}$ and thus $\mathrm P\ne\mathrm{NL}$. Asking for equality with the advice class would change the question. One advice bit per length already allows the machine to recognize any chosen unary language, including an undecidable one, by checking that the input consists entirely of ones and then using that bit. A uniform separation could be weaker. A uniform NL algorithm for a logspace many-one P-complete language would imply equality. Existence of unstructured small graphs at successive lengths alone would give no such uniform algorithm. These are separate endpoints.

| Type of result | What the archived argument actually excludes | What can remain |
|---|---|---|
| Restricted state lower bound | Small programs satisfying the stated quantifiers of [A](units/A.md), [B](units/B.md), [C](units/C.md), [J](units/J.md) or [K](units/K.md) | Small programs that violate the restriction |
| Cost on actual runs | Cheap successes on a large mass of a specified measure, as in [M](units/M.md) and [N](units/N.md) | Small programs paying the required cost, or no complete small program |
| Reduction lower bound | Short monotone output vectors with the coordinate-size bound in [F](units/F.md) | More expensive preprocessing, a different interface or a signed computation |
| Limitation of a proof | A particular estimate, combination of estimates or normalization, for example [RU](units/RU.md) and [Y](units/Y.md) | Other estimates, other graphs and the original open question |
| Separate machine theorem | Specific space bounds with dips, or two-way machines uniform over arbitrary word lengths, [UF](units/UF.md) and [FR](units/FR.md) | Ordinary logarithmic space and programs for a fixed length |

## 2. The low-cost collapse is circular

For a correct program set
$$
r(B)=\max_{X:f(X)=1}\min_{\pi\text{ accepts }X}|Z(\pi)|,
$$
where $Z$ counts distinct negative coordinates. A tail bound on **existence** of a cheap success is stronger than one on a preselected path, and a statement under one positive distribution is different from an average over all minimal positives. Repetition of a coordinate incurs a single charge here. See [L](units/L.md), [O](units/O.md) and the [projection counterexamples](source/COUNTEREXAMPLES.md).

Assume the local paper proof in M. For each fixed polynomial budget, at large lengths the probability under its common full-closure orbit of any success below a fixed small fraction of $N^3$ is exponentially small for every sound program. For a program that is also complete this gives $r(B)=\Omega(N^3)$. The one-sided formulation has sound examples, including a verifier of one positive certificate. The existence of a small full solver is an independent question.

Let $A$ mean uniform RELGEN membership in NL. Let $B$ mean existence of a correct polynomial-state family with $r=o(N^3)$. Under the cited lower bound $\neg B$, classical logic gives $(A\Rightarrow B)\iff\neg A$. By P-completeness, the latter is the desired separation itself. A transformation whose advertised output is already impossible carries the same burden. Replacing $A$ by nonuniform membership leads instead to the nonuniform question. Merely deriving a restriction on **every** small correct solver can be vacuous. It is unsafe to infer existence from a universal implication.

There are independent negative controls. Odd has a spanning-forest certificate of at most one fewer edge than its number of vertices. It lies in L. Nevertheless the uniform matching law of N forces a quadratic number of distinct zero positions in the graph parameter. P also gives a [total L and shallow monotone circuit example](units/P.md) with linear cost in the number of bits. The [padded construction Q](units/Q.md) targets the deeper monotone version while retaining a near-linear cost, with its padding specified. The [product promise S](units/S.md) has distinct extensions. Its particular simultaneous extension would already settle the equality direction. Neither short certificates nor separate extensions supply the missing normalization theorem.

## 3. Conflict hypergraphs count requirements, not simultaneous memory

On an arbitrary graph walk let $P$ be the positive support and $C=P\cap Z$. Danger is $N\notin\mathrm{Cl}(P)$. A sound graph cannot have such a walk with $C=\varnothing$, since assigning exactly $P$ to one would enable it. Retaining negative tests on $T$ and waiving all others preserves soundness precisely when $T$ meets every dangerous conflict. A missed walk accepts $P$. Conversely a new acceptance on a negative word would have positive support contained in that word and no retained conflict. Completeness is preserved under this relaxation. This argument bounds the cost of the **modified** graph. It does not put an upper bound on the minimum transversal from a low cost of the original graph.

For $S_0=\mathrm{Cl}(P)$ the escape box is $S_0^2\times([N]\setminus S_0)$. Every positive rule, hence every conflict, is outside this box. A conflict may use dormant premises. [R](units/R.md) derives a near-full transversal lower bound under its size conditions, and separately considers local guards, copies, and private conflicts. Assigning a finite control policy to copies changes the graph on which safety must be proved. It must guard all dangerous walks in the copy, including those introduced by the waivers. The same policy needs a success on every positive. A hit on original true successes would test an empty family.

Artificial contradictory branches can change the hypergraph while leaving the computed language unchanged. Even after redundant guards have been minimized, private singleton conflicts and large matching and transversal numbers occur on easy functions. VC dimension, fractional covers and the rectangle tests in the [splice record](source/SPLICE.md) carry their individual hypotheses. None of the measured quantities by itself charges for information that must coexist in **one** state. The counterexamples invalidate those particular charging rules. They do not show that the full relation between closures and compatible suffixes is useless.

## 4. The three distinct address barriers

1. **Compatible arrivals.** A tests every compatible prefix, including a branch that will fail, before the next answer is known. The trial in the proof can stop at an illegal query. A rule only about successful paths supplies no contradiction at that location. See [G](units/G.md) for restricted tables that make late verification cheap.
2. **All successes.** B uses actual addresses on every successful computation of the relevant total input. This is enough to constrain a successful hybrid. On a different family [H](units/H.md) only asks for names in the final generated domain. A union of charges from several failed suffixes is not the charge of one successful route. [I](units/I.md) bounds a normalized mass on a promise. A tiny nonzero legal mass is consistent with that bound.
3. **One success.** J handles one entirely truthful success per positive on a particular set of full Boolean tables. K restricts designated diagonal arguments. The premises still exclude unrestricted guessing and probing. A scan of all four addresses at a binary Boolean gate includes the actual row without identifying it. A lower bound on the number of distinct wrong probes does not force storage of their joint values. The small separator in Di5 is a control.

On fixed width-$w$, height-$H$ stacks a layer sweep and a depth-first schedule yield
$$
 \log_2 S=O(\log(m+2)+\min(H,w)).
$$
The schedule position produces the polynomial factor in [Up3](source/LAYER_UPPER.md). A chain of width one precludes dropping it at every aspect ratio. For balanced stacks the exponent meets the restricted square-root lower bound. Merely increasing the height of those stacks cannot improve that argument. The universal [covering word](units/RU.md) places the same scale on a particular interval-boundary proof even beyond those stacks. It neither evaluates the DAG nor bounds its pebbling price.

[Cook and Mertz, expanded version, §§1.3, 4](https://iuuk.mff.cuni.cz/~iwmertz/papers/cm25.tree_evaluation_is_in_space_lognloglogn.pdf) explicitly use access and recomputation that a true-row model need not allow. The length of a tree expansion can be exponential in the height of a shared DAG. [Henzinger, Pyne and Ragavan, rev.1](https://eccc.weizmann.ac.il/report/2026/022/revision/1/download/#page=1) account separately for recoverable auxiliary space. In a direct ordinary configuration count one retains the current auxiliary contents as well. Restoring initial data at termination alone does not remove that intermediate cost. See the [implementation comparison](source/CATALYTIC.md), including the withdrawn alternative.

## 5. Rereading, ambiguity, rank and cycles

- **Rereads.** [C](units/C.md) has an L algorithm. Its state lower bound shows how expensive avoiding repeated tests is. Eight-piece exchange relies on private data. A second occurrence in another piece can force the omitted bit again. Two-word exchanges need not extend to three words, as shown by [Ca6](source/CUT_CAPACITY.md). [CR](units/CR.md) concerns the graph of occurrences on a walk. A forward scan followed by a reverse scan can have quadratic total span, linear time and bounded occurrence treewidth. None of these quantities is the graph of program states.
- **Unambiguity.** [Hoza, TR26-323, Theorem 1.1](https://eccc.weizmann.ac.il/report/2026/323/download/#page=1) states NL = UL. The scope of this report does not require verification of that preprint. Even granting it, the transformed machine can have different accesses and witnesses. The [OR example](source/AMBIGUITY.md) raises average minimal-input negative cost from zero to at least $(M-1)/2$ under uniqueness. [V](units/V.md) exhibits high internal multiplicity without global ambiguity. Only paths with an actually shared prefix and suffix on the same input can contradict uniqueness. [W](units/W.md), [AD](units/AD.md) and [Z](units/Z.md) quantify the additional profile, adaptive-choice and degree terms.
- **Rank.** [X](units/X.md) needs a partition or odd cover at a specific stage. The sum of low-degree masses is not two independent small-mass statements. A linear-state chain already yields a merged matrix of rank $2^{n-2}$. [Y](units/Y.md) gives limitations of particular partial completions and fixed catalogues. [PJ](units/PJ.md) needs the field and orientation in its representation. Unrestricted state cost is not bounded below by the proposed unqualified merged rank.
- **Cycles.** [CY](units/CY.md) and [FL](units/FL.md) distinguish static cycles, enabled cycles reachable on a negative input and productive cycles on a positive input. The examples force real reuse near linear vertex count. A time expansion of polynomially many vertices is still polynomial. Moreover ordinary communication rank on a partition of $b$ input bits is at most $2^{\lfloor b/2\rfloor}$. The particular logarithmic-rank inversion cannot force a superpolynomial number of vertices. [DG](units/DG.md) concerns the difficulty of computing a coefficient, a different input task.
- **Two-way machines.** [FR](units/FR.md) needs arbitrarily long words per machine. A machine with $s$ states and ceiling $L$ on length can stop after $s(L+2)$ configurations with a clock, using $O(s^2(L+2))$ states. [UF](units/UF.md) uses special sublogarithmic bounds. [TW](units/TW.md) controls a language Hankel matrix under a specified accepting convention. No fixed-length nonuniform state lower bound for a P-complete language follows.

## 6. Missing mathematical content

To extend the state-counting proofs in this archive, one would need a way to charge incompatible continuations **across inputs** to states that cannot be shared. It would have to survive arbitrary rescans, cycles, guessing, negative tests, arbitrary successful addresses and changes of implementation. For a multi-piece argument the missing object is a bound on simultaneously executable replacements, taking full account of overlaps and repeated verification. For a closure argument the missing step is a bound on the joint distinguishability of closure information and possible suffixes at a state, robust to adding irrelevant contradictory routes. For a uniform-only argument effectiveness of the sequence of transition graphs would have to enter essentially. These are descriptions of logical gaps. No lemma asserting any of these properties is recorded as established.

## 中文通俗说明

一台小机器可以反复走同一个路口，换一份输入时也可以继续使用这个路口。研究中已经能证明几类困难，例如有些机器为了得到正确答案必须翻查大量空格，或者在很多地方绕圈。**翻查的次数、需要知道的地址、必须同时记住的信息，是三种不同的量。** 只记录前两种，往往分不出记忆很少但反复翻查的算法。

有几条界限可以明确说清。限制每一步先证明原料可用，限制成功时只读真正需要的一格，或限制不能重读，确实能逼出大量状态。允许一般程序绕过这些规矩以后，目前的证明会失去关键前提。匹配问题的结论则只针对一种压缩方式。另一些例子表明，某些试图把查询数直接换算为状态数的办法会给已知的小程序算出不可能的结果。

还要分清两个问题。允许程序随输入长度各自设计时，目标是判断能否用这样的小程序覆盖 P 里的每个问题。若能证明其中一个 P 问题连这种程序也做不到，才足以沿这条路线推出 P 和 NL 不同。

还要避免一个逻辑圈。若已经证明便宜的程序不可能存在，再要求从“这个问题能用小空间解决”推出“存在便宜的程序”，就要承担原来整个分离问题的证明责任。真正缺少的是说明同一个路口为什么无法同时供许多不同输入复用，或者用另一种方法处理一致算法。这里把这个缺口存档，未继续攻坚。
