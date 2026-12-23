# B　只查真实地址的布尔 DAG 求值

**Thrifty evaluation of Boolean DAGs**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

特定整数下界 H，其他结论另审 · H for the stated integer lower bound。分项证据 · Evidence across components　B / C / F / G / H

## 研究问题 · Question

计算图中每一格都有一张表。程序可以猜，但每条成功路线读的都必须是由上游真实结果指定的那一行。在一类长宽相近的图上，读对行所需状态数的对数与顶点数的平方根同阶。这个上限也限制了用同一族图继续加强结论的可能性。

## 待核命题 · Claim for review

对每个充分大的顶点预算 $m$，存在不超过 $m$ 个顶点的连通单输出图，扇入至多二，双前件互异。每个顶点至多给四位。对某个满足 $m<cb^2$ 的整数 $b$，若正确非确定性程序的每条成功计算都只查真实地址，则其状态数大于 $2^b$。平衡分层图的确定性上界在指数阶上匹配。

For every sufficiently large vertex budget $m$ there is a proper connected single-output graph on at most $m$ vertices with distinct predecessors and fan-in at most two. Every correct nondeterministic program whose every successful computation consults only actual Boolean addresses has more than $2^b$ states for some $m<cb^2$. The input has at most four bits per vertex. The balanced stack family has a matching deterministic upper bound in the exponent.

## 证明与材料 · Proofs and supporting text

- [Exponential state complexity for nondeterministic thrifty evaluation of Boolean DAGs](../source/BOOLEAN_DAG_PAPER.md)
- [Fixed stacks admit a matching deterministic upper bound](../source/LAYER_UPPER.md)

### 补充材料 · Companion notes

- [独立档案 B　非确定性 thrifty DAG 求值](../source/B_DAG.md)
- [层叠图上的覆盖序列与单条成功计算](../source/STACK.md)
- [任意读序的区间边界与完整成功路下界](../source/INTERVALS.md)
- [树求值、催化空间和误址计数的精确接口](../source/CATALYTIC.md)

## 反驳入口与适用边界 · Where to challenge the proof

检查从承诺输入到完整函数表的翻译，并区分每条成功路径与至少一条。长链还要计入程序位置，不能把平衡图的上界直接套到任意长宽比或任意图上。

Follow the proof from proper graph through restriction of the full input to constant logical tables. On a splice with fixed endpoint states, check that every physical query remains enabled and that true addresses recover all omitted predecessor bits. Inspect invalid-address entries in the binary simulation. Then compare the layer sweep and depth-first schedules including the schedule location.

The exceptional one-bit algorithm concerns the promise. One legal witness per positive and no restrictions on other successful walks is a different hypothesis. The fixed-stack upper bound has a polynomial prefactor for arbitrary aspect ratios and says nothing about arbitrary DAGs.

## 形式化范围 · Formal scope

FullDag.all_sizes 核验整数下界、图的存在、求值良定义与非空模型。补齐顶点、有效选图、上界及文献对应另审。

FullDag.all_sizes checks the integer state lower bound including existence of the graph, well-defined evaluation and a nonempty model. Bridge.all_sizes contains the promise version. Exact padding, effective spectral choices, the upper bound and interpretation as a literature question are paper claims.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[FullDag](../source/lean/FullDag.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit B
~~~

- [stack](../source/scripts/audit_stack.py) · [结果 · Reference](../source/audit/stack_results.json)
- [reuse](../source/scripts/audit_reuse.py) · [结果 · Reference](../source/audit/reuse_results.json)
- [exchange](../history/1256/scripts/audit_intervals.py) · [结果 · Reference](../history/1256/audit/intervals_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Wehr §5](https://arxiv.org/pdf/1101.2705#page=9) asks about shared DAGs. Compare [Komarath and Sarma, Definition 7](https://arxiv.org/pdf/1301.1425v2#page=6) for the accepting-path convention on trees. The earlier [correction](https://www.cs.toronto.edu/~sacook/homepage/correction_pebbles.pdf) is not a premise of this proof.
