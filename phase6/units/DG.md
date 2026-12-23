# DG　对偶连通多项式的系数

**Dual connectivity coefficients**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

两个具体反例 H · H for two encoded examples。分项证据 · Evidence across components　C / F / G / H

## 研究问题 · Question

把 1 当成删去一条边时，小图就能违反两个由样例猜出的规律。求公式里某一项的系数，还能表达两个计数之差。普通连通性判断的难度没有因此改变。

## 待核命题 · Claim for review

带删除位的无环图，其对偶连通多项式可有系数 2，非零支撑加入空集后也可能缺少并上确界。给定图与掩码的指定系数精确计算，在多项式时间保值归约下候选为 GapP 完全。

On acyclic graphs with deletion bits, the dual connectivity polynomial can have coefficient 2 and its nonzero support with the empty set can lack a join. Exact specified-coefficient evaluation is claimed GapP-complete under polynomial-time value-preserving reductions.

## 证明与材料 · Proofs and supporting text

- [Coefficients of dual directed connectivity on acyclic graphs](../source/DUAL_DAG.md)

### 补充材料 · Companion notes

- [Communication rank and reuse of a state](../source/CYCLE_REVIEW.md)

## 反驳入口与适用边界 · Where to challenge the proof

检查从图到路径列表是否完整。已发表的存在位定理仍保留。指定系数的计算与单次连通性判定是不同问题。

Reconstruct the path triples from the two drawings specified by their layer lists. Recheck the missing-join interval including all middle edges. In Dg4 verify the sign, the number of extensions of each satisfying assignment and that the final answer needs no postprocessing.

The original observations concerned tested examples. The original theorems on presence variables survive. Coefficient evaluation takes a graph and a mask, a different problem from a connectivity query.

## 形式化范围 · Formal scope

DualDag 核验显式路径三元列表的表示、抽取和两例反证。图到列表的翻译及 GapP 完全性另审。

DualDag proves extraction, representation and both finite obstructions for the explicit lists of path triples, including existence of a representation. Graph-to-list translation and GapP-completeness remain on paper.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[DualDag](../source/lean/DualDag.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit DG
~~~

- [dual_dag](../source/scripts/audit_dual_dag.py) · [结果 · Reference](../source/audit/dual_dag_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Iraids and Smotrovs, DMTCS 25:2 #22, §6, p.11](https://dmtcs.episciences.org/12772/pdf#page=11) and [Fenner, Fortnow and Kurtz, Prop. 3.5](https://www.cse.sc.edu/~fenner/papers/gaps.pdf).
