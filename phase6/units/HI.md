# HI　树历史与预言机深度的计费

**Accounting for tree history and oracle depth**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　A / B / C / E

## 研究问题 · Question

把一张已经算好的关系表当成现成资料，可以省去许多步骤。要评价整个算法，还必须算上制作表格的过程。这里同时说明了一个树形例子，单个状态很容易得到，两个状态能否在同样形状的树上出现却取决于整个生成过程。

## 待核命题 · Claim for review

在指定的对数空间一致、预言机单层计费模型中，$A_k$ 包含于深度 $O(k\log n)$ 的半无界电路、$O(k\log n)$ 的非确定性空间和 $O(k\log^2 n)$ 的确定性空间。关系版同形状态对检验实现最小生成与单标记摘要二分。

In the declared logspace-uniform unit-depth oracle model $A_k$ lies in semi-unbounded depth $O(k\log n)$, nondeterministic space $O(k\log n)$ and deterministic space $O(k\log^2 n)$. The relational same-shape pair test realizes least generation and a one-mark summary dichotomy.

## 证明与材料 · Proofs and supporting text

- [Accounting conventions for tree histories and reachability gates](../papers/HI_SCOPE.md)

### 补充材料 · Companion notes

- [对 Phase 5 与 6A 的电路计费复核](../source/HIERARCHY.md)
- [原路线 A、B 的独立核验及回到 SCPmath](../source/APPLICATIONS.md)

相关单元 · Related units　[L · 稀疏投影、清零与共同困难分布](L.md) · [M · 生成关系上的线性负查询代价](M.md)

## 反驳入口与适用边界 · Where to challenge the proof

核对可达门及一致性定义。树切片使用增长字母表和一个标记。没有将不同计费约定视为相同。第五阶段的分支阶数及摘要结论保留原范围。

Check both polarities from the first layer and reject any attempted simulation of complement by positive edges alone. Check the exact tree transition table, right-side marks, and the fixed skeleton when the target is absent. Inlining must count all original negative tests including recomputation.

No equality of charging conventions is used. The uniform nondeterministic bound concerns the stated reachability-gate model. The tree slice uses a growing alphabet and budget one. Previous order and summary claims keep their Phase 5 scope.

## 形式化范围 · Formal scope

第五阶段的 TreePair、TreeGen、TreeIndex 是前件。它们没有核验此关系替换、预言机类包含或一般历史结论。

The archived Phase 5 single-valued TreePair, TreeGen and TreeIndex files are predecessors. Their Lean statements do not prove this relational replacement, the oracle class inclusions or the global history results.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit HI
~~~

- [base](../source/scripts/audit.py) · [结果 · Reference](../source/audit/results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Aehlig–Cook–Nguyen](https://www.cs.utoronto.ca/~pnguyen/studies/rel-web.pdf#page=2) discuss differing oracle conventions. [Limaye et al., TR06-009](https://eccc.weizmann.ac.il/report/2006/009/download/#page=20) record the LOGCFL slicing identity. Phase 5 files 05h, 05m and 05n define the local predecessor model.
