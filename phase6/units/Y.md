# Y　部分矩阵与参考表的障碍

**Partial matrices and reference tables**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F / G

## 研究问题 · Question

有些证明挑选了一批格式很整齐的错误输入。允许查看整张表后，程序直接识别这种格式就能应付它们。对另一种把部分比较结果留空的做法，整张矩阵也会变简单。两条限制都有具体前提，不能据此否定所有偏矩阵办法。

## 待核命题 · Claim for review

单个平移参考族有多项式规模非一致公式。固定轨道上至多三个规范平移允许仿射插值。双侧共同真实掩码的最小补全秩至多为独立集个数。对指定值 $W(D,y)$ 的单侧 $r$ 例外掩码，秩至多为 $\lvert\mathcal K_r\rvert$。

A single translated reference family admits polynomial-size nonuniform formulas. Up to three normalized translates per fixed orbit suffice for an affine interpolation. Two-sided common-actual masks have minimum completion rank at most the number of independent sets. One-sided $r$-exception masks with specified values $W(D,y)$ have rank at most $|\mathcal K_r|$. Large local conflict transversals also occur in small implementations of Q.

## 证明与材料 · Proofs and supporting text

- [Limits of translated reference tables and partial-rank arguments](../papers/Y_MASKS.md)

### 补充材料 · Companion notes

- [双侧补表下，哪些部分矩阵无法保住原有的秩差](../source/MASKS.md)
- [真实地址证明在一般状态下界前遇到的两个障碍](../source/CATALOGUES.md)

相关单元 · Related units　[X · 单比特 XOR 提升与路径、割的联合代价](X.md) · [J · 布尔 DAG 上的一条全程真实地址见证](J.md) · [Q · 同时属于 L 和单调 P 的一个全函数](Q.md)

## 反驳入口与适用边界 · Where to challenge the proof

固定目录对应非一致程序。三类型公式和四类型 P 完全性不能推出类分离。掩码结论只排除给定补全策略。局部冲突横截数很大也可能有小实现。

For each specified pair recompute the set of differing actual gates and recover the other table. Check the latest replaced index in triangular elimination, with triggers kept outside the replaced set. Reproduce the three-vertex counterexample. Compare the bound with the old numerical rank estimate, not an unknown optimal local rank.

Polynomial size for a fixed catalogue is nonuniform. The four-type P-completeness and three-type formula results give no class separation. The mask obstruction neither excludes all partial matrices nor bounds actual optimal rank ratios in general. The RELGEN example is a restriction.

## 形式化范围 · Formal scope

无直接 Lean 证明。小掩码、目录和异常位置恒等式为有限检验，单调例子另用 Q 和 J。

No direct Lean theorem. Small masks, catalogue and exceptional-position identities are finite tests. The monotone example uses Q and J with their unformalized assumptions.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit Y
~~~

- [masks](../source/scripts/audit_masks.py) · [结果 · Reference](../source/audit/masks_results.json)
- [catalogues](../source/scripts/audit_catalogues.py) · [结果 · Reference](../source/audit/catalogues_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

Compare [Razborov, Corollary 2 and the closing discussion](https://people.cs.uchicago.edu/~razborov/files/sub.pdf#page=7). The complete-matrix obstruction and the present specific partial masks require separate arguments.
