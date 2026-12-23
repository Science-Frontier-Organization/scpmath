# FL　真实输入上的有效环与有界环流

**Productive cycles and bounded circulations**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F

## 研究问题 · Question

给所有通路安排整数流量，要求每个路口流入流出相等。数一数有多少种安排，只取奇偶性。这样能证明，节省状态的程序在某个正例和另一个否例上都得真正用到许多能绕圈的路口。

## 待核命题 · Claim for review

对任一指定正负侧，若每个相应输入区域内属于维数大于 $d$ 的环类的顶点至多 $c$ 个，则非零矩阵 $M$ 满足 $\log_2\operatorname{rank}_{\mathbb F_2} M\le O(S\log(d+1)+c\log(S+1))$。线性状态可达性程序在正、负侧各有一个输入迫使大量此类顶点出现。

For either sign, if at most $c$ vertices belong to cycle classes of dimension $>d$ on each actual input region of that sign then $\log_2\operatorname{rank}_{\mathbb F_2}M\le O(S\log(d+1)+c\log(S+1))$ for nonzero M. Linear-state reachability forces many such vertices on one input of each sign for a polynomial threshold.

## 证明与材料 · Proofs and supporting text

- [What a small directed program must do on real inputs](../source/CIRCULATIONS.md)

### 补充材料 · Companion notes

- [Communication rank and reuse of a state](../source/CYCLE_REVIEW.md)

相关单元 · Related units　[CY · 反馈与最大通信秩](CY.md)

## 反驳入口与适用边界 · Where to challenge the proof

只有同一方的平行弧可合并。秩论证用特征二。正侧能通向接受的区域与负侧可达区域不同，顶点可能分属多个分量。

Use two cycles sharing a return edge. Replacing integer balance by binary balance, using $q=\rho$ in the parity lemma or bounding every candidate closed set by the promise invalidates the test. Check the order of the two summations in Fl4.

Parallel arcs merge only within a party. The bounded-flow rank argument is in characteristic two. The productive region for positive words differs from the reachable one on negative words. The vertices can lie in several components.

## 形式化范围 · Formal scope

无 Lean 证明。枚举只核对特定系数、流量和删除实例。

No Lean proof. Finite coefficient, flow and deletion tests check only the specified instances.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit FL
~~~

- [circulations](../source/scripts/audit_circulations.py) · [结果 · Reference](../source/audit/circulations_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Beck and Robins, Thms. 3.8 and 4.1](https://matthbeck.github.io/papers/ccd.pdf#page=106) for the lattice count. Fl3 also gives an elementary proof. The input lower minor is Cy5.
