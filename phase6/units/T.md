# T　曲面上的并行单调求值

**Parallel evaluation on surfaces**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　A / B / C / F / G

## 研究问题 · Question

把内部连线画在洞很少的曲面上，若计算只用单调操作，就有机会把许多步合并成较少的并行轮次。这里限制的是程序内部的连线。即使数据里描述的图很简单，程序本身的连线仍可能复杂。

## 待核命题 · Claim for review

固定欧拉亏格为 $h$ 的无环单调布线，即使局部数据可放在任意位置，也有多项式规模、二输入单调深度 $O((1+h)\log^4(m+2))$ 的同时求值构造。若给出嵌入且亏格为多对数，可在普通一致 NC 中求值。输入面数有界时另有定向覆盖归约。

For fixed acyclic monotone wiring of Euler genus $h$, simultaneous binary monotone depth $O((1+h)\log^4(m+2))$ with polynomial size, including local data at unrestricted sites. A supplied map of polylogarithmic Euler genus permits ordinary uniform NC evaluation. Bounded input faces give a separate orientation-cover reduction.

## 证明与材料 · Proofs and supporting text

- [单调电路在曲面上的并行化](../source/SURFACE.md)
- [Surface evaluation, polarity layers and a common-source search](../papers/T_APPLICATIONS.md)
- [A planar parity candidate for §6.3 and a depth obstruction](../source/PUNCTURES.md)

### 补充材料 · Companion notes

- [曲面计算的归约、下界与限度](../source/SURFACE_APPLICATIONS.md)

相关单元 · Related units　[L · 稀疏投影、清零与共同困难分布](L.md) · [M · 生成关系上的线性负查询代价](M.md)

## 反驳入口与适用边界 · Where to challenge the proof

区分给出嵌入和搜索嵌入。描述位可以取反，局部参数不能隐藏免费子计算。没有得到任意输入面数的 LogDCFL 结论。

Follow a forced zero between two selected sites. Check the same old proof is attached at most once, cyclic ordering at a regular event, centers on repeated face corners, the two-row collapse and broadcast, and the genus sum after recursive contraction. Deleting the new star can leave several faces. The punctured-plane example separates a single connected witness from an annular one.

Uniform evaluation can negate description bits. Arbitrary hidden subcomputations cannot count as free local parameters. No unbounded-face LogDCFL result is claimed. Without a supplied map, the cited embedding search is used only at fixed genus.

## 形式化范围 · Formal scope

无 Lean 证明。区间、曲面检验只覆盖局部次序、守卫、分隔、定向和若干反例。

No Lean proof. Finite interval and surface checks cover local orders, guards, separator data, orientation and counterexamples. They do not implement or verify the entire uniform construction.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit T
~~~

- [surface](../source/scripts/audit_surface.py) · [结果 · Reference](../source/audit/surface_results.json)
- [intervals](../source/scripts/audit_intervals.py) · [结果 · Reference](../source/audit/intervals_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Datta–Gupta, TR22-147 rev.3, Theorem 1 and §4](https://eccc.weizmann.ac.il/report/2022/147/revision/3/download/#page=3), [Limaye–Mahajan–Sarma](https://www.imsc.res.in/~meena/papers/mpcvp-jl.pdf) and [Dujmović–Morin–Wood, Theorem 12](https://users.monash.edu/~davidwo/papers/LayeredSeparator.pdf#page=12) are direct comparison points.
