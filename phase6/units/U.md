# U　强制探测与同时切割的局限

**Forcing tests and limitations of simultaneous cuts**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　B / C / F / G

## 研究问题 · Question

程序要查许多张表，可以花记忆存地址，也可以反复读计算地址所需的信息，或者多查数据格。这里限制的是这些资源怎样互换。只拿两条路线试着交换片段，即使次次都出错，换三条也可能出现错误放行。

## 待核命题 · Claim for review

在文中全一数据的显式地址问题上，若状态位至多 $(\alpha/16)j\log m$，同时满足源读取次数不超过充分小常数乘 $nm/j$、额外不同探测数至多 $m^{2-\alpha}$ 的成功路径，其存在概率至多 $2^{-(\alpha/2)j\log m}$。固定族的平衡双词切割检验另允许码率一。

For the stated explicit address problem on all-one data, at most $(\alpha/16)j\log m$ state bits give probability at most $2^{-(\alpha/2)j\log m}$ of a successful walk with both $O_\alpha(nm/j)$ source reads at sufficiently small constant and at most $m^{2-\alpha}$ distinct extra probes. A fixed family of balanced two-word cut tests permits rate one.

## 证明与材料 · Proofs and supporting text

- [Forced segments, address probes and the limits of two-word cuts](../papers/U_FORCING.md)

### 补充材料 · Companion notes

- [强制子路与寻址表的普通非确定性时空权衡](../source/FORCING.md)
- [同时固定多种平衡切口仍可失效](../source/CUT_CAPACITY.md)

相关单元 · Related units　[C · 布尔语义只读一次的覆盖下界](C.md) · [S · 单调承诺问题与不相容的全域扩展](S.md)

## 反驳入口与适用边界 · Where to challenge the proof

稠密输入包含 $m^3$ 个数据单元。扫描整张数据表可避开只计算源读取的下界。通过双词检验的染色未必能实现小程序。

Try to reconstruct a segment with the same endpoints and different source probes. The sampling set must be drawn after the selected witness. Verify simultaneous rank for every table subset and count data cells only once globally. Test three-word mixing even when every two-word splice is contradictory.

The total input contains $m^3$ data cells in the dense instance. Scanning all data can evade a source-only bound. The local-address graph existence and the explicit dense map have different uniformity guarantees. A coloring satisfying two-word tests need not implement a program.

## 形式化范围 · Formal scope

无 Lean 证明。有限见证、低阶秩和混合拼接只检验小实例。

No Lean proof. Finite witnesses, low-order rank and mixed-splice checks test only small cases.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit U
~~~

- [forcing](../source/scripts/audit_forcing.py) · [结果 · Reference](../source/audit/forcing_results.json)
- [cut_capacity](../source/scripts/audit_cut_capacity.py) · [结果 · Reference](../source/audit/cut_capacity_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Gargano–Körner–Vaccaro](https://doi.org/10.1016/0097-3165(94)90108-2) and the [fixed-type formula, Theorem 13](https://www.renyi.hu/~simonyi/permcapori.pdf#page=10) cover the capacity input. Compare [Cook et al., §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.36/LIPIcs.ICALP.2016.36.pdf#page=11). The source/data tradeoff is separately graded.
