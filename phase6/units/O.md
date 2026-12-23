# O　典型极小证书、歧义与平均成本

**Typical minimal witnesses, ambiguity and mean cost**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　B / C / F / G

## 研究问题 · Question

若平均对象从所有配对改成所有不可再删边的合格图，结论会反过来。许多可选的成功路线能使第二种平均代价趋近零。把成功路线限制到很少时，这个好处又消失了。路线总数和程序存储的状态数是两种量。

## 待核命题 · Claim for review

按文中各问题的 $d$ 和 $M$，在歧义至多 $K$ 且不限规模时，关系生成、Odd 和匹配在带标号极小正例均匀分布下的最优 $d+\bar r$ 为 $\Theta(d+MK^{-1/d})$。在均匀生成问题中，若 $k=K^{1/d}=o(N^2)$，则 $\liminf k\bar r/N^3\ge 4/e^3$。即使在均匀匹配上代价为线性，对 Odd 的所有带标号极小正例取平均，多项式规模程序仍可对每个固定 $A$ 达到 $O_A((\log n)^{-A})$。

At ambiguity at most $K$, unrestricted size, and the labeled minimal law, the optimum of $d+\bar r$ for relational generation, Odd or matching has order $d+MK^{-1/d}$. For uniform generation, $\liminf k\bar r/N^3\ge 4/e^3$ when $k=K^{1/d}=o(N^2)$. Polynomial-size programs for Odd can have mean $O_A((\log n)^{-A})$ for each fixed $A$, despite linear matching cost.

## 证明与材料 · Proofs and supporting text

- [Average negation width, ambiguity and the sampling law](../papers/O_AVERAGE.md)

### 补充材料 · Companion notes

- [极小正例上歧义度与负查询的紧权衡](../source/AMBIGUITY.md)
- [极小生成关系的均匀分布、抽样与常数](../source/UNIFORM.md)
- [同一个困难匹配分布，两个相反的平均否定宽度结论](../source/AVERAGE.md)

相关单元 · Related units　[L · 稀疏投影、清零与共同困难分布](L.md) · [N · 普通图与二分图上的 Odd](N.md)

## 反驳入口与适用边界 · Where to challenge the proof

按每个输入计算歧义，核对极小证书所选路径能否重合。Odd 的完美匹配仅是全部极小正例的一部分。歧义上界的构造可能需要指数规模。

Check whether paths selected on different minimal inputs are distinct before product sampling. Reverse the two forest mergers, retaining choice multiplicity. Try to skip a true adjacency outside the first anchor component. Check that the same Toeplitz coloring is retained and all vertices are charged exactly once. Distinguish relaxed from compacted trees.

The ambiguity upper construction can be exponential in size. Mean is over labeled prime implicants. Match uses the matching law for all of them, Odd only for a subset. No claim puts Match in NL, gives a sharp leading constant, or lower-bounds general state count.

## 形式化范围 · Formal scope

无整体 Lean 证明。N 的收缩引理不能代替计数与均值推导。

No end-to-end Lean proof. Contraction facts in N are insufficient for enumeration, the ambiguity inequality, or the two anchor tests.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit O
~~~

- [average](../source/scripts/audit_average.py) · [结果 · Reference](../source/audit/average_results.json)
- [uniform](../source/scripts/audit_uniform.py) · [结果 · Reference](../source/audit/uniform_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Jukna–Lingas, Definitions 1.2–1.3 and §7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol126-stacs2019/LIPIcs.STACS.2019.41/LIPIcs.STACS.2019.41.pdf#page=3) define the width measures. [Elvey Price, Fang and Wallner, Theorem 1.1](https://arxiv.org/pdf/1908.11181v3#page=2) supplies the asymptotic count of relaxed trees.
