# CR　读取次序、出现图与树宽

**Read order, occurrence graphs and treewidth**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F / G

## 研究问题 · Question

把一次计算中每次读取画成一个点，按先后顺序和重复读取连线，所得图可能难以拆成小块。这不等于计算机同时记住了那些内容，它可以忘掉以后再看。

## 待核命题 · Claim for review

对 C 的布尔族，在 Cr2 的规模范围内，除指数小比例的均匀正例，每条成功路径的出现图都满足 $(\operatorname{tw}+1)\log_2(16(S+2))=\Omega(m)$。许多活跃坐标共跨长区间，总跨度达二次量级。

For the Boolean family of C and the size range of Cr2, on all but exponentially few uniform positives every accepting walk has an occurrence graph satisfying $(\operatorname{tw}+1)\log_2(16(S+2))=\Omega(m)$. Many live coordinates share a long interval, giving quadratic total span.

## 证明与材料 · Proofs and supporting text

- [Long intervals and treewidth in accepting computations](../source/CROSSINGS.md)

### 补充材料 · Companion notes

- [布尔时空下界的对抗审核](../source/ONCE_REVIEW.md)

相关单元 · Related units　[C · 布尔语义只读一次的覆盖下界](C.md)

## 反驳入口与适用边界 · Where to challenge the proof

每次出现各占一个顶点。合并为每变量一点时要付重数代价。正向再反向扫描可同时有大跨度和小树宽。记录图不同于程序图。

Weight only first occurrences. Check that each nonexempt variable survives in one component and that the deleted occurrences give at most $2|Z|+1$ runs. Inspect the eight bin capacities and the number of internal-state lists in Cr1.

Each graph vertex represents an occurrence. With a vertex per variable one pays for multiplicity. Treewidth of the reading record is neither treewidth of the program nor work space. A forward and backward scan can have much liveness and bounded treewidth.

## 形式化范围 · Formal scope

无该传递的 Lean 证明。只读一次实验检验前置计数步骤。

No Lean proof of this transfer. The once tests support predecessor counting steps only. No full-width replay of the asymptotic claim is implied.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit CR
~~~

- [once](../source/scripts/audit_once.py) · [结果 · Reference](../source/audit/once_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

The partition proof uses C. Compare [Cook et al., §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.36/LIPIcs.ICALP.2016.36.pdf#page=11) on the single-layer approach. Width of a CNF or an input graph uses another graph.
