# X　单比特 XOR 提升与路径、割的联合代价

**One-bit XOR lifting and simultaneous path and cut costs**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　A / B / C / F / G

## 研究问题 · Question

两个人各拿一份计算记录，要精确找到一处来料相同、结果却不同的位置。某些图上需要交换很多信息。这个证明还量化了程序如何应付任意填写的空白格。但只靠一个矩阵的秩推算机器大小会失败，一条简单链就能反驳。

## 待核命题 · Claim for review

对次数 $d>0$ 的子立方体覆盖对应的 XOR 搜索，若以 $L$ 个合法矩形作划分或奇数重覆盖，则 $(\lvert U\rvert+\lvert V\rvert-2^n)_+\le 2L\sum_{i\le(n-d)/2}\binom ni$。在一致性搜索上给出覆盖和单调深度界，以及低次数路径与割所占比例之和的界。

For XOR search on a subcube cover of degree $d>0$, any partition or odd cover by $L$ valid rectangles satisfies $(|U|+|V|-2^n)_+\le 2L\sum_{i\le(n-d)/2}\binom ni$. Applied to agreement search, this bounds exact coverage, monotone depth and the sum of low-degree path and cut fractions. A separate weighted identity gives a merged-rank requirement.

## 证明与材料 · Proofs and supporting text

- [One-bit XOR search, partial coverage and paired path and cut certificates](../papers/X_LIFT.md)

### 补充材料 · Companion notes

- [一位相等部件的秩界与布尔真地址](../source/XOR_LIFT.md)
- [普通带符号程序的路、割与两侧代价](../source/XOR_CUTS.md)
- [离散子序列直接传递的区间引理](../source/ANCHORS.md)
- [随机保留顶点后可布置提升卵石搜索的有向图](../source/ROUTING.md)
- [A local pebbling lemma using private binary trees](../source/PORT_PEBBLING.md)

## 反驳入口与适用边界 · Where to challenge the proof

有向前向穿越未必是奇数次。联合界不能拆成两个独立的边缘结论。线性状态的链也能有 $2^{n-2}$ 的合并秩。

Verify the full-rank matrix squares to identity in characteristic two. Check the subcube degree after restricting the sink, and that each transcript fixes the actual conflict rectangle before entrywise multiplication. On a chain compute the source contribution for arbitrary coordinated fillings and nonzero positive weights.

The odd multiplicity condition is essential. Directed forward crossings need not be odd. Uniform low raw rank as a function of states is refuted by a linear-state chain with rank $2^{n-2}$. The path and cut result bounds a sum of fractions, not both marginals separately.

## 形式化范围 · Formal scope

提升和两条秩不等式无直接 Lean 证明。有限检验覆盖指定的卵石价格、次数、对合与割。

No direct Lean proof of the lift or either rank inequality. The XOR audit compares finite reversible prices, degrees, involutions, coordinated fillings and cuts.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit X
~~~

- [xor](../source/scripts/audit_xor.py) · [结果 · Reference](../source/audit/xor_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[KRW composition via lifting, pp. 16–17](https://jakobnordstrom.se/docs/publications/KRWcomposition_CompCplx.pdf#page=16) and [TR19-186 rev. 4](https://eccc.weizmann.ac.il/report/2019/186/revision/4/download/) predate the involution, rank and reversible-price ingredients. A different gadget or loss in the parameters matters.
