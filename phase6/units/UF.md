# UF　特殊空间界下的一致机器

**Uniform small-space consequences with special bounds**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　A / B / C / F

## 研究问题 · Question

用纸上限如果在某些长度格外低，能否允许大量成功路线会影响算得出的语言。必须说明上限约束全部路线，还是每份正例只要求一条省纸路线。通常的双对数和对数空间问题依然未定于此。

## 待核命题 · Claim for review

对 Uf1 定义的特殊函数 $s_0,s_g$，两种空间约定下均有 $\mathcal A\subsetneq\mathcal F\subsetneq\mathcal N$ 及文中所述的补封闭失败。对非降阶梯函数 $t$，上述结论只用于弱空间；强空间情形为正则。

For the specially defined $s_0,s_g$ the draft gives $\mathcal A\subsetneq\mathcal F\subsetneq\mathcal N$ and failure of closure under complement in each of two space conventions. For the nondecreasing staircase $t$ it gives those conclusions in weak space only, with strong space regular.

## 证明与材料 · Proofs and supporting text

- [Uniform machines obtained from two-way state bounds](../source/NONMONOTONE_SPACE.md)

相关单元 · Related units　[FR · 双向非确定性自动机的有效循环](FR.md)

## 反驳入口与适用边界 · Where to challenge the proof

检查负例上的量词。这些函数在某些长度低于通常的双对数尺度。结论不涵盖一般双对数空间、对数空间或无约束分支程序。

Check U1 for the injection on accepting lists, including expensive ones and words where no low-space witness may exist. Recompute the simultaneous selector and length conditions of Uf5–6. A free length register or a work cutoff depending on the tested word can invalidate the simulation.

These functions have dips relative to double logarithm. The usual double-logarithmic space, ordinary logspace and unrestricted branching program questions are untouched. The classes and the quantifiers on negative inputs are those of Uf1.

## 形式化范围 · Formal scope

一致性传递未形式化。FR 的有限引理本身不足以推出这里的结论。

No Lean proof of the uniform transfer. The finite_runs test includes finite bracket cases. FR formal lemmas do not imply this conclusion alone.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit UF
~~~

- [finite_runs](../source/scripts/audit_finite_runs.py) · [结果 · Reference](../source/audit/finite_runs_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Liśkiewicz and Reischuk, TR95-005, pp.2–5](https://eccc.weizmann.ac.il/report/1995/005/download/#page=2) use another range of bounds. Compare [Geffert, 1991](https://epubs.siam.org/doi/10.1137/0220031), FR and its external order theorem.
