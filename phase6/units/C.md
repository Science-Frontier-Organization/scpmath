# C　布尔语义只读一次的覆盖下界

**Boolean semantic read-once programs**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

指定整数覆盖界 H，其他结论另审 · H for the stated integer coverage bound。分项证据 · Evidence across components　C / F / H

## 研究问题 · Question

每个真输入只要能找到一条读数据时不回头的成功路线，程序就得有指数多种状态。证明把一条路线分成八段，再检查哪些段可以交换。允许任意重读时，同一个问题可以用很少的工作记忆计算。

## 待核命题 · Claim for review

存在显式全布尔函数族和常数 $M$，在所有充分大总位长 $N$ 上，状态数至多 $2^{\lfloor N/M\rfloor}$ 的可靠有向程序，用每个数据位至多读一次的接受见证最多覆盖均匀正例的 $2^{-\lfloor N/M\rfloor}$。辅助位可重读。另有一致 L 算法。

For an explicit total Boolean family at every sufficiently large total bit length $N$, any sound directed program with at most $2^{\lfloor N/M\rfloor}$ states covers at most a $2^{-\lfloor N/M\rfloor}$ fraction of uniform positives by walks reading each data bit at most once. $M$ is a fixed absolute constant. Auxiliary bits may be reread. The family is in L by a separate algorithm.

## 证明与材料 · Proofs and supporting text

- [A Boolean branching program lower bound with a linear allowance of reread variables](../source/BOOLEAN_ONCE_PAPER.md)
- [A shift-based Boolean function for semantic read-once lower bounds](../source/BOOLEAN_EXPLICIT.md)

### 补充材料 · Companion notes

- [独立档案 C　布尔语义只读一次非确定性分支程序](../source/C_BOOLEAN.md)
- [布尔时空下界的对抗审核](../source/ONCE_REVIEW.md)
- [无需实数的八段参数换算](../source/RATE_PLAN.md)

## 反驳入口与适用边界 · Where to challenge the proof

固定分段与拼接次序，检查同一个数据位是否在别段被再次强制。覆盖只要求存在一条合规路径。原书的全体相容成功路径要求更强。允许一般重读时有小程序。

Write down all eight segment endpoints. Check that a hybrid walk is executable on a single input and only soundness is used after exchange. Audit the private certificate multiplicity and the binary shift interpolation rank. Count every coefficient, closing bit and pad in $N$ before applying the floor.

Semantic read-once in the book imposes the condition on every consistent accepting path. The local coverage estimate needs only one such witness. The family itself has small general programs. A constant-fraction reread variant is a paper extension.

## 形式化范围 · Formal scope

Ports.all_lengths 核验坐标、正域非空和全长整数覆盖式。L 资源分析、有限域替代构造、重读和树宽外推不在该定理内。

Ports.all_lengths proves the explicit all-length finite coverage inequality and state bound, including coordinates and nonempty positives. Standard L and circuit resource translations, the other field construction, the reread and treewidth papers are outside this theorem.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[Ports](../source/lean/Ports.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit C
~~~

- [once](../source/scripts/audit_once.py) · [结果 · Reference](../source/audit/once_results.json)
- [shift](../source/scripts/audit_shift.py) · [结果 · Reference](../source/audit/shift_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Jukna, Research Problem 16.12](https://web.vu.lt/mif/s.jukna/boolean/probl16-12.pdf) and the [author's clarification](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html) specify the Boolean domain. [CEMP, ICALP 2016](https://doi.org/10.4230/LIPIcs.ICALP.2016.36) is a ternary precursor.
