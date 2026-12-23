# V　线性时间见证的内部支持数

**Internal support counts for linear-time witnesses**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　A / C / F / G

## 研究问题 · Question

同一对中间状态之间，可能有大量读取位置不同的路线。若还要求完整计算很短，限制这种内部多样性就会迫使状态数增加。即便最终成功路线只有一条，中段也可能有很多走法。

## 待核命题 · Claim for review

对文中属于 L 的 $3n$ 位奇偶与 Hankel 函数，在 Sm1 参数下，有合格短见证的均匀正例质量至多 $2^{-2d}(1+S^{p+1}\mathbb E[K^p])$，$K$ 计一对状态间不同的内部可行支持。

For the stated $3n$-bit parity and Hankel function in L, the uniform-positive mass of qualifying short walks is at most $2^{-2d}(1+S^{p+1}\mathbb E[K^p])$ with the parameters in Sm1. Here $K$ counts distinct internally feasible supports at a pair of states.

## 证明与材料 · Proofs and supporting text

- [Short accepting walks force many compatible tests between internal states](../source/STEMS.md)

相关单元 · Related units　[C · 布尔语义只读一次的覆盖下界](C.md)

## 反驳入口与适用边界 · Where to challenge the proof

期望按正例计算，取 $p$ 阶矩。全局接受无歧义仍允许内部多重性很高。短片段也可重复读取。

Verify the rank estimate over every submatrix size in range, recovery with repeated data coordinates and the order of the exterior records. In the nearby-input refinement check the extra upper bound on the hidden sets. Count supports on positive inputs even at pairs that cannot lie on a complete accepting walk there.

The moment is on positives and is of order $p$. Global acceptance uniqueness permits high internal multiplicity. A low-moment hypothesis is a genuine restriction. A short piece can have many repeated tests.

## 形式化范围 · Formal scope

无 Lean 证明。有限配色、支持恢复和秩实验达不到渐近参数门槛。

No Lean proof. Finite colors, support recovery and rank experiments do not reach the enormous asymptotic parameter cutoff.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit V
~~~

- [stems](../source/scripts/audit_stems.py) · [结果 · Reference](../source/audit/stems_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Beame, Saks, Sun and Vee, §§4 and 6, Lemma 6.4 and proof of Corollary 6.5](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=29) supply the rank and earlier coloring method. [Ajtai, §§2–3](https://theoryofcomputing.org/articles/v001a008/v001a008.pdf#page=8) supplies the quadratic function design.
