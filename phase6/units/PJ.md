# PJ　有向文字程序的仿射可行性

**Affine feasibility for directed literal programs**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　B / C / G

## 研究问题 · Question

把程序能走通的路线写成一组方程，可以免去逐步复制状态。换成只允许很少几种数的算法，方程的大小可能明显变化。还要检查方程有非零解究竟代表接受还是拒绝。

## 待核命题 · Claim for review

在 PJ1 的域条件下，预解式给出维数 $2S+1$ 的局部仿射可行性表示。非常数函数的特征代价为 $\min(m_K(f),m_K(1-f))$。在 $\mathbb F_{p^a}$ 上，OR 的代价为 $\lceil n/(a(p-1))\rceil$。

The resolvent gives local affine feasibility in dimension $2S+1$ with the field provision of PJ1. For nonconstant functions the feature cost is $\min(m_K(f),m_K(1-f))$. For $\mathbb F_{p^a}$ the OR cost is $\lceil n/(a(p-1))\rceil$.

## 证明与材料 · Proofs and supporting text

- [Affine feasibility and two-sided features for directed literal programs](../papers/PJ_LINEAR.md)

### 补充材料 · Companion notes

- [普通带符号程序的路、割与两侧代价](../source/XOR_CUTS.md)

相关单元 · Related units　[CY · 反馈与最大通信秩](CY.md)

## 反驳入口与适用边界 · Where to challenge the proof

PJ2 的齐次非零交编码拒绝。原朴素齐次化已撤回。最大矩阵维数、向量总数和普通秩是不同成本，域的条件不可省。

Try to make the acceptance normalization homogeneous and test a negative input. Check both one-sided inverses after basis compression. Use distinct weights on parallel edges and compare a tiny fixed field to the rational function extension.

Homogeneous nonzero intersection in PJ2 encodes rejection. A naive homogenization has been withdrawn. Maximum matrix dimension, total vector count and ordinary rank are separate costs. No unconditional state lower bound is inferred from large feature cost over a disallowed field.

## 形式化范围 · Formal scope

没有 PJ 的 Lean 证明或直接实验。环实验只检查 PJ2 引用的 Cy5 子式。

No PJ Lean proof or direct experiment. The cycles check concerns only the Cy5 lower minor used in PJ2.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit PJ
~~~

- [cycles](../source/scripts/audit_cycles.py) · [结果 · Reference](../source/audit/cycles_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Dinesh et al., Thm. 2.1 and Prop. 2.2](https://arxiv.org/pdf/1604.07200#page=4) on deterministic projective dimension and [Jeffery, Lemma 4.6](https://theoryofcomputing.org/articles/v018a011/v018a011.pdf#page=27) on span-program bounds.
