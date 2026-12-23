# MO　单调函数的重复读取障碍

**A monotone read-once obstruction**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F / G

## 研究问题 · Question

对这道加上更多真信息不会变假的题，小程序一般需要重看很多不同位置。可以改造程序让它不重读某一种答案，但另一种答案可能读很多次。两种保证不能直接合并。

## 待核命题 · Claim for review

存在一致 L 中的单调全函数族，其单调深度为 $O(\log^2 N)$。当 $S\le2^{aN}$，除最小重量正例中指数小的比例，每条成功路径都必须重复读取 $\Omega(N)$ 个不同坐标。两个极性分别可以通过多项式开销的变换得到保护。

A monotone total family in uniform L and monotone depth $O(\log^2 N)$ forces $\Omega(N)$ distinct reread coordinates on every accepting walk except for an exponentially small fraction of minimum-weight positives for $S\le2^{aN}$. The two laws in Mo5 are distinct. Separately either polarity alone can be protected by a polynomial-overhead program.

## 证明与材料 · Proofs and supporting text

- [A monotone Boolean function forcing linearly many reread coordinates](../source/MONOTONE_ONCE.md)

相关单元 · Related units　[C · 布尔语义只读一次的覆盖下界](C.md)

## 反驳入口与适用边界 · Where to challenge the proof

区分最小重量和包含极小，注意 Mo5 的两种分布。只保证一个子集抽样器有效。分开保护一种极性不等于同时保护两种，也不能由此直接推出时间超过输入总长。

Test the omission repair for unequal supports, then the random polynomial after holding all but one block fixed. The affine remainder may depend on its coefficients, requiring a union over every remainder. Check the probability loss of conditioning on the chosen weight layer.

Minimum weight is narrower than inclusion minimality. Only one subset sampler is claimed efficient. The repeated-coordinate count here need not give time greater than total input length. The two one-polarity transformations do not preserve both polarities together.

## 形式化范围 · Formal scope

此单调限制没有 Lean 证明。C 是数学前提。有限实验说明了原六位测试遗漏的范围。

No Lean proof for this monotone slice. The earlier C proof is a mathematical dependency only. The finite tests record why a former six-bit test did not exercise the second range.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit MO
~~~

- [monotone_once](../source/scripts/audit_monotone_once.py) · [结果 · Reference](../source/audit/monotone_once_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Cook et al., ICALP 2016](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.36/LIPIcs.ICALP.2016.36.pdf#page=6) and the explicit Boolean construction C are points of comparison. [Read-once parity branching programs](https://arxiv.org/abs/2607.05944) have a different acceptance rule.
