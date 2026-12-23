# FR　双向非确定性自动机的有效循环

**Productive loops of two-way nondeterministic automata**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　A / C / F / H

## 研究问题 · Question

有一条短的成功路线，不保证机器总共只有有限条成功路线。在任意长度的纸带上都要正确时，消除成功前可以反复走的环，可能需要指数多的状态。

## 待核命题 · Claim for review

存在由 $O(h)$ 状态双向非确定性自动机识别的二元语言族。对状态数同时低于 Fr1 两个阈值的任一等价机器，都存在非空词 $w$，使充分大的每个 $w^N$ 各自有无穷多条接受运行。要求每个输入只有有限条成功运行，因而需 $2^{\Omega(h)}$ 个状态。

There are binary languages with $O(h)$-state two-way nondeterministic automata for which every equivalent 2NFA below both thresholds of Fr1 has some nonempty $w$ such that all sufficiently large powers $w^N$ individually have infinitely many accepting runs. Finitely many per input therefore costs $2^{\Omega(h)}$ states.

## 证明与材料 · Proofs and supporting text

- [Infinite multiplicity on a single periodic input family](../source/FINITE_RUNS.md)
- [Fr   second proof, explicit length bound and adversarial audit](../source/FINITE_RUNS_REVIEW.md)

## 反驳入口与适用边界 · Where to challenge the proof

同一台机器处理所有词长。没有多项式见证长度保证。首次终态序列也能重复配置。限制最短运行或只给有限词长范围会改变结论。

Track the order-reversing implication for the comparable switch. Attempt a premature first success or a return through the wrong port. The displacement walk must be executable far from both endmarkers, and repeating it must give distinct first-final lists.

A single machine must work at all word lengths. No polynomial ceiling on the witnesses is available. A first-final list can repeat a configuration. Bounding shortest runs or fixing a finite length range changes the conclusion.

## 形式化范围 · Formal scope

FiniteRuns.periodic_bound、Sandwich.equalize 和 BlankSlot.blank_slot 核验三个有限步骤。翻译、编码、长度与外部定理另审。

FiniteRuns.periodic_bound checks the abstract disjoint-visit inequality, Sandwich.equalize the ordered-monoid step and BlankSlot.blank_slot an alternative finite step. The code, translation, absence of insertions, lengths and external theorem remain independent obligations.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[FiniteRuns](../source/lean/FiniteRuns.lean) · [Sandwich](../source/lean/Sandwich.lean) · [BlankSlot](../source/lean/BlankSlot.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit FR
~~~

- [finite_runs](../source/scripts/audit_finite_runs.py) · [结果 · Reference](../source/audit/finite_runs_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[OpenAI, 25 Sep 2026, Thm. 2.1, p.4](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/An-exponential-state-lower-bound-for-two-way-nondeterministic-complementation-September-25-2026/paper.pdf#page=4) is imported. [D'Ambrosio, v1, Thm. 1](https://hexagonmath.org/pdf/2612.05464v1#page=2) provides the earlier periodic exponential multiplicity and coding idea.
