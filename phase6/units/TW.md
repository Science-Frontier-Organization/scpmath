# TW　双向无歧义自动机的 Hankel 秩

**Hankel rank of two-way unambiguous automata**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　A / C / F / H

## 研究问题 · Question

把纸带分成两段，用一个表记录每种前段和后段拼起来是否成功。只要字母表固定且至少有两种字符，表的线性独立行数最大值有相同的指数底数 3，无论机器每步只有一种选择，还是允许选择但最多只有一条成功路线。这个等底数结论限于特征零。

## 待核命题 · Claim for review

字母表可随状态数改变时，在任意域上，确定性与无歧义双向自动机的最大 Hankel 秩均由 TW1 的分块公式给出。固定字母表大小 $a\ge2$ 时，任意域有上界 $3^{n+O_a(n^{4/5}\log(n+2))}$。特征零的二元确定性下界为 $3^{n-O(\log(n+2))}$，故两类在固定字母表下均为 $3^{n+o(n)}$。

For arbitrary finite alphabets the deterministic and unambiguous maxima of Hankel rank coincide over each field, with the block formula TW1. For fixed alphabet size $a\ge2$ the upper bound is $3^{n+O_a(n^{4/5}\log(n+2))}$ over any field and the deterministic binary lower bound in characteristic zero is $3^{n-O(\log(n+2))}$.

## 证明与材料 · Proofs and supporting text

- [Crossing records and the Hankel rank of two-way unambiguous automata](../papers/TW_HANKEL.md)
- [Hankel rank at a fixed alphabet size for two-way unambiguous automata](../papers/TW_WINDOW.md)

[对抗核查 · Adversarial checks](../TW_REVIEW.md)

## 反驳入口与适用边界 · Where to challenge the proof

只许单位移动，右端标记接受后无出边。核查每次穿越是否只有一份记录、容斥是否误删返回路径，以及二元构造的状态预算。未给固定字母表的有限精确极值或所有特征的匹配下界，秩上界不构造等价机器。

Check that a computation fixes a unique crossing record, including empty sides. Attack induced matching, uniqueness of the bounded-degree transcript, inclusion-exclusion restricted to through visits, first marks and the binary generator count. See TW_REVIEW for the test ledger.

Unit moves and right-marker acceptance with no exit from the final configuration are specified. Alphabet size in TW1 can grow. Fixed-alphabet exact finite maxima and matching lower bounds over all characteristics are not asserted. Rank alone gives no equivalent unambiguous automaton upper bound.

## 形式化范围 · Formal scope

仅 Window.no_two 与 shared_bound 两条有限引理新增 Lean 核验。分块、转录、编码、秩及渐近界仍为纸证。

Only Phase6C.Window.no_two and Phase6C.Window.shared_bound under explicit hypotheses are new formal checks. Realization, block identity, transcript, coding and asymptotics remain paper arguments. See evidence/tw_clean.json for the separate replay.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[TWWindow](../formal/TWWindow.lean) · [Semantic](../source/lean/Semantic.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit TW
~~~

- [window](../tools/check_tw.py) · [结果 · Reference](../evidence/tw.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Petrov, Petrov and Okhotin, Theorem B and Theorems 1–3](https://arxiv.org/pdf/2312.05909#page=11) supply the deterministic block antecedent and rank calculation. [Geffert and Okhotin, CIAA 2025](https://doi.org/10.1007/978-3-032-02602-6_13) study one-way nondeterministic state cost.
