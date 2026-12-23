# CY　反馈与最大通信秩

**Maximum communication rank with feedback**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　A / B / C / F

## 研究问题 · Question

程序图上画了环，某份输入未必能走通它。这里分别研究图上所有的环与否例中实际走得到的环，还算出一类图能产生的最大矩阵秩。把程序按步展开仍只需多项式个状态。

## 待核命题 · Claim for review

在任意域上，有 $m$ 个内部状态、结构环秩至多 $h$ 的程序，其最大拒绝秩为 Cy1 定义的 $U_{m,h}(1)$，最大接受秩再加一。每弧一位的子式阶为 $(n-2)!$。Cs1–3 另按各个负例上实际可达的区域给界。

Over every field the largest rejection rank for $m$ internal states of structural cycle rank at most $h$ is $U_{m,h}(1)$ of Cy1. Acceptance adds one. The one-bit-per-arc minor has order $(n-2)!$. Cs1–3 instead bound rejection rank from the enabled reachable region on each negative input.

## 证明与材料 · Proofs and supporting text

- [How many states can directed cycles save?](../source/CYCLES.md)
- [Which cycles are really available on a rejecting input?](../source/CYCLIC_ACTUAL.md)
- [Communication rank and reuse of a state](../source/CYCLE_REVIEW.md)

## 反驳入口与适用边界 · Where to challenge the proof

规模计顶点，弧数及扇出不限。静态无环的 $\Omega(n\log n)$ 结论已有通信先例。按时间展开仍可保持多项式规模。

Try to force two distinct forbidden masks to merge in the proposed extremizer. In the universal bound count unmerged terms. In Cs try an unreachable cycle sustaining all its own parents and check the rooted determinant and the primeness threshold.

Vertices are charged. Fan-out and the number of arcs are unrestricted. The static acyclic $\Omega(n\log n)$ state consequence already follows from an older communication theorem. A time expansion is polynomial.

## 形式化范围 · Formal scope

Cy 和 Cs 未形式化。DG 的两个例子证明的是系数方面的不同命题。

No Lean proof of Cy or Cs. The two DG examples cover different statements about coefficients.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit CY
~~~

- [cycles](../source/scripts/audit_cycles.py) · [结果 · Reference](../source/audit/cycles_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Hajnal, Maass and Turán, STOC 1988, Thm. 11(a), p.190](https://igi-web.tugraz.at/PDF/38.pdf#page=5) and [Gruber, Def. 1](https://dmtcs.episciences.org/articles/583/download#page=4). The static communication implication is in CYCLE_REVIEW.
