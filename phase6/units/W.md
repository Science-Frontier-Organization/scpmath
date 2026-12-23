# W　读取次数分布与一阶矩

**Reading profiles and first moments**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F

## 研究问题 · Question

把每条路线读过哪些位置以及读过几次分别记下。若小程序经常很快成功，记录的种类和不同中段能够重用的程度就不能同时很低。平均时还要计入本来应该拒绝的输入。

## 待核命题 · Claim for review

Pr2 给出 $\lvert W\rvert/2^n\le 2^{p+1}S^{p-1}T r^{1/p}2^{-t}\mathbb E K$。$T$ 统计带权读取轮廓，期望按整个数据立方体取。Pr3–4 转到正例分布后，给出对所有固定 $k$ 适用的同一个显式 L 函数族。

The first-moment estimate Pr2 bounds $|W|/2^n$ by $2^{p+1} S^{p-1}T r^{1/p}2^{-t}\mathbb E K$. Here $T$ counts weighted reading profiles and the expectation uses the full data cube. Pr3–4 give one explicit L family for all fixed $k$ after conversion to the positive law.

## 证明与材料 · Proofs and supporting text

- [State reuse, first moments and vectors of reading counts](../source/PROFILES.md)

相关单元 · Related units　[C · 布尔语义只读一次的覆盖下界](C.md)

## 反驳入口与适用边界 · Where to challenge the proof

计重数和计不同支持可得不同记录数。每位最多读 $k$ 次仍可能有很多轮廓。检查与 V 的概率空间差异，不能推广到任意多项式长度。

Test the radius-$t$ incidence count with repeated cubes and disjoint centers. Check that positive weights occur exactly on the support and are fixed per record. After subtracting exterior weights, a zero must mean absence. Include the auxiliary-bit and positive-density losses.

Counting multiplicities rather than supports can increase the record count. A read-$k$ bound does not force few profiles. The first moment changes the reference measure relative to Sm. No inference to general polynomial-length witnesses follows.

## 形式化范围 · Formal scope

无 Lean 证明。这里的域与码率结论不由 C 的固定次数构造直接推出。

No Lean proof. The field and rate statements here do not follow mechanically from the earlier fixed-degree construction in C.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit W
~~~

- [profiles](../source/scripts/audit_profiles.py) · [结果 · Reference](../source/audit/profiles_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Beame et al., §§4.1–4.2](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=11) and [Cook et al., §§3–5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.36/LIPIcs.ICALP.2016.36.pdf#page=6) are direct antecedents.
