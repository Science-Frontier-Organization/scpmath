# Z　短计算的代数覆盖

**Algebraic covers of short computations**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　A / B / C / F / G

## 研究问题 · Question

把路线切成几段后，可以用少量多项式方程圈出一批一定合格的输入。这种转写会损失信息。只限制每组变量各自出现的次数，还不足以保证圈出的集合很小。

## 待核命题 · Claim for review

按 Va2 定义全正二元公共零点集的最大质量 $\Lambda_f$。若路径可分为 $p$ 段，每段至多查 $u$ 个不同数据位，则 $\mu(W)\le S^{p-1}2^p\Lambda_f(u,p;\mu)$。接受游走唯一时可以去掉 $2^p$。

For a partition into $p$ pieces testing at most $u$ distinct data bits each, $\mu(W)\le S^{p-1}2^p\Lambda_f(u,p;\mu)$ for the largest all-positive binary common-zero set as defined in Va2. Under uniqueness of accepting walks the factor $2^p$ drops. Individual-block degree is insufficient for the proposed transfer.

## 证明与材料 · Proofs and supporting text

- [What short compatible pieces imply over a field](../source/VARIETIES.md)

相关单元 · Related units　[C · 布尔语义只读一次的覆盖下界](C.md)

## 反驳入口与适用边界 · Where to challenge the proof

有环图上的简单成功路径唯一是另一条件。相关性估计使用总次数，逐块次数上限不够。固定块例子的常数可能随块长指数增长。

Validate concatenation at fixed endpoints, sampling coefficients after fixing terms, and injectivity only for finite ambiguity of walks. Check the determinant coefficient before imposing the fiber equations. In the fixed-block counter program, discrepancies may be guessed late, so the sum-of-indices equality is essential.

Global simple-path ambiguity on a cyclic graph is a different premise. The correlation bound uses total degree. The block example has a constant depending exponentially on the fixed block size. No lower bound for all linear witness lengths follows.

## 形式化范围 · Formal scope

无 Lean 证明。枚举检验有限参数下的投影恒等式和反例程序。

No Lean proof. Enumeration tests the projection identities and the counter program at finite parameters.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit Z
~~~

- [varieties](../source/scripts/audit_varieties.py) · [结果 · Reference](../source/audit/varieties_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Golovnev–Kulikov–Williams, v4, Lemma 5.4](https://arxiv.org/pdf/1811.04828v4#page=22) gives the Fourier argument with earlier credits. [Chattopadhyay et al., v2, Theorem 1](https://arxiv.org/pdf/2609.28839v2#page=2) supplies the total-degree correlation estimate for XOR of majorities.
