# K　指定对角地址上的局部约束

**A designated set of diagonal addresses**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F / G

## 研究问题 · Question

即便只在事先点名的少数对角位置要求材料最终可造，每个真输入只须有一种走法遵守这个约定，也会限制机器能有多小。彻底取消约定后，只能从这里得到查询次数的要求。有个简单承诺问题正好能用小机器逐格查完。

## 待核命题 · Claim for review

对 GEN 的 $k$ 个指定内部对角自变量，$k$ 充分大且 $k\le N-2$。若每个正例都存在一条接受路径，沿途凡是查询这些对角格，其自变量都属于该输入的真实闭包，就有 $\log(S+2)=\Omega(\sqrt k/\log^6 k)$。RELGEN 版在每个使用的对角位置指定两个结果索引，正负两种测试都受约束。另有四种不同的域外探测下界。

For sufficiently large $k\le N-2$, fix $k$ internal diagonal pairs. Suppose each positive input has one accepting walk on which each test at such a pair uses an argument in the input closure. This forces $\log(S+2)=\Omega(\sqrt{k}/\log^6 k)$ on GEN. On RELGEN the restriction need only apply at a specified pair of result indices per used diagonal, on both signs. For unrestricted sound programs, §3 gives four distinct outside-probe bounds at the cost scale $s$.

## 证明与材料 · Proofs and supporting text

- [Restricting selected diagonal addresses in generation](../papers/K_DIAGONAL.md)

### 补充材料 · Companion notes

- [只限制对角格的生成程序与真实闭包之外的探测](../source/DIAGONAL.md)
- [单值运算表的平凡回答、紧计算与冲突](../source/GEN.md)
- [地址限制的两种放宽与冲突横截数](../source/ONESIDE_COST.md)

相关单元 · Related units　[J · 布尔 DAG 上的一条全程真实地址见证](J.md)

## 反驳入口与适用边界 · Where to challenge the proof

分别核对探测分布及允许漏掉的正例。空块承诺有小程序。一个已生成的共享端点不足以证明双端点都在域外的版本。

Trace all possible productions of each marker. Verify that complementing two candidate relational outputs is a projection. Select the cheap walk before revealing inactive representatives, then fix all representatives and average over labels. Check that changing the inactive cells cannot change the chosen path.

The probe estimates allow missed positives and possibly different distributions. The empty-block promise has an explicit small-state separator. One shared already generated endpoint cannot be used to prove the two-outside variant.

## 形式化范围 · Formal scope

本项主要是纸证。有限测试不能消除地址限制。

No direct Lean proof. The diagonal experiment checks reduced layouts and avoidance. The proof inherits only the marked-time component of J.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit K
~~~

- [diagonal](../source/scripts/audit_diagonal.py) · [结果 · Reference](../source/audit/diagonal_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

The semantic-prefix convention of [Gál, Koucký and McKenzie, Definition 3.6](https://www.iro.umontreal.ca/~mckenzie/GMK2008.pdf#page=9) is stronger. The local projection specifically uses the existential version proved in J.
