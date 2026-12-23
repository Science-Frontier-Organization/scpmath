# 证据分级与术语 · Evidence and terminology

[首页 · Home](README.md) · [目录 · Index](INDEX.md) · [完整说明 · Statement](../RESEARCHER_STATEMENT.md)

遇到中英文差异，以中文为准。字母在目录中是单元编号，在证据栏中是分类。它们不能相互替换。<br>
The Chinese text takes precedence. A letter in the index identifies a unit. A letter in the evidence column identifies a kind of support for a particular claim.

| 级别 | 中文 | English |
|---|---|---|
| A | 所引文献已明确给出的命题，按所引版本理解 | A result in the cited version of an external source |
| B | 从已有结果在指定条件下直接推出 | Direct implication under the stated hypotheses |
| C | 本项目提供完整书面论证，等待独立核查 | Complete written argument, pending independent review |
| D | 未证猜想或有明确缺口的证明 | Conjecture or argument with a gap |
| E | 需要额外前提的条件性推论 | Conditional implication |
| F | 穷举、有限算例或指定种子下的计算 | Finite enumeration, example or seeded computation |
| G | 对明确表述的命题找到反例 | Counterexample to a specified assertion |
| H | 已由 Lean 检查的具体类型及其证明 | A specific statement and proof checked by Lean |

例如，[单元 C](units/C.md) 的整数覆盖命题是 H，而该函数族属于一致 L 的资源分析仍是纸笔论证。[单元 TW](units/TW.md) 的两条相遇计数引理是 H，最大秩的渐近式是 C。[单元 DG](units/DG.md) 的两个显式路径列表反例已经核验，图与列表的对应和 GapP 完全性还需另审。<br>
For instance, the integer coverage statement in C is H. Its uniform L resource analysis remains on paper. TW has two checked counting lemmas, while the asymptotic rank claim is C. DG has two checked examples on explicit lists of paths. The translation from graphs to lists and the GapP claim require a separate review.

## 读出量词 · Reading the quantifiers

- **可靠与完备。** 可靠程序不接受负例。完备程序接受每个正例。只有两者同时成立才是正确计算。<br>
  **Soundness and completeness.** A sound program accepts no negatives. A complete one accepts every positive. Correct computation requires both.
- **负查询。** 在固定正例上先挑代价最低的接受路径，再对正例取最坏情形。重复查同一个零位只计一次。只谈可靠程序的覆盖时，无成功路径的输入不计为低成本。<br>
  **Negative probes.** Minimize over accepting walks on each positive before maximizing over positives. Repeated tests of the same zero count once. In a coverage result an input with no successful walk does not have a cheap witness.
- **模型。** 单值 GEN 每格只有一个答案。关系版 RELGEN 每个三元组是一位。固定输入长度的一族任意小程序还需要一致的生成方法才能推出一致算法。<br>
  **Models.** GEN has one answer per cell. RELGEN uses independent triple bits. A family of small programs for individual lengths still needs an appropriate uniform construction to imply a uniform algorithm.
- **分布。** 极小指去掉任一正位都会失败。最小重量指正位总数最少。某一轨道、所有极小正例和最小重量正例上的均匀分布一般不同。<br>
  **Distributions.** An inclusion-minimal positive fails when any one of its present bits is removed. A minimum-weight positive minimizes the number of present bits. Uniform measures on one orbit, all minimal positives and minimum-weight positives can differ.

[中文核验范围](FORMAL.md) · [English verification scope](FORMAL_SCOPE_EN.md) · [参考文献与查新限制](source/LITERATURE.md) · [Prior work](LITERATURE_AUDIT.md)
