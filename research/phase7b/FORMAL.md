# 机械核验的范围 · Formal verification scope

[实际声明 · Exact statements](evidence/statements.txt) · [统计 · Counts](evidence/lean.json) · [依赖图 · Dependencies](evidence/dependencies.json) · [复现 · Replay](REPLAY.md)

## 1　可以标 H 的内容 · What H covers

以 [Phase7B.lean](lean/Phase7B.lean) 为入口。结果写在 Phase7B.Results 命名空间。下表中的数字是项目内沿类型、定义、证明项得到的具名定理闭包，含该端点。不能相加。<br>
Start at [Phase7B.lean](lean/Phase7B.lean). The sizes below count reachable named project theorems including the endpoint, following types, definitions and proof terms. The sets overlap.

| 端点 · Endpoint | 闭包 · Size | 已核验的陈述 · Checked claim |
|---|---:|---|
| Results.main | 385 | 固定字程序中的 L 上界、非一致下界、固定表带机排除、受限字程序与 NL、表 P 的严格包含，假设预算最终不超 quota。<br>Eventual budget bound, word-program L membership, nonuniform and tape exclusions, strict inclusions in the encoded NL and table P. |
| Results.requested | 381 | 零预算的三项关系，及一个正整数分母给出的线性比例。<br>The zero-budget claims and existence of a positive reciprocal rate. |
| Results.constant_value | 1 | 分母公式和二次幂夹界。无公理依赖。<br>The denominator and dyadic bounds, with an empty axiom set. |
| Results.comparison | 196 | 任意预算类包含于 L 与 L 等于 NL 等价。<br>Equivalence between containment in L and L = NL for any budget. |
| binary_coverage | 288 | 存在先于图选出的、恰列全体正例的无重复非空列表。计数为整数乘法不等式。<br>A nonempty duplicate-free enumeration of all positives precedes the graph quantifier. Coverage is an integer inequality. |
| System.trace_iff | 3 | 有限成功计算与文字图游走逐串等价。<br>Trace equivalence of finite accepting runs and graph walks. |
| TapeMachine.Machine.compile / simulate | 21 / 128 | 低层表机到图、低层表机到单探针字程序。<br>Fixed-table tape machine to graph and to single-probe word program. |
| Uniform.Program.exact_trace / Probe.single_probe | 22 / 124 | 微步对整轮，任意语法对单探针正规形。<br>Microsteps versus full rounds, then single-probe normalization. |
| Verifier.in_L / Uniform.to_P / Table.compiler | 68 / 46 / 61 | 困难语言的固定确定性程序，布尔表判定，表代价的多项式主界。<br>Fixed deterministic witness algorithm, table evaluator and polynomial cost bounds. |
| Rates.hierarchy / Rates.plateau | 498 / 204 | 有理比例、公共正分母、实际整数取整。<br>Rational rates, common positive denominator and integer rounding. |
| Copy.failure_of_closure / Order.proper | 507 / 81 | 复制逆像反例和递增见证分离。<br>Failure of inverse closure under copying and separation of ordered witnesses. |

其余选定端点和每条定理的行号、直接具名依赖、公理可在两份 JSON 中查到。#check 展开后的记号和数学原文的关系请按[定义](DEFINITIONS.md)核查。<br>
The two reports give the other selected endpoints and the source location, first named dependencies and axioms of each written theorem. Compare the displayed Lean types with the [definitions](DEFINITIONS.md).

## 2　需要单独审查的边界 · Remaining interpretation

- Uniform.L、Uniform.NL、Uniform.Limited 使用一份固定语法。Uniform.RR d 取整数分母 d，正文只用正分母。Table.P 使用逐轮共享计算的布尔表。通常随机访问机与该语法的对应、表代价到位时间的实现见[纸证](MACHINES.md)。<br>
  These are fixed-syntax logspace programs and a shared-row table model. RR takes a positive denominator in the claims. The correspondence with textbook machines and bit time is argued in prose.
- 低层机器有独立的下界。没有把确定性字程序整体编译回指定的两轨带机，也没有与第三方图灵机库机械对接。用机械结论表述标准复杂度类时必须同时披露此项。<br>
  An independent exclusion covers the low-level tape model. Compilation back to that exact tape model and equivalence to a third-party machine library remain unformalized.
- 成功查询串相同只保证集合相同，不保证路径条数或无歧义性。实数端点的处理、均匀正例采样算法的运行时间以及 1-NL 的教科书比较属纸证。<br>
  Equality of accepting trace sets need not preserve multiplicities or unambiguity. Real endpoints, sampler running time and the comparison with textbook 1-NL are written arguments.

## 3　检查器与信任范围 · Checker and trust boundary

Lean 4.19.0 自带 Std。项目源码中有 211 次公理报告。全部 757 个公开具名定理又独立查询公理，6 个私有定理由环境匹配检查。763 条之中，42 条为空，135 条只用 propext，5 条只用 Quot.sound，249 条用这两项，332 条再用 Classical.choice。没有额外数学公理或占位证明进入这些证明。<br>
Lean 4.19.0 with bundled Std produced 211 in-source axiom reports. Separate checks queried all 757 public theorems and matched six private ones through the environment. Axiom counts are 42 empty, 135 propext only, five Quot.sound only, 249 both and 332 also using Classical.choice. No additional mathematical axiom or placeholder occurs in these proofs.

检查程序单独导入 Lean，按原导入边界用 trustLevel 0 重放 3,080 个逻辑声明。环境还列出 1,380 个标为 unsafe 或 partial 的生成项，其中 96 项的元数据为 axiomInfo。这些是编译实现项。检查要求它们均不是定理，全部 3,080 项都不得为公理，且其项目内引用不得越入被排除项或缺失项。所有安全声明的传递公理集另行检查。不能把 4,460 个环境条目或 1,948 个含自动辅助引理的定理项说成独立定理数。<br>
A separate inspector replays 3,080 logical declarations per module at trust level zero. Another 1,380 code-generation entries are marked unsafe or partial, including 96 with axiomInfo metadata. The inspector rejects any theorem among excluded entries, any logical axiom declaration, any logical reference to an excluded or missing local constant and any unapproved transitive axiom. Environment entries and generated lemmas do not measure independent results.

本次使用同一版本 Lean 的内核。仍依赖所用安装、内核、标准库、工具链和源文件到模型的人工审计。没有独立实现另一个内核。<br>
The replay uses the same Lean kernel. Trust in the installation, kernel, bundled libraries, tooling and interpretation of the source remains necessary.
