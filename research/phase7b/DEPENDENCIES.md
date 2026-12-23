# 证明依赖 · Proof dependencies

[主入口 · Top level](lean/Phase7B.lean) · [全部导入 · Imports](evidence/lean.json) · [具名定理图 · Theorem graph](evidence/dependencies.json) · [既有材料指纹 · Baseline hashes](evidence/baseline.json)

## 1　如何定位 · How to trace a claim

在 dependencies.json 的 written 下以全名查找。module 给出文件名，line 从 1 起算，private 指 Lean 可见性。uses 沿本地定义和自动生成的辅助项，走到第一层具名定理为止。named_closures 为 32 个选定端点分别记录传递闭包并包含自身。该闭包与从 uses 逐层走到的集合相同。<br>
Look up a fully qualified name under written. The module and one-based line locate the source. Private denotes Lean visibility. Uses traverses local definitions and generated helpers to the first written theorems. The 32 selected named closures include the endpoint. They were cross-checked against traversal of those first dependencies.

在 lean.json 的 modules 下查对应的 base 标志。真表示 [phase6/source/lean](../../phase6/source/lean)，假表示 [本阶段 lean](lean)。imports 是文件导入，source 是 SHA-256。项目外的标准库依赖靠版本锁定，不能把文件导入边当成某个定理使用了所有导入定理的证据。<br>
In lean.json, base selects the Phase 6 source directory or this phase’s lean directory. Imports are file-level edges. Source is the SHA-256 digest. The bundled library is pinned by version. An import does not imply that every declaration in the file is used.

## 2　关键路径 · Critical paths

| 环节 · Step | 主要文件 · Main sources | 审查点 · Audit target |
|---|---|---|
| 6-C | [Ports](../../phase6/source/lean/Ports.lean) · [Boolean](../../phase6/source/lean/Boolean.lean) · [Shift](../../phase6/source/lean/Shift.lean) | 真实布尔移位，公共正例表，允许重读辅助位。<br>Boolean shifts, one positive list, auxiliary rereads allowed. |
| 7B-M2 | [Trace](lean/Trace.lean) → [Cache](lean/Cache.lean) → [Coverage](lean/Coverage.lean) | 按不同位置计数，逐记录验证，先取同一个覆盖界再求和。<br>Distinct coordinates, verified records and one common cap. |
| 7B-M1、C2 | [Linear](lean/Linear.lean) → [Address](lean/Address.lean) → [Flat](lean/Flat.lean) → [Growth](lean/Growth.lean) · [Tests](lean/Tests.lean) | 从辅助坐标到真实地址的双射及非一致多项式增长。<br>Address bijection and nonuniform growth bound. |
| 7B-M5 | [Configurations](lean/Configurations.lean) · [TapeMachine](lean/TapeMachine.lean) · [Execution](lean/Execution.lean) · [ProbeNormal](lean/ProbeNormal.lean) · [TapeCompiler](lean/TapeCompiler.lean) | 看相同请求串的两个方向，区分选择字与外部建议。<br>Both trace directions, choices versus advice. |
| 7B-M1 | [ShiftLayout](lean/ShiftLayout.lean) → [ShiftSeries](lean/ShiftSeries.lean) → [ShiftTest](lean/ShiftTest.lean) · [Separation](lean/Separation.lean) | 固定程序、短输入约定、递推和全部位的奇偶校验。<br>Fixed program, short words, recurrence and parity. |
| 7B-M1、M5 | [Tabulate](lean/Tabulate.lean) → [Reachability](lean/Reachability.lean) · [TableBounds](lean/TableBounds.lean) | 稳定表、全部分支和多项式费用。<br>Stabilization, all choices and polynomial cost. |
| 7B-M3、C3 | [Rescale](lean/Rescale.lean) · [Hierarchy](lean/Hierarchy.lean) · [CacheExact](lean/CacheExact.lean) · [Allowance](lean/Allowance.lean) · [Plateau](lean/Plateau.lean) · [ExplicitPad](lean/ExplicitPad.lean) | 短长度截断与统一缓存为两条路径。分离见证的存在不保证有效选择。<br>Short-length cutoff versus uniform caching. Witness selection need not be effective. |
| 7B-M4、C4、G1 | [OrderedCut](lean/OrderedCut.lean) → [Ordered](lean/Ordered.lean) · [CopyProjection](lean/CopyProjection.lean) → [PullL](lean/PullL.lean) | 任意副本输入上的全域语言。只在投影像上恢复旧程序。<br>A total language on arbitrary copies, recovery on the image. |

## 3　继承核对 · Inherited material

直接或间接导入的 17 个既有模块为 Boolean、Eight、Explicit、Frequency、Margin、Mix、Ports、Rates、Seeds、Segments、Semantic、Shift、Signature、Triangle、Volume、Windows、Wring。旧 Rates 与本阶段 BudgetRates 是不同模块。旧档 [Lean 依赖图](../../phase6/evidence/lean_graph.json) 和本次记录对 279 条继承声明的模块、行号、可见性与公理集一致。Ports.all_lengths 的 238 条具名闭包逐名相同。<br>
The 17 inherited modules are listed above. The older Rates and current BudgetRates are distinct. All 279 inherited theorem locations, visibility flags and axiom sets match the old record. The 238 names in the Ports.all_lengths closure match exactly.

Results.main 和 Results.requested 均使用 Ports.all_lengths、transfer、Verifier.in_L 和 Uniform.to_P。平均覆盖的数值陈述另查 binary_coverage。平台等价、常数缓存、顺序分离和反向包含判据的具名闭包均不含 Ports.all_lengths。它们可以复用早期的通用列表或计数辅助引理。<br>
Both main endpoints use the inherited bound, transfer, verifier and table inclusion. Inspect binary_coverage separately for the numerical average bound. The plateau equivalence, constant cache, ordered separation and reverse-containment criterion do not use Ports.all_lengths. They can still share general-purpose lemmas.

形式化没有将外部论文当作公理导入。教科书解释和历史先例见 [MACHINES](MACHINES.md)、[LITERATURE](LITERATURE.md)，验证范围见 [FORMAL](FORMAL.md)。<br>
The proofs import no paper as an axiom. See the separate model interpretation, prior-art review and formal scope documents.
