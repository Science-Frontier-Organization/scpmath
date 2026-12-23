# 冻结验收记录 · Reproduction record

2026-12-23 UTC。CPython 3.12.16，Lean 4.19.0，提交 6caaee842e94，Windows x86-64。Python 仅用标准库。Lean 数学文件仅依赖项目源码及随附 Std。检查工具另导入 Lean。<br>
The recorded run used CPython 3.12.16 and Lean 4.19.0, commit 6caaee842e94, Windows x86-64. Only Python’s standard library is needed. The inspector imports Lean separately from the mathematical sources.

## 复现方式 · Commands

在完整仓库根目录运行。路径中若没有 Lean 4.19.0，请用对应可执行文件的完整路径替换第二条命令末尾的 lean。应使用启用断言的 Python。不需要云端服务。<br>
Run from the complete repository root. Replace the last argument with the path to the Lean 4.19.0 executable if necessary. Python assertions must be enabled. No cloud service is required.

~~~sh
python -I -B -X utf8 research/phase7b/check.py --quick
python -I -B -X utf8 research/phase7b/check.py --lean lean
~~~

- 第一条验证[本阶段清单](SHA256SUMS)、旧档指纹、源码位置和 32 个依赖闭包。它不会重新检查证明。第二条在新临时目录运行相同的核验器，重新计算并比对两份 JSON 和声明文本。<br>
  The first command checks file digests, baseline links, declaration locations and 32 closures. The second additionally runs the verifier in a new temporary directory and compares both JSON reports and the statement text.
- 可选的原始报告生成方式如下。最后一个路径必须尚不存在。该命令展示冻结验收时调用的核验入口，路径已改为通用示例。<br>
  To export fresh reports directly, use a new output directory. This is the entry point used for the recorded verification with a portable example path.

~~~sh
python -I -B -X utf8 research/phase7b/tools/kernel.py --lean lean --output NEW_REPORTS
~~~

## 验收事实 · Recorded checks

| 证据 · Record | 含义 · Meaning |
|---|---|
| [replay.txt](evidence/replay.txt) | 从空目录构建的成功输出，含版本与总数，换行标准化为 LF。<br>Successful clean run with version and counts, line endings normalized to LF. |
| [lean.json](evidence/lean.json) | 82 个模块的源码散列、导入、具名数量、重放声明数和公理统计。<br>Module hashes, imports, written theorem counts, replayed declarations and axiom totals. |
| [dependencies.json](evidence/dependencies.json) | 763 条具名定理含私有引理的来源、公理、直接具名依赖及选定闭包。<br>Locations, axiom sets and dependencies for all written theorems including private lemmas. |
| [statements.txt](evidence/statements.txt) | 从编译环境输出的类定义及关键定理类型。<br>Selected definitions and theorem types read from the compiled environment. |
| [baseline.json](evidence/baseline.json) | 既有 341 项清单的散列及 28 项直接资料指纹。冻结前已通过 Phase 6 C 的 once 和 shift 两项有限核对。<br>Digest of the earlier 341-entry manifest and 28 directly relevant files. Both inherited finite checks passed before the freeze. |

本阶段未新增独立数值实验或随机样本。原有有限检验、结果、种子约定均在 [C 单元](../../phase6/units/C.md)及 [once](../../phase6/source/scripts/audit_once.py)、[shift](../../phase6/source/scripts/audit_shift.py) 中。原命令为下式。数学证明不以有限检验通过为前提。<br>
Phase 7B adds no numerical study or random sample. Existing scripts and settings remain with Unit C. These finite checks are separate from the proofs.

~~~sh
python -I -B -X utf8 phase6/check.py --unit C --strict
~~~

## 排错记录 · Verification issues

1. 早期增量编译曾出现模块同名风险。本阶段文件已改用 BudgetRates、CopyProjection。最终重建不读取增量缓存。<br>
   Earlier name collisions were avoided by using BudgetRates and CopyProjection. The final run uses no project build cache.
2. 将所有模块的内部私有辅助声明一次性放进单一环境，会出现标准化后的名称冲突。最终按模块在其真实前置导入上重放，检查新声明与基础环境无同名、重放后无缺失，并拒绝 PANIC 或警告。<br>
   Flattening private helpers into a single environment caused normalized name collisions. The final inspector restores import boundaries, checks overlap and absence, and rejects panics or warnings.
3. 第一版报告器把编译器生成的 unsafe 实现符号也按逻辑公理拒绝，故该次失败不作通过依据。修复后要求全部逻辑声明的本地引用闭合、无额外公理，并在新空目录重新构建通过。细分见 [FORMAL](FORMAL.md)。<br>
   An early reporter rejected compiler-generated unsafe symbols as logical axioms. That run is excluded. The corrected checker enforces closure and the axiom policy over all logical declarations. A fresh rebuild and replay passed.

公开档只收录数学源码、技术记录和无本机路径的报告。原始工作快照与含机器路径的诊断留在本地。没有重新运行全库所有历史研究。<br>
Public files contain sources, technical records and portable reports. Raw working snapshots and path-bearing diagnostics remain local. The historical project was not rerun in full.
