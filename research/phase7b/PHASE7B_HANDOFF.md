# Phase 7B 最终交接 · Final handoff

**2026-12-23 UTC 已冻结。** 研究范围、证明与参数在冻结时封存。此后仅完成当轮已启动的核验、检查工具修复、档案整理和同步。Phase 7A 的全库形式化补全继续暂停。项目转入成果管理、独立审计和出版准备。恢复数学研究需要新的人工指令。<br>
**Frozen on 23 December 2026 UTC.** Only the pending verification, checker fixes, archiving and synchronization continued after the freeze. Phase 7A is paused. The project has moved to records management, independent audit and publication preparation. Research will not resume automatically.

[全库目录 · Catalogue](../../CATALOG.md) · [分项清单 · Claims](REGISTRY.md) · [审计提要 · Audit](AUDIT.md) · [证据范围 · Formal scope](FORMAL.md) · [重放 · Replay](REPLAY.md)

## 结论与止点 · Findings and stopping point

- 只限制每个正例的一条接受计算。一个显式确定性对数空间语言排除零重读、全部次线性预算及一个明确的小线性比例。主张的通常机器解释为纸证待审，精确语法内的分离有 Lean 记录。<br>
  One explicit deterministic logspace language excludes zero, sublinear and one small linear reread budget. The standard-machine interpretation awaits review. Lean checks the specified syntax.
- 缓存转移、比例层次、读序和复制投影的论证分别归档。反向包含与 L = NL 等价。没有证明一般 L 与 NL 或 NL 与 P 的分离。<br>
  The cache transfer, rate hierarchy, order comparison and copying argument are recorded separately. Reverse containment is equivalent to L = NL. The general class separations remain unresolved.
- Jukna–Razborov 1998 已有普通非确定性程序的存在配额，项目第六阶段 C 已有移位覆盖下界。不得将这些列为本阶段新发现。全部优先权与发表适宜性由独立审查决定。<br>
  The existential quota has a 1998 antecedent. Unit C already contains the shift bound. No priority or publication-readiness judgment is made.

## 封存的未完成项 · Unfinished items on hold

| 项目 · Item | 冻结时的准确状态 · Status |
|---|---|
| 字程序反编译到指定两轨规则表、与通用图灵机库对接 · Reverse compilation and external formal models | 有通常机器解释的纸证，指定逆编译和外部库对应未机械化。<br>Written interpretation only. The exact reverse compiler and library equivalence remain unformalized. |
| 比例阈值及见证选择 · Rate threshold and witness selection | 没有定位饱和阈值，也没有从每对比例有效选取列表见证的算法。<br>The precise saturation threshold and effective selection from the general witness list remain unresolved. |
| 其他未编码边界 · Other limits | 实数端点、采样器运行时间、传统 1-NL 的比较仅留纸证。未作更低指令集的后续实现。<br>Real endpoints, sampler runtime and the textbook 1-NL comparison remain on paper. Lower-instruction implementations were not pursued further. |
| 一般复杂度类 · General classes | 反向包含仅给等价式。没有 L 与 NL、P 与 NL 的一般结论。<br>The reverse inclusion criterion decides neither general comparison. |

上表记录范围，不是执行计划。新的猜想、推广、实验和文献检索均已停止。<br>
These entries record limits. No conjecture, extension, experiment or literature search is scheduled.

## 归档与责任 · Archive and attribution

- 数学工作以 688032eb8612caa3041e43c65e340d031f0826125473b673b5f378dbe789a642 为基线。整合时保留了远端 c628bb5 的 README 修订。引用实际冻结版请记录包含本文件的 Git 提交、成果编号和假设。<br>
  The mathematical baseline is the revision above. Integration retains the README revision at c628bb5. Cite the actual Git revision containing this file, the claim ID and its assumptions.
- [原始技术断点节选](notes/LOG.md)和 [机器](notes/UNIFORM_PLAN.md)、[探针](notes/PROBE_PLAN.md)、[缓存](notes/CACHE_PLAN.md)、[投影](notes/PROJECTION.md)、[带机](notes/TAPE_PLAN.md)笔记只表示当时进度。最终报告优先。<br>
  The dated notes preserve provisional decisions. The final audit and reports supersede intermediate plans.
- 验收以 [SHA256SUMS](SHA256SUMS)、[依赖记录](DEPENDENCIES.md)和 [Lean 输出](evidence/replay.txt)为准。65 个新增与 17 个继承模块已重建。484 条新增具名声明和 279 条继承具名声明合计 763 条，含工具引理，不能作为论文结果数量。<br>
  Verification covers 65 added and 17 inherited modules, with 484 added and 279 inherited written theorems. These include helpers. They are not a paper count.
- 研究发起人确定问题、量词、阶段范围、核验要求、冻结和披露决定。AI 代理承担本阶段大部分技术推导、先例调查、证明编写、Lean 实现与档案整理。此前项目成果按原始记录归属。未将机器核验或模型复核记为人类同行评审。详见[研究者声明](../../RESEARCHER_STATEMENT.md)。<br>
  The researcher set the question, quantifiers, scope, verification requirements, freeze and disclosure decisions. AI contributed most technical derivation, literature work, written proofs, Lean implementation and record preparation. Earlier contributions retain their recorded attribution. No human peer review is implied.

本阶段没有论文投稿。冻结资料供复核，任何后续修改须另留版本记录。<br>
No paper was submitted. Subsequent corrections require a separate dated record.
