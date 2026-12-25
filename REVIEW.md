# 从一个论断到证据 · From a claim to its evidence

[主页 · Home](README.md) · [论文 · Papers](papers/README.md) · [编号文稿 · Notes](notes/README.md) · [目录 · Catalogue](CATALOG.md) · [研究者声明 · Statement](RESEARCHER_STATEMENT.md)

中英文如有差异，以中文为准。历史文稿按写作时点保存，遇到冲突请核查后续勘误、实际证明和源码。<br>
The Chinese text prevails in case of discrepancy. The dated papers preserve the state of the work when written. Check later corrections, proofs and source code for any disputed claim.

## 先选一个可核查的目标 · Choose a check

- [Phase 7B 成果清单](research/phase7b/REGISTRY.md)逐项标明继承、主论证、推论和反例。先核对[量词](research/phase7b/DEFINITIONS.md)，再读[审计要点](research/phase7b/AUDIT.md)与[实际 Lean 类型](research/phase7b/evidence/statements.txt)。<br>
  The [Phase 7B register](research/phase7b/REGISTRY.md) distinguishes prior work, principal arguments, consequences and counterexamples. Review the quantifiers, [audit notes](research/phase7b/AUDIT.md) and [exact Lean statements](research/phase7b/evidence/statements.txt).

- [第六阶段目录](phase6/INDEX.md)的 38 个单元各列出关键量词和容易出错的步骤。核对[证据分级](phase6/EVIDENCE.md)、[证明依赖](phase6/PROOF_DEPENDENCIES.md)和[勘误](phase6/EDITION.md)，再阅读正文。<br>
  Each of the 38 [Phase 6 units](phase6/INDEX.md) identifies critical quantifiers and possible failure points. Check [grades](phase6/EVIDENCE.md), [dependencies](phase6/PROOF_DEPENDENCIES.md) and [corrections](phase6/EDITION.md) before reading the paper.
- 例如，先比较 [A](phase6/units/A.md) 对所有相容前缀的要求与 [J](phase6/units/J.md) 对一条成功见证的要求，再看[一般问题的障碍](phase6/BARRIERS.md)。<br>
  For instance, compare the condition on all compatible prefixes in [A](phase6/units/A.md) with the condition on one successful witness in [J](phase6/units/J.md). Then consult the [barriers report](phase6/P_VS_NL_BARRIERS.md).

## 1　先看假设 · Read the hypotheses first

先写下输入、允许的修改、观察时机、输出和误差定义。再找一个只改动某个假设的例子。下表中的链接分别指向推导和只能核对部分步骤的证据。<br>
Write down the input, permitted edits, observation time, output and error criterion. Try changing exactly one hypothesis. The checks linked below address particular steps of the argument.

| 论断 · Claim | 尝试反驳 · Try to falsify | 核对材料 · Evidence |
|---|---|---|
| [两次修订 · Two edits](notes/01-04-history/03_blocks.md) | 比较 P、Q 拼入同一尾段后的末值。将初值从 10 改到 11.25，检查同向实验何时能区分。<br>Append the same tail to P and Q. Change the initial value from 10 to 11.25 and test distinguishability under same-direction perturbations. | [定义 · Definitions](notes/01-04-history/02_profile.md) · [代码 · Code](src/blocks.py) · [记录 · Data](data/blocks.json) |
| [条件信息 · Conditional storage](notes/01-04-history/04_information.md) | 旧表已知吗？两个历史对同一个问题都合法吗？<br>Is the old answer table known? Is the same query legal for both histories? | [混淆图 · Confusion graphs](notes/06-07-interfaces/06_graphs.md) · [程序 · Code](src/information.py) |
| [树历史 · Tree histories](notes/05-automata/05n_trichotomy_r6_const.md) | 先固定自动机、预算、精确误差条件及长度上包络，再看常数、对数、线性三种增长。<br>Fix the automaton, budget, zero-error criterion and length envelope before checking the constant, logarithmic and linear regimes. | [修正 · Corrections](notes/05-automata/05m_phase4_repair.md) · [见证 · Witnesses](proofs/TripleWitness.lean) · [程序 · Code](src/trichotomy.py) |
| [多标记 · Multiple marks](notes/05-automata/05o_multimark_fixed_d.md) | 检查预算是常数、一元输入还是二进制输入。逐项核对代码里仍作为前提的条件。<br>Separate fixed, unary and binary budgets. Check which hypotheses remain premises in the code. | [规范代表 · Canonical representatives](proofs/CanonicalTreeRep.lean) · [模板 · Templates](proofs/MultiMarkTemplate.lean) |
| [可见证据 · Observable evidence](notes/08-evidence/08_evidence.md) | 能重算的历史里是否真的生产过那条证据？改规则后，目标和人群是否仍相同？<br>Was the evidence ever produced? Are the target and population unchanged after a rule change? | [反例 · Counterexamples](notes/11-14-methods/11b_reappraisal.md) · [核对方案 · Protocol](notes/11-14-methods/13b_protocol.md) |

## 2　如何读证据标记 · Evidence labels

[05n](notes/05-automata/05n_trichotomy_r6_const.md) 和 [05o](notes/05-automata/05o_multimark_fixed_d.md) 使用下表。其他文稿须读本篇图例，尤其是 [09f 的文献分类](notes/09-prior-work/09f_r9_complexity.md)。<br>
This table applies to 05n and 05o. Other papers use local legends, in particular the [literature classifications in 09f](notes/09-prior-work/09f_r9_complexity.md).

| 代码 | 中文 | English |
|---|---|---|
| A | 文献给出的命题 | A result stated in the cited work |
| B | 已有结果的直接推论 | Direct consequence |
| C | 完整纸笔论证，待独立审查 | Complete written argument awaiting review |
| D | 证明有明确缺口 | Argument with a known gap |
| E | 条件性结论 | Conditional implication |
| F | 有限计算支持 | Finite computational evidence |
| G | 写明的命题已被反例否定 | Counterexample to the stated claim |
| H | 实际通过 Lean 核查的命题 | Statement checked in Lean |

写在一篇文章里的多个论断可能有不同等级。历史稿中关于原创性或解决状态的措辞仅代表当时的判断。项目不据此主张优先权。用已验证的组合引理推到复杂性类别结论时，另查归约、参数和一致性。<br>
Different statements in one paper may have different grades. Historical wording about novelty or resolution records a judgment at the time. The project makes no priority claim on that basis. Check reductions, parameters and uniformity separately when using a formal combinatorial lemma to derive a complexity result.

## 3　离线重放 · Offline reproduction

建议在干净目录使用 CPython 3.12.16 标准库及 Lean 4.19.0 和 Std。所有主实验使用合成输入。若 Lean 不在搜索路径中，用可执行文件的完整路径替换命令最后的 `lean`。<br>
Use a clean directory with CPython 3.12.16, the standard library, Lean 4.19.0 and Std. Main experiments use synthetic inputs. If Lean is off PATH, replace the final `lean` argument with the executable path.

### 全库 · All phases

在仓库根目录执行。第一条查全库、第六阶段和 Phase 7B 三份清单。第二条重放所有归档实验。第三条从头重放归档实验并检查 Lean。第二、三条任选一条即可。<br>
Run from the repository root. The first command verifies the three manifests. Choose the second for all archived experiments or the third for experiments plus Lean.

```sh
python -I -B -X utf8 run.py --all-phases --quick
python -I -B -X utf8 run.py --all-phases
python -I -B -X utf8 run.py --all-phases --lean lean
```

全库重放包括 6 组基线、70 个早期实验、[第六阶段的 43 个检验及 8 个示例](phase6/CHECKS.md)。完整 Lean 检查涉及早期 26 个文件及[第六阶段的 53 个模块](phase6/FORMAL.md)。全库模式会拒绝 `phase6/` 内多出的文件。请把复核笔记放在该目录以外。可用 `python -I -B -X utf8 phase6/check.py --unit A` 单独复算一组，详见[分单元说明](phase6/REVIEW.md)。<br>
The full run covers six baseline groups, 70 earlier experiments and [43 Phase 6 checks plus eight examples](phase6/CHECKS.md). The Lean option checks 26 earlier files and [53 Phase 6 modules](phase6/FORMAL_SCOPE_EN.md). The all-phases mode rejects unlisted files in `phase6/`. Keep notes elsewhere. To run one unit, try `python -I -B -X utf8 phase6/check.py --unit A`. See the [unit guide](phase6/REVIEW.md).

### Phase 7B　单独验收 · Standalone review

Phase 7B 另有 65 个 Lean 源文件。其依赖链复用第六阶段 17 个模块，共 82 个。全库模式加上 Lean 参数时会从空目录重新构建这条链。此处仅复用 C 单元的既有实验。仅核 Phase 7B 可执行下列命令。[复现记录](research/phase7b/REPLAY.md)<br>
Phase 7B adds 65 Lean sources and imports 17 Phase 6 modules. The full Lean run builds that 82-module chain in an empty directory. Phase 7B reuses the existing C experiments. To check only this phase, use the commands below. [Replay record](research/phase7b/REPLAY.md)

~~~sh
python -I -B -X utf8 research/phase7b/check.py --quick
python -I -B -X utf8 research/phase7b/check.py --lean lean
~~~

### 基线至第五阶段 · Baseline through Phase 5

不带 `--all-phases` 时，根目录脚本仍核对全库清单，实验和 Lean 仅运行早期部分。<br>
Without `--all-phases`, the root script checks the repository manifest and limits experiments and Lean to earlier phases.

```sh
python -I -B -X utf8 run.py --quick
python -I -B -X utf8 baseline/verify.py
python -I -B -X utf8 run.py --only blocks anchors paths levels maxchain
python -I -B -X utf8 run.py
python -I -B -X utf8 run.py --quick --lean lean
```

- 先核对 [SHA256SUMS](SHA256SUMS) 中列出的字节和资料规模，再运行基线六组和指定例题。第四条重算 70 个主模块，逐字节核对 JSON。最后一条独立检查 26 个 Lean 文件。文件数量按第五阶段计。<br>
  Start with file digests and data sizes, then the six baseline groups and selected examples. The fourth command runs 70 main modules and compares their JSON byte for byte. The last checks 26 Lean files separately. Counts refer to Phase 5.
- 想保留重算结果，可给第四条加 `--export NEW_DIR`，选用尚不存在的目录。浮点差异请记录系统、解释器、命令及首个失败位置。清单校验不检测清单外文件。<br>
  Add `--export NEW_DIR` to the fourth command to keep results in a new directory. For numerical differences record the platform, interpreter, command and first mismatch. The manifest check does not detect unlisted files.
- [独立数值复算器](src/surrogate.py)处理四组合计 984 个合成实例。真实投递、私有部署和人的反应没有纳入复算。项目没有由软件行为推出人的意识。<br>
  The [numerical reproducer](src/surrogate.py) covers 984 synthetic cases in four groups. Live message delivery, private deployments and human responses fall outside these checks. No inference about human consciousness is drawn from software behavior.

## 4　怎样指出错误 · Reporting an error

请记录版本、文件、定理、原假设、首先失败的步骤、最小反例和受影响的后续结论。复算失败请补充可重算的合成输入。请勿附带个人身份、聊天记录、访问令牌或含用户名的路径。<br>
Record the revision, file, theorem, hypotheses, first failing step, smallest counterexample and affected downstream claims. For a computational failure include a reproducible synthetic input. Omit personal identifiers, chat logs, access tokens and user-specific paths.

[研究沿革与贡献 · Provenance](notes/15-19-recovery/18_provenance.md) · [未完成路线 · Incomplete arguments](notes/05-automata/05f_unfinished.md) · [历史交接 · Historical handoff](RESEARCH_HANDOFF.md)
