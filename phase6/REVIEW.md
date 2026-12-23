# 独立复核指南 · Independent review guide

[首页 · Home](README.md) · [研究目录 · Index](INDEX.md) · [实验表 · Experiments](CHECKS.md) · [版本说明 · Edition notes](EDITION.md)

## 先检查什么 · What to check first

1. 选择一项。抄下输入域、误差定义、量词、所计资源和参数范围。找出文章中第一次使用每个限制的地方。<br>
   Select one unit. Write down the domain, error definition, quantifiers, resource and parameter ranges. Find the first use of each restriction.
2. 读单元页的反驳要点，查[依赖表](PROOF_DEPENDENCIES.md)和原文。能否用一次失败的试走、许多条成功路径、分布支持集之外的输入或小参数反驳它？<br>
   Follow the unit’s challenges and [dependencies](PROOF_DEPENDENCIES.md). Try a failed trial walk, multiple accepting walks, an input outside the support or a small parameter.
3. 对照数学命题和 Lean 的实际类型。尤其注意作为前提输入的存在性、数据结构、外部引理和归约。<br>
   Compare each claim with the Lean type. Look for existence assumptions, input data structures, external lemmas and reductions left outside the type.
4. 用下面的命令复算。发现差异时保留原件，另记版本、单元、文件、首个失效步骤、最小反例和影响范围。<br>
   Reproduce the checks below. If a result differs, preserve the original and record the version, unit, file, first failing step, smallest counterexample and affected claims.

## 复算环境 · Environment

实测环境为 Windows x86-64、CPython 3.12.16、Lean 4.19.0（6caaee842e94）和 Std。已有工具即可离线执行，无需 Mathlib 或额外 Python 库。请记录所用提交，在仓库根目录执行下列命令。只运行可信源码。请把笔记和输出存放在 `phase6/` 之外。<br>
The tested platform is Windows x86-64 with CPython 3.12.16, Lean 4.19.0 (6caaee842e94) and Std. The checks run offline using those installed tools. No Mathlib or additional Python packages are required. Record the commit and run the commands below from the repository root. Run only trusted code. Keep notes and output outside `phase6/`.

```sh
python -I -B -X utf8 phase6/check.py --quick --strict
python -I -B -X utf8 phase6/check.py --unit C
python -I -B -X utf8 phase6/check.py --strict
python -I -B -X utf8 phase6/check.py --strict --lean lean
```

| 选项 · Option | 实际核对范围 · What it checks |
|---|---|
| `--quick --strict` | [清单](SHA256SUMS)中所有文件的字节及有无额外文件。<br>Checks the [manifest](SHA256SUMS) and rejects extra files. |
| `--unit C` | C 的有限实验和已存依赖图。可改为[任一单元](INDEX.md)编号。<br>Runs the finite checks assigned to C and reads back the graph. Replace C with any [unit ID](INDEX.md). |
| `--strict` | 41 项末版检验、1 项恢复的区间交换实验、1 项双向机器检验、8 个示例和依赖图回读。<br>Runs 41 current tests, the recovered interval experiment, the window check, eight examples and graph read-back. |
| `--strict --lean lean` | 在上项基础上从源码编译 53 个 Lean 模块并比较全图。若指定单元，有限实验按单元筛选，Lean 仍编译全部模块。<br>Also compiles all 53 modules from source and compares the complete graph. A unit filter restricts experiments only. |

脚本按[映射表](checks.json)把文件复制到新临时目录，运行实验并比较解析后的 JSON。额外八个示例按文字长度和摘要比较。Lean 报告含平台及版本字符串，其他机器上出现差异时请先比较版本、行尾与浮点输出。没有执行外部论文的代码。<br>
The runner copies listed inputs into a fresh temporary directory. It compares parsed JSON for the finite checks and text lengths and digests for the eight additional examples in the [plan](checks.json). The Lean report includes platform and version strings. On another machine, investigate version, line-ending and floating-point differences before interpreting a mismatch. External papers’ code is outside this run.

## 审查记录 · Review record

请在包外记下以下内容，不要附个人身份、聊天原文、账号路径或密钥。<br>
Keep this record outside the package. Omit names, chat transcripts, account paths and credentials.

| 记录项 · Field | 建议内容 · What to include |
|---|---|
| 对象 · Target | 版本摘要、单元号、文件、定理和位置 · Edition digest, unit, file, theorem and location |
| 问题 · Finding | 模型不符、漏证、反例、复算差异或先例 · Model mismatch, gap, counterexample, replay discrepancy or precedent |
| 证据 · Support | 第一处失效的推理、输入或命令、预期与实际结果 · First failed inference, input or command, expected and observed result |
| 影响 · Consequences | 哪些后续结论依赖它，哪些结论仍独立成立 · Downstream dependencies and unaffected claims |

[全库复算](../REVIEW.md)涵盖基线及其他阶段。中英文有差异时，以中文为准。<br>
The [repository guide](../REVIEW.md) also covers the baseline and earlier phases. The Chinese text prevails.
