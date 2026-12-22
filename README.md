# SCP Math

**主线冻结于 2026-12-20 12:05 UTC，2026-12-22 完成 R9 第五阶段（Phase 5A/5B）研究与本地归档（精确零误差三分性、`R6_{tree,const}` 七轨判据、三次分支阈值、固定二元字母表、固定/二进制多标记 $d\ge 1$ 推广与 6 份新 Lean 4.19.0 形式化）。** [阶段总报告](FINAL_REPORT.md) · [研究续接单](RESEARCH_HANDOFF.md) · [R9 与 P vs NL](05g_p_vs_nl.md) · [同形兼容性](05h_tree_pair.md) · [Strahler 分层](05i_strahler.md) · [最小见证与互素周期](05j_pair_witness.md) · [LOGCFL 边界与 NC²](05k_logcfl_boundary.md) · [W(s,k) 与压缩](05l_bounded_witness.md) · [第四阶段修复](05m_phase4_repair.md) · [精确三分与三次阈值](05n_trichotomy_r6_const.md) · [多标记固定/二进制 d](05o_multimark_fixed_d.md) · [专题查新](09f_r9_complexity.md)

**历史修订的空间复杂度与核验证据的取得条件**

同一个模型上，即使知道所有同向干预的末值，也可能缺少两次异号修订所需的线性位数。一份答案需要多少存档，取决于准许怎样查询。多主体系统中，先前的准入也能改变后来有哪些证据可用。更正陈述、重算已有证据与重新创造一次观察机会，由此成为三个可以分别检验的问题。

[九问新评](11b_reappraisal.md) · [独立检验](13b_protocol.md) · [原综合评价](11_synthesis.md) · [R1–R9 审查](01_review.md) · [问题清单与论文结构](13_agenda.md) · [复核记录](18_provenance.md) · [更新历史](CHANGELOG.md)

## 先核对哪一项

| 问题 | 可直接检查的证据 |
|---|---|
| 同向表全相同，为什么两次修订可读出一位 | [P/Q 轨迹与实数范围](03_blocks.md)，[完整宽度分类](03b_width.md) |
| R9 能否反推 | [多区间证书](05_local_codes.md)，[显式机的确定性时间上界与 NL 完全性](05b_anchors.md)，[另证与增长预算](05c_growth.md)，[降至 O(L+s¹⁰+E¹⁰)](05d_background.md)，[全定义稠密随机判定](05e_dense.md)，[R9 与 P vs NL 相变及障碍](05g_p_vs_nl.md)，[同形兼容性与 Lean 形式化](05h_tree_pair.md)，[Strahler 分层](05i_strahler.md)，[最小见证与互素周期](05j_pair_witness.md)，[LOGCFL 边界与 NC²](05k_logcfl_boundary.md)，[W(s,k) 与压缩](05l_bounded_witness.md)，[第四阶段修复与审查](05m_phase4_repair.md)，[精确三分与三次阈值](05n_trichotomy_r6_const.md)，[多标记固定/二进制 d 推广](05o_multimark_fixed_d.md) |
| 一个允许重做的历史和只走一遍的世界有什么差别 | [证据与权限](08_evidence.md)，[不可回滚](08b_adaptive.md)，[时间和记忆](08j_joint.md) |
| 更正旧决定后，补内容和重开机会相差多少 | [反向结果](12b_gates.md)，[实际机会与后果](10q_access.md)，[三档判据](10r_staircase.md)，[档案位数](10s_ownership.md)，[独立抽样](10t_sampling.md) |
| 没有直接写权，如何检验建议经由人改变规则 | [整链](19_path.md)，[相邻表](19b_adjacent.md)，[缺一列的精确损失](19c_missing.md) |
| 别的工作能否推出这些结论 | [方法与优先权](09_prior_art.md)，[OpenAI 数学库逐项核查](14_openai_math.md)，[R9 复杂性相变与同形兼容性查新](09f_r9_complexity.md) |

## 离线复现

使用 CPython 3.12.16 和标准库，在本仓库根目录执行。前两项各自可独立运行。最后一项另需 Lean 4.19.0 与 Std。运行常规实验不需要网络。

```sh
python -I -B -X utf8 run.py --quick
python -I -B -X utf8 baseline/verify.py
python -I -B -X utf8 run.py --only blocks anchors paths levels maxchain
python -I -B -X utf8 run.py
python -I -B -X utf8 run.py --quick --lean lean
```

- `--quick` 检查 [SHA-256 清单](SHA256SUMS)、文献定位与合成表规模。基线六组由独立的 [baseline/verify.py](baseline/verify.py) 核对。
- 不带选项重算全部 Python 主实验，逐字节比较 JSON。浮点末位差异请用相同版本和平台定位。指定 `--export NEW_DIR` 可导出新副本，路径必须尚不存在。
- [数值复现器](src/surrogate.py) 独立重建四组共 984 个合成实例。公开版无须非公开软件。实际消息投递、存储操作与人的反应不在公开复算范围内。
- 论文只给引用、版本定位和独立评述。详见[来源范围](THIRD_PARTY.md)。公开版不附带研究对象的私有部署、不允许从代码试验外推人类意识。

## 授权与引用

本库采用**按文件内容分区**的授权方式。使用哪份许可取决于所用对象。

| 内容 | 适用文本 |
|---|---|
| 本项目原创的 Python 软件、运行及检查脚本、Lean 形式化证明源代码和配套程序源文件 | [Apache License 2.0](LICENSE) |
| 本项目原创的公开研究报告、数学证明文稿、研究记录、图表说明、README 与对合成实验数据的原创编排 | [Creative Commons Attribution 4.0 International](LICENSE-DOCS) |
| 外部文献的作者、题名、定位信息、引文、外部库及其他第三方内容 | 各自原有许可与权利，见 [第三方来源](THIRD_PARTY.md) |

数学证明在 Markdown 中的论述按文稿处理，在 `.lean` 中的实现按代码处理。两项许可覆盖不同部分，不能在同一份作品上任选。事实和不受专有权约束的数学命题不因收录而增加限制。原始许可文本保留原样。引用项目请使用 **SCP Math**，记下所用 Git 提交、文件与定理编号，并按相应许可标明改动。[CITATION.cff](CITATION.cff) 用于软件及 Lean 源码的引用。

## 参与方式与证据等级

SCP Math 提出研究问题、选择检验目标并授权发布。此前的 Codex 研究和其他 OpenAI 会话提出部分候选构造；独立外部模型（GPT）在第五阶段提出多标记固定 $d$ 之规范历史代表证明框架（见 [05o](05o_multimark_fixed_d.md)）；Codex 以及 2026-12-21–2026-12-22 第一至五阶段独立 AI 辅助研究流程参与了数学推导、对抗性复核、编程、Lean 4.19.0 形式化、检索及报告撰写。项目署名不代表某个真实个人，任何外部机构或模型提供方均未对本库作独立背书。数字穷举只支持列出的实例，形式化只覆盖源码中的命题。其余论证仍需外部同行审查，尚未获审定。没有用软件行为推导人的意识，也没有发布真实聊天、个人级研究数据或未发表论文原稿。

## 完整分篇目录

- [初版限幅闭式](baseline/03_dynamics.md) · [数学基线](baseline/04_revision.md)
- [01　对 R1–R9 的独立复审](01_review.md)
- [01b　恰好改 k 次，与至多改 k 次的相变](01b_exact.md)
- [02　同向干预的完整答案究竟记住了什么](02_profile.md)
- [02b　三参数能表示多少种历史作用](02b_segments.md)
- [03　两次中和能读出多少被遮住的历史](03_blocks.md)
- [03b　两字母限幅器的完整宽度分界](03b_width.md)
- [03c　同号预算也有完整的宽度分类](03c_budget.md)
- [03d　先撤哪一个，能改变所需位数的阶](03d_order.md)
- [04　有了旧实验的全部答案，还差多少位](04_information.md)
- [05　什么时候线性空间必定来自能逐位读取的编码](05_local_codes.md)
- [05b　只看四个边界状态就能判定线性空间](05b_anchors.md)
- [05c　从固定标记到增长预算　第二份逆向证明](05c_growth.md)
- [05d　R9 再降阶，所有锚点只做一次最短路](05d_background.md)
- [05e　查询任意稠密时，随机摘要何时必须线性](05e_dense.md)
- [05f　暂停点、未证候选与失败路线](05f_unfinished.md)
- [05g　R9 与 P vs NL：树历史相变、精确零误差降阶与归约障碍](05g_p_vs_nl.md)
- [05h　R9 第二阶段：同形兼容性、常数可达性 P 完全性与 Lean 形式化](05h_tree_pair.md)
- [05i　R9 第三阶段：Horton–Strahler 分支复杂度分层与 R9_tree(1,k) 谱系](05i_strahler.md)
- [05j　R9 第三阶段：同形状态对最小见证、互素周期同步与 K(s)=Θ(s²)](05j_pair_witness.md)
- [05k　R9 第四阶段：LOGCFL 边界、NC²-困难性与 Bienvenu 等 (2017) 严格对照](05k_logcfl_boundary.md)
- [05l　R9 第四阶段：受限分支阶数下的最小共同见证规模 W(s,k) 与压缩验证](05l_bounded_witness.md)
- [05m　R9 第四阶段专项修复与对抗性审查（针对提交 fc30f00）](05m_phase4_repair.md)
- [05n　R9 第五阶段（上）：精确零误差三分性、R6_tree,const(1,k) 七轨判据、三次分支阈值与固定二元字母表](05n_trichotomy_r6_const.md)
- [05o　R9 第五阶段（下）：固定与二进制多标记预算 d≥1 的三分性、八轨/七轨精确判据与 O(s⁴) 截断](05o_multimark_fixed_d.md)
- [06　混淆图、承诺与最优摘要判定](06_graphs.md)
- [06b　部分接口什么时候只需再取几次对数](06b_type_levels.md)
- [06c　一个位置的问题，为什么会有五种不同成本](06c_onepoint.md)
- [06d　把一个位置换成两个端点，误差成本可以多出一个等级](06d_intervals.md)
- [07　部分合法的有限状态问题可以实现每个有理幂](07_spectrum.md)
- [08　旧决定选择未来证据时，能否纠正过去](08_evidence.md)
- [08b　只有一次不可回滚的交互，能把错误降到任意小吗](08b_adaptive.md)
- [08c　干预会关闭未来证据时，期望核验次数的完整分级](08c_layers.md)
- [08d　时间、错误与控制器记忆可以怎样替换](08d_patience.md)
- [08e　当确证也会误报　可切换次数如何进入检验时间](08e_noise.md)
- [08f　初始取证权、最多能换几次、平均用了几次](08f_switches.md)
- [08g　相同的核验制度，哪些等待承诺可以一起兑现](08g_latency.md)
- [08h　把等待承诺与控制器记忆一起结算](08h_memory.md)
- [08i　同样的可观察性，什么时候需要平方数量的内部状态](08i_clock.md)
- [08j　当多份等待承诺必须一起兑现](08j_joint.md)
- [09　优先权审查与逐定理覆盖判断](09_prior_art.md)
- [09b　补充查新　从宽度分界到证据的成本](09b_further.md)
- [09c　递归观察模型的查新与降级记录](09c_observation.md)
- [09d　补充查新　先后、问题数量与控制器状态](09d_extensions.md)
- [09e　补充查新　从未获准者的结果到事后才指定的统计问题](09e_access.md)
- [09f　补充查新　R9 复杂性相变、同形兼容性与障碍文献](09f_r9_complexity.md)
- [10　纠正同一旧解释，补内容和重开机会的作用何时分离](10_prediction.md)
- [10b　只知道结果区间时，几档制度足以反驳机制](10b_doses.md)
- [10c　证据渠道不可比时，四档结论失效](10c_poset.md)
- [10d　要合看多少档制度才能发现矛盾](10d_paths.md)
- [10e　只有部分档案时，重新取得证据至少要花多少](10e_cost.md)
- [10f　递归观察的短期检验　同一次机会，先给还是后给](10f_timing.md)
- [10g　让谁看见哪一次未命中，可以识别什么](10g_moments.md)
- [10h　长期核验　外面多查一次，里面会少查多少](10h_tail.md)
- [10i　既要有核验权限，也要有样本　估计均值的精度极限](10i_precision.md)
- [10j　允许任意深核验时，样本费用的紧阶](10j_rate.md)
- [10k　人人都有可能被观察，是否已经足够](10k_tails.md)
- [10l　同一对象可以继续等，证据价值怎样改变](10l_retries.md)
- [10m　重试也有次数上限，能把未知部分压到多小](10m_ceiling.md)
- [10n　几轮没有回应，足以判断永不会出现吗](10n_arrivals.md)
- [10o　有一批人永远不能被看见，能检验到多小的比例](10o_detect.md)
- [10p　检出、估计与归因要付的代价并不相同](10p_mass.md)
- [10q　当补内容也能打开机会，重开也会带来不利证据](10q_access.md)
- [10r　只看获准者需两档，独立看见未获准者时可能要三档](10r_staircase.md)
- [10s　过去该留多少位，取决于事后还能查什么](10s_ownership.md)
- [10t　先抽样、后选制度范围，哪些保证需要多付一项对数](10t_sampling.md)
- [10u　看过审计报告才选问题，平均知道几位够不够](10u_selection.md)
- [10v　指定问题后还能核验几次，前期可以少取多少样本](10v_reopen.md)
- [10w　谁能挑问题，谁能在看题后取得反证](10w_jointaudit.md)
- [11　显式记录撤回后，历史还能做什么](11_synthesis.md)
- [11a　从条件间识别，到同一个系统能否有效](11a_validity.md)
- [11b　再评条件依赖性，控制哪一步才改变了什么](11b_reappraisal.md)
- [12　一个短暂的规则差，如何改变下一批可见证据](12_core.md)
- [12b　补什么内容，给谁重开，最后看谁](12b_gates.md)
- [13　下一步怎样决定做什么](13_agenda.md)
- [13b　如何区分机会、评价与规则的实际改变](13b_protocol.md)
- [14　OpenAI 数学库逐项核对](14_openai_math.md)
- [15　历史决定后续可见性时，存档和重开能相互替代多少](15_release.md)
- [16　一次开启一串反馈，能节省几位](16_savings.md)
- [17　不知道哪步被抹掉，只看末值能认回原历史吗](17_erasure.md)
- [17b　低保留率的识别、可能的例外与抽样上界](17b_residue.md)
- [18　研究沿革、责任与公开复现说明](18_provenance.md)
- [19　建议经过人才能写成规则，怎样检验这条路径](19_path.md)
- [19b　每次只记相邻两关，如何在线性时间检验整条链](19b_adjacent.md)
- [19c　每人只少一列，能漏掉多少条传导例外](19c_missing.md)
