# 分篇目录 · Catalogue

[主页 · Home](README.md) · [论文 · Papers](papers/README.md) · [成果去向 · Source map](papers/MAP.md) · [编号文稿 · Notes](notes/README.md) · [审查与复算 · Review](REVIEW.md) · [研究者声明 · Statement](RESEARCHER_STATEMENT.md)

本目录涵盖基线至第六阶段及 Phase 7B 冻结档。Phase 7A 暂缓。题名、指引均有中英文，正文保留原始书写语言。如有差异，以中文为准。文稿篇数、审查单元数与独立定理数应分别理解。<br>
This catalogue covers the baseline through Phase 6 and the frozen Phase 7B archive. Phase 7A remains paused. Titles and guides are bilingual. Technical texts retain their original languages. Chinese prevails in case of discrepancy. Unit counts do not measure independent theorems.

## Phase 7B　受限非确定性对数空间 · Restricted nondeterministic logspace

[概要 · Overview](research/phase7b/README.md) · [分项证据 · Register](research/phase7b/REGISTRY.md) · [交接 · Handoff](research/phase7b/PHASE7B_HANDOFF.md)

| 分类 · Category | 查阅入口 · Entry point |
|---|---|
| 7B-M1–M5　主论证 · Principal arguments | [分离 · Separation](research/phase7b/PROOFS.md) · [转移 · Transfer](research/phase7b/TRANSFER.md) · [模型 · Machines](research/phase7b/MACHINES.md) |
| 7B-C1–C4　推论与特化 · Consequences | [预算 · Rates](research/phase7b/RATES.md) · [顺序与投影 · Order and projections](research/phase7b/ORDER.md) |
| 7B-A、G、R、U　先例、反例、待审与未完成项 · Prior work, counterexamples, review and open items | [Phase 6 C](phase6/units/C.md) · [先例 · Literature](research/phase7b/LITERATURE.md) · [审计 · Audit](research/phase7b/AUDIT.md) |
| 机械证据 · Mechanical evidence | [范围 · Scope](research/phase7b/FORMAL.md) · [依赖 · Dependencies](research/phase7b/DEPENDENCIES.md) · [复现 · Replay](research/phase7b/REPLAY.md) |

## 第六阶段 · Phase 6

[全部 38 个单元 · All 38 units](phase6/INDEX.md) · [文献对照 · Prior work](phase6/LITERATURE_AUDIT.md) · [证据分级 · Evidence](phase6/EVIDENCE.md) · [复算指南 · Reproduction](phase6/REVIEW.md)

| 按问题查阅 · Browse by question | 示例 · Examples |
|---|---|
| [优先核查的六个问题 · Six priority questions](phase6/INDEX.md#priority) | [GEN](phase6/units/A.md) · [DAG](phase6/units/B.md) · [只读一次 / Read-once](phase6/units/C.md) · [随机加法 / Random addition](phase6/units/D.md) · [压缩树 / Compacted trees](phase6/units/E.md) · [匹配 / Matching](phase6/units/F.md) |
| [地址与见证 · Addresses and witnesses](phase6/INDEX.md#addresses) | [真实地址 / Honest addresses](phase6/units/J.md) · [对角限制 / Diagonal restrictions](phase6/units/K.md) |
| [负查询、单调性与闭包 · Negative queries, monotonicity and closure](phase6/INDEX.md#queries) | [RELGEN](phase6/units/M.md) · [Odd](phase6/units/N.md) · [冲突 / Conflicts](phase6/units/R.md) |
| [并行求值、拼接与读取结构 · Parallel evaluation, splicing and read structure](phase6/INDEX.md#structure) | [读取记录 / Occurrence graphs](phase6/units/CR.md) · [区间计费 / Interval charges](phase6/units/RU.md) |
| [环、秩与自动机 · Cycles, rank and automata](phase6/INDEX.md#cycles) | [成功运行 / Accepting runs](phase6/units/FR.md) · [双向读取 / Two-way reading](phase6/units/TW.md) |
| [与历史摘要的联系 · History summaries](phase6/INDEX.md#history) | [树历史与预言机深度 / Tree history and oracle depth](phase6/units/HI.md) |

## 基线至第五阶段 · Baseline through Phase 5

两篇[数学基线](#baseline)与 84 篇[编号文稿](notes/README.md)按原编号列出。可用编号或原文件名查找文稿。<br>
Browse the two [baseline texts](#baseline) and 84 [numbered notes](notes/README.md) below. All note IDs and filenames are unchanged.

[阶段报告 · Report](FINAL_REPORT.md) · [历史交接 · Historical handoff](RESEARCH_HANDOFF.md) · [更新 · Changes](CHANGELOG.md) · [第三方来源 · Third-party sources](THIRD_PARTY.md)

[历史与修订成本 · Histories and revision costs](#history)<br>
[字与树自动机 · Word and tree automata](#r9)<br>
[查询接口 · Query interfaces](#interfaces)<br>
[取证与控制 · Evidence and control](#evidence)<br>
[先例与更正 · Antecedents and corrections](#prior)<br>
[观察和抽样 · Observation and sampling](#observation)<br>
[理论边界与方法 · Scope and methods](#methods)<br>
[重开、抹除与传导 · Reopening, erasure and mediation](#recovery)

<a id="baseline"></a>

## 数学基线 · Baseline

- [初版数学基线的限幅闭式 · A closed form for clipping](baseline/03_dynamics.md)
- [纠正一次，还是纠正任意两次 · One correction or any two?](baseline/04_revision.md)
- [六组基线核对 · Six baseline checks](baseline/verify.py)

<a id="history"></a>

## 历史与修订成本 · Histories and revision costs

先固定允许的修订和误差，再比较所需位数。<br>
Fix the permitted edits and error criterion before comparing storage in bits.

| 编号 · ID | 中文原文 | English title |
|---|---|---|
| 01 | [对 R1–R9 的独立复审](notes/01-04-history/01_review.md) | [A second review of R1–R9](notes/01-04-history/01_review.md) |
| 01b | [恰好改 k 次，与至多改 k 次的相变](notes/01-04-history/01b_exact.md) | [Exactly k edits versus at most k](notes/01-04-history/01b_exact.md) |
| 02 | [同向干预的完整答案究竟记住了什么](notes/01-04-history/02_profile.md) | [What all same-direction interventions remember](notes/01-04-history/02_profile.md) |
| 02b | [三参数能表示多少种历史作用](notes/01-04-history/02b_segments.md) | [How many history effects can three parameters encode?](notes/01-04-history/02b_segments.md) |
| 03 | [两次中和能读出多少被遮住的历史](notes/01-04-history/03_blocks.md) | [Reading hidden history with two neutralizations](notes/01-04-history/03_blocks.md) |
| 03b | [两字母限幅器的完整宽度分界](notes/01-04-history/03b_width.md) | [The width classification for two-letter clipping](notes/01-04-history/03b_width.md) |
| 03c | [同号预算也有完整的宽度分类](notes/01-04-history/03c_budget.md) | [Width thresholds under a same-sign budget](notes/01-04-history/03c_budget.md) |
| 03d | [先撤哪一个，能改变所需位数的阶](notes/01-04-history/03d_order.md) | [How the order of reversals changes storage growth](notes/01-04-history/03d_order.md) |
| 04 | [有了旧实验的全部答案，还差多少位](notes/01-04-history/04_information.md) | [Additional bits after all earlier answers are known](notes/01-04-history/04_information.md) |

<a id="r9"></a>

## 字与树自动机 · Word and tree automata

从 R9 的适用条件读起。核对后期结论时，先读 05m 的修正，再读 05n、05o。<br>
Begin with the hypotheses of R9. Read the repairs in 05m before evaluating 05n and 05o.

| 编号 · ID | 中文原文 | English title |
|---|---|---|
| 05 | [什么时候线性空间必定来自能逐位读取的编码](notes/05-automata/05_local_codes.md) | [When does linear space imply a bitwise code?](notes/05-automata/05_local_codes.md) |
| 05b | [只看四个边界状态就能判定线性空间](notes/05-automata/05b_anchors.md) | [Detecting linear space using four boundary states](notes/05-automata/05b_anchors.md) |
| 05c | [从固定标记到增长预算　第二份逆向证明](notes/05-automata/05c_growth.md) | [A second converse and growing edit budgets](notes/05-automata/05c_growth.md) |
| 05d | [R9 再降阶，所有锚点只做一次最短路](notes/05-automata/05d_background.md) | [A shared shortest-path computation for all anchors](notes/05-automata/05d_background.md) |
| 05e | [查询任意稠密时，随机摘要何时必须线性](notes/05-automata/05e_dense.md) | [Randomized summaries under dense queries](notes/05-automata/05e_dense.md) |
| 05f | [暂停点、未证候选与失败路线](notes/05-automata/05f_unfinished.md) | [Unproved candidates and failed approaches](notes/05-automata/05f_unfinished.md) |
| 05g | [R9 与 P vs NL：树历史相变、精确零误差降阶与归约障碍](notes/05-automata/05g_p_vs_nl.md) | [R9, tree histories, zero error and obstacles to reductions](notes/05-automata/05g_p_vs_nl.md) |
| 05h | [R9 第二阶段：同形兼容性、常数可达性 P 完全性与 Lean 形式化](notes/05-automata/05h_tree_pair.md) | [Shape compatibility, constant reachability and Lean](notes/05-automata/05h_tree_pair.md) |
| 05i | [R9 第三阶段：Horton–Strahler 分支复杂度分层与 R9_tree(1,k) 谱系](notes/05-automata/05i_strahler.md) | [The Horton–Strahler hierarchy for tree histories](notes/05-automata/05i_strahler.md) |
| 05j | [R9 第三阶段：同形状态对最小见证、互素周期同步与 K(s)=Θ(s²)](notes/05-automata/05j_pair_witness.md) | [Shortest witnesses, coprime periods and quadratic growth](notes/05-automata/05j_pair_witness.md) |
| 05k | [R9 第四阶段：LOGCFL 边界、NC²-困难性与 Bienvenu 等 (2017) 严格对照](notes/05-automata/05k_logcfl_boundary.md) | [The LOGCFL boundary, NC²-hardness and the comparison with Bienvenu et al.](notes/05-automata/05k_logcfl_boundary.md) |
| 05l | [R9 第四阶段：受限分支阶数下的最小共同见证规模 W(s,k) 与压缩验证](notes/05-automata/05l_bounded_witness.md) | [Witness size and compressed verification at bounded order](notes/05-automata/05l_bounded_witness.md) |
| 05m | [R9 第四阶段专项修复与对抗性审查（针对提交 fc30f00）](notes/05-automata/05m_phase4_repair.md) | [Phase 4 repairs and adversarial checks](notes/05-automata/05m_phase4_repair.md) |
| 05n | [R9 第五阶段（上）：精确零误差三分性、R6_tree,const(1,k) 七轨判据、三次分支阈值与固定二元字母表](notes/05-automata/05n_trichotomy_r6_const.md) | [Exact trichotomy, the seven-track test, cubic thresholds and a binary alphabet](notes/05-automata/05n_trichotomy_r6_const.md) |
| 05o | [R9 第五阶段（下）：固定与二进制多标记预算 d≥1 的三分性、八轨/七轨精确判据与 O(s⁴) 截断](notes/05-automata/05o_multimark_fixed_d.md) | [Fixed and binary-encoded mark budgets and the quartic cutoff](notes/05-automata/05o_multimark_fixed_d.md) |

<a id="interfaces"></a>

## 查询接口 · Query interfaces

注意哪些输入和提问组合是合法的。<br>
Track which input and question pairs are legal.

| 编号 · ID | 中文原文 | English title |
|---|---|---|
| 06 | [混淆图、承诺与最优摘要判定](notes/06-07-interfaces/06_graphs.md) | [Confusion graphs, promises and optimal summaries](notes/06-07-interfaces/06_graphs.md) |
| 06b | [部分接口什么时候只需再取几次对数](notes/06-07-interfaces/06b_type_levels.md) | [Partial interfaces and iterated logarithms](notes/06-07-interfaces/06b_type_levels.md) |
| 06c | [一个位置的问题，为什么会有五种不同成本](notes/06-07-interfaces/06c_onepoint.md) | [Five costs for a one-position query](notes/06-07-interfaces/06c_onepoint.md) |
| 06d | [把一个位置换成两个端点，误差成本可以多出一个等级](notes/06-07-interfaces/06d_intervals.md) | [The cost of replacing a point with two endpoints](notes/06-07-interfaces/06d_intervals.md) |
| 07 | [部分合法的有限状态问题可以实现每个有理幂](notes/06-07-interfaces/07_spectrum.md) | [Rational powers at finite-state partial interfaces](notes/06-07-interfaces/07_spectrum.md) |

<a id="evidence"></a>

## 取证与控制 · Evidence and control

区分是否能观察、是否还有机会和能等多久。<br>
Separate observability, access to a new opportunity and the time available.

| 编号 · ID | 中文原文 | English title |
|---|---|---|
| 08 | [旧决定选择未来证据时，能否纠正过去](notes/08-evidence/08_evidence.md) | [Correcting the past when decisions control future evidence](notes/08-evidence/08_evidence.md) |
| 08b | [只有一次不可回滚的交互，能把错误降到任意小吗](notes/08-evidence/08b_adaptive.md) | [Error in an irreversible interaction](notes/08-evidence/08b_adaptive.md) |
| 08c | [干预会关闭未来证据时，期望核验次数的完整分级](notes/08-evidence/08c_layers.md) | [Expected checks when intervention removes future evidence](notes/08-evidence/08c_layers.md) |
| 08d | [时间、错误与控制器记忆可以怎样替换](notes/08-evidence/08d_patience.md) | [Time, error and controller memory](notes/08-evidence/08d_patience.md) |
| 08e | [当确证也会误报　可切换次数如何进入检验时间](notes/08-evidence/08e_noise.md) | [False confirmations and the number of switches](notes/08-evidence/08e_noise.md) |
| 08f | [初始取证权、最多能换几次、平均用了几次](notes/08-evidence/08f_switches.md) | [Initial access, permitted switches and average use](notes/08-evidence/08f_switches.md) |
| 08g | [相同的核验制度，哪些等待承诺可以一起兑现](notes/08-evidence/08g_latency.md) | [Which simultaneous latency guarantees are feasible?](notes/08-evidence/08g_latency.md) |
| 08h | [把等待承诺与控制器记忆一起结算](notes/08-evidence/08h_memory.md) | [Accounting for latency and controller memory together](notes/08-evidence/08h_memory.md) |
| 08i | [同样的可观察性，什么时候需要平方数量的内部状态](notes/08-evidence/08i_clock.md) | [When identical observability requires quadratically many states](notes/08-evidence/08i_clock.md) |
| 08j | [当多份等待承诺必须一起兑现](notes/08-evidence/08j_joint.md) | [Concurrent waiting-time guarantees](notes/08-evidence/08j_joint.md) |

<a id="prior"></a>

## 先例与更正 · Antecedents and corrections

本组的 A–D 表示文献覆盖关系，含义见各篇。<br>
The A–D codes here describe coverage by prior work. Use the legend in each paper.

| 编号 · ID | 中文原文 | English title |
|---|---|---|
| 09 | [优先权审查与逐定理覆盖判断](notes/09-prior-work/09_prior_art.md) | [Comparing individual claims with prior work](notes/09-prior-work/09_prior_art.md) |
| 09b | [补充查新　从宽度分界到证据的成本](notes/09-prior-work/09b_further.md) | [Further comparisons on width and evidence costs](notes/09-prior-work/09b_further.md) |
| 09c | [递归观察模型的查新与降级记录](notes/09-prior-work/09c_observation.md) | [Reassessing earlier claims on recursive observation](notes/09-prior-work/09c_observation.md) |
| 09d | [补充查新　先后、问题数量与控制器状态](notes/09-prior-work/09d_extensions.md) | [Prior work on order, query counts and controller states](notes/09-prior-work/09d_extensions.md) |
| 09e | [补充查新　从未获准者的结果到事后才指定的统计问题](notes/09-prior-work/09e_access.md) | [Missing access and statistics selected after collection](notes/09-prior-work/09e_access.md) |
| 09f | [补充查新　R9 复杂性相变、同形兼容性与障碍文献](notes/09-prior-work/09f_r9_complexity.md) | [Complexity transitions, shape compatibility and barriers for R9](notes/09-prior-work/09f_r9_complexity.md) |

<a id="observation"></a>

## 观察和抽样 · Observation and sampling

问题可以在取样前或取样后指定。条件不同，误差保证也不同。<br>
Check when the question is chosen relative to sampling and which error guarantee follows.

| 编号 · ID | 中文原文 | English title |
|---|---|---|
| 10 | [纠正同一旧解释，补内容和重开机会的作用何时分离](notes/10-observation/10_prediction.md) | [Updating information versus reopening opportunities](notes/10-observation/10_prediction.md) |
| 10b | [只知道结果区间时，几档制度足以反驳机制](notes/10-observation/10b_doses.md) | [How many regimes can refute a mechanism given interval outcomes?](notes/10-observation/10b_doses.md) |
| 10c | [证据渠道不可比时，四档结论失效](notes/10-observation/10c_poset.md) | [Incomparable channels and failure of the four-regime test](notes/10-observation/10c_poset.md) |
| 10d | [要合看多少档制度才能发现矛盾](notes/10-observation/10d_paths.md) | [How many regimes must be compared to reveal a contradiction?](notes/10-observation/10d_paths.md) |
| 10e | [只有部分档案时，重新取得证据至少要花多少](notes/10-observation/10e_cost.md) | [Cost of recovering evidence from partial records](notes/10-observation/10e_cost.md) |
| 10f | [递归观察的短期检验　同一次机会，先给还是后给](notes/10-observation/10f_timing.md) | [Does the order of access to the same opportunity matter?](notes/10-observation/10f_timing.md) |
| 10g | [让谁看见哪一次未命中，可以识别什么](notes/10-observation/10g_moments.md) | [What can be identified by disclosing selected misses?](notes/10-observation/10g_moments.md) |
| 10h | [长期核验　外面多查一次，里面会少查多少](notes/10-observation/10h_tail.md) | [External checks and later internal verification](notes/10-observation/10h_tail.md) |
| 10i | [既要有核验权限，也要有样本　估计均值的精度极限](notes/10-observation/10i_precision.md) | [Access, sampling and the cost of mean estimation](notes/10-observation/10i_precision.md) |
| 10j | [允许任意深核验时，样本费用的紧阶](notes/10-observation/10j_rate.md) | [Sharp sample costs at unbounded verification depth](notes/10-observation/10j_rate.md) |
| 10k | [人人都有可能被观察，是否已经足够](notes/10-observation/10k_tails.md) | [Does positive observation probability for everyone suffice?](notes/10-observation/10k_tails.md) |
| 10l | [同一对象可以继续等，证据价值怎样改变](notes/10-observation/10l_retries.md) | [Repeated attempts and the changing value of evidence](notes/10-observation/10l_retries.md) |
| 10m | [重试也有次数上限，能把未知部分压到多小](notes/10-observation/10m_ceiling.md) | [Residual uncertainty under a retry cap](notes/10-observation/10m_ceiling.md) |
| 10n | [几轮没有回应，足以判断永不会出现吗](notes/10-observation/10n_arrivals.md) | [Inferring nonarrival from repeated silence](notes/10-observation/10n_arrivals.md) |
| 10o | [有一批人永远不能被看见，能检验到多小的比例](notes/10-observation/10o_detect.md) | [Detecting a permanently unobserved group](notes/10-observation/10o_detect.md) |
| 10p | [检出、估计与归因要付的代价并不相同](notes/10-observation/10p_mass.md) | [Different costs for detection, estimation and attribution](notes/10-observation/10p_mass.md) |
| 10q | [当补内容也能打开机会，重开也会带来不利证据](notes/10-observation/10q_access.md) | [When information opens access and new access brings adverse evidence](notes/10-observation/10q_access.md) |
| 10r | [只看获准者需两档，独立看见未获准者时可能要三档](notes/10-observation/10r_staircase.md) | [Two regimes for those admitted and three with independent observation](notes/10-observation/10r_staircase.md) |
| 10s | [过去该留多少位，取决于事后还能查什么](notes/10-observation/10s_ownership.md) | [Storage as a function of later query access](notes/10-observation/10s_ownership.md) |
| 10t | [先抽样、后选制度范围，哪些保证需要多付一项对数](notes/10-observation/10t_sampling.md) | [Choosing a regime range after sampling](notes/10-observation/10t_sampling.md) |
| 10u | [看过审计报告才选问题，平均知道几位够不够](notes/10-observation/10u_selection.md) | [Average information available after choosing a question](notes/10-observation/10u_selection.md) |
| 10v | [指定问题后还能核验几次，前期可以少取多少样本](notes/10-observation/10v_reopen.md) | [Trading initial samples for later checks](notes/10-observation/10v_reopen.md) |
| 10w | [谁能挑问题，谁能在看题后取得反证](notes/10-observation/10w_jointaudit.md) | [Who selects the question and who can obtain counterevidence?](notes/10-observation/10w_jointaudit.md) |

<a id="methods"></a>

## 理论边界与方法 · Scope and methods

把形式化结论与需要另行收集数据的判断分开。<br>
Separate formal conclusions from claims requiring new observations.

| 编号 · ID | 中文原文 | English title |
|---|---|---|
| 11 | [显式记录撤回后，历史还能做什么](notes/11-14-methods/11_synthesis.md) | [What history can still do after explicit withdrawal](notes/11-14-methods/11_synthesis.md) |
| 11a | [从条件间识别，到同一个系统能否有效](notes/11-14-methods/11a_validity.md) | [From identification across conditions to effectiveness in one system](notes/11-14-methods/11a_validity.md) |
| 11b | [再评条件依赖性，控制哪一步才改变了什么](notes/11-14-methods/11b_reappraisal.md) | [Reassessing which intervention changed which outcome](notes/11-14-methods/11b_reappraisal.md) |
| 12 | [一个短暂的规则差，如何改变下一批可见证据](notes/11-14-methods/12_core.md) | [How a temporary rule changes subsequent evidence](notes/11-14-methods/12_core.md) |
| 12b | [补什么内容，给谁重开，最后看谁](notes/11-14-methods/12b_gates.md) | [Information, access and whose outcome is measured](notes/11-14-methods/12b_gates.md) |
| 13 | [下一步怎样决定做什么](notes/11-14-methods/13_agenda.md) | [Deciding what to study next](notes/11-14-methods/13_agenda.md) |
| 13b | [如何区分机会、评价与规则的实际改变](notes/11-14-methods/13b_protocol.md) | [Distinguishing opportunities, evaluations and rule changes](notes/11-14-methods/13b_protocol.md) |
| 14 | [OpenAI 数学库逐项核对](notes/11-14-methods/14_openai_math.md) | [An itemized comparison with the OpenAI mathematics archive](notes/11-14-methods/14_openai_math.md) |

<a id="recovery"></a>

## 重开、抹除与传导 · Reopening, erasure and mediation

先辨别观察对象能否重建，再读 19 系列的人为中介路径。<br>
Check what can be reconstructed before reading the series on human mediation.

| 编号 · ID | 中文原文 | English title |
|---|---|---|
| 15 | [历史决定后续可见性时，存档和重开能相互替代多少](notes/15-19-recovery/15_release.md) | [Storage and reopening when history controls visibility](notes/15-19-recovery/15_release.md) |
| 16 | [一次开启一串反馈，能节省几位](notes/15-19-recovery/16_savings.md) | [Bit savings from opening a chain of feedback](notes/15-19-recovery/16_savings.md) |
| 17 | [不知道哪步被抹掉，只看末值能认回原历史吗](notes/15-19-recovery/17_erasure.md) | [Recovering erased steps from a final value](notes/15-19-recovery/17_erasure.md) |
| 17b | [低保留率的识别、可能的例外与抽样上界](notes/15-19-recovery/17b_residue.md) | [Low retention, exceptional cases and sampling bounds](notes/15-19-recovery/17b_residue.md) |
| 18 | [研究沿革、责任与公开复现说明](notes/15-19-recovery/18_provenance.md) | [Provenance, responsibility and public reproducibility](notes/15-19-recovery/18_provenance.md) |
| 19 | [建议经过人才能写成规则，怎样检验这条路径](notes/15-19-recovery/19_path.md) | [Testing a recommendation that can change rules through a person](notes/15-19-recovery/19_path.md) |
| 19b | [每次只记相邻两关，如何在线性时间检验整条链](notes/15-19-recovery/19b_adjacent.md) | [A linear-time test using adjacent tables](notes/15-19-recovery/19b_adjacent.md) |
| 19c | [每人只少一列，能漏掉多少条传导例外](notes/15-19-recovery/19c_missing.md) | [How missing one column per person can conceal exceptions](notes/15-19-recovery/19c_missing.md) |
