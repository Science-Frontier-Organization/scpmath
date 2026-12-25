# 阶段总报告　过去的作用与修订成本

> 本报告记录截至第五阶段的结果。后续工作见[第六阶段目录](phase6/INDEX.md)和[勘误](phase6/EDITION.md)。<br>
> This report covers the project through Phase 5. See the [Phase 6 index](phase6/INDEX.md) and [corrections](phase6/EDITION.md) for subsequent work.

**2026-12-22 第五阶段（Phase 5A/5B）本地归档版**　[交接单](RESEARCH_HANDOFF.md) · [逐项复核](notes/01-04-history/01_review.md) · [R9 与 P vs NL](notes/05-automata/05g_p_vs_nl.md) · [同形兼容性与 Lean](notes/05-automata/05h_tree_pair.md) · [Strahler 分层](notes/05-automata/05i_strahler.md) · [最小见证与互素周期](notes/05-automata/05j_pair_witness.md) · [LOGCFL 边界与 NC²](notes/05-automata/05k_logcfl_boundary.md) · [W(s,k) 与压缩](notes/05-automata/05l_bounded_witness.md) · [第四阶段修复](notes/05-automata/05m_phase4_repair.md) · [精确三分与三次阈值](notes/05-automata/05n_trichotomy_r6_const.md) · [多标记固定/二进制 d](notes/05-automata/05o_multimark_fixed_d.md) · [R9 查新](notes/09-prior-work/09f_r9_complexity.md) · [九问重审](notes/11-14-methods/11b_reappraisal.md) · [来源与证据边界](notes/15-19-recovery/18_provenance.md)

**结论。** 一段历史在一个完整实验族中都无法被辨认，换到只动两个位置的新实验，仍可能必须保留线性位才能逐问回答。反过来，保留所有已经生产的证据，也可能无法回答当时未曾开放的机会会产生什么。前一个问题计量编码，后一个问题还要计量谁能观察、能否重开、重开后是否仍是同一目标。

## 一　数学主线

| 结果与证据 | 本轮裁决 |
|---|---|
| [R1–R6](notes/01-04-history/01_review.md)、[恰好与至多](notes/01-04-history/01b_exact.md) | 限幅单点的单调性与固定同向预算的压缩成立。至多 k 次同号中和为 Θ(k log₂(1+n/k))，一正一负即使只答一位也可为 Θ(n)。固定逐问误差不改该分离。全定义正则接口的离线精确三分按长度上包络陈述。 |
| [同向答案](notes/01-04-history/02_profile.md)、[段作用](notes/01-04-history/02b_segments.md)、[R7–R8](notes/01-04-history/03_blocks.md) | P/Q 编码族加公共尾块，在同一试验内全部非负或全部非正的额外实数干预下，整张末值表相同。例取 [0,16]、起点 10、门限 9，同时中和任选块第 1、6 步，最终得 8 或 11。m 位族额外精确成本恰 m，逐问随机仍线性。两种幅度各 950,272 组无冲突。 |
| [宽度](notes/01-04-history/03b_width.md)、[同号预算](notes/01-04-history/03c_budget.md)、[顺序](notes/01-04-history/03d_order.md) | 原 12g 是充分条件，给定构造带尾块的可分范围可放宽至宽度大于 9g。原构造、原样保持特定末值、允许换码的全局条件分列。顺序可以改变增长阶。不能把三参数实数表示直接当成常数位。 |
| [R9](notes/05-automata/05_local_codes.md)、[C5](notes/05-automata/05b_anchors.md)、[C9](notes/05-automata/05c_growth.md) | 补上可达、共同合法及任意串接后原单块充分。受限接口可逆向提取多段模板。字面对所有问题都必要的主张撤回。 |
| [条件信息](notes/01-04-history/04_information.md)、[混淆图](notes/06-07-interfaces/06_graphs.md)、[谱](notes/06-07-interfaces/07_spectrum.md) | 固定长度确定性精确按混淆图染色计价，已知旧表时按纤维分开。部分合法时相容可不传递，有迭代对数与有理幂等例。图表示和答题承诺是判定复杂度的一部分。 |
| [重开](notes/15-19-recovery/15_release.md)、[节省](notes/15-19-recovery/16_savings.md)、[抹除](notes/15-19-recovery/17_erasure.md)、[例外](notes/15-19-recovery/17b_residue.md) | 把可复制接续、连续读口、随机抹除与只看末值分开。额外观察可能节省存档，也可能仍有代数性歧义，不能用均值代表每个问题的可恢复性。 |

### R9 最后两次更新

s 为状态数，E 为显式边数，L 为输入表示长度。下表为字操作，空间按机器字计。所判定的是机器固定后 n≤N 的最坏离线摘要是否线性，未给最快算法。**已有完整文字证明，未完成全定理机器形式化。**

| 条件 | 严格上界及判据 |
|---|---|
| [C10](notes/05-automata/05d_background.md) 合法时单值，固定稀疏预算或每个公共侧词的候选问题数为多项式。允许部分域。精确或逐问固定误差小于 1/2 | NL 完全。确定性时间 O(L+s¹⁰+E¹⁰)，空间 O(L+s¹⁰)。共享背景分量，最省标记模板可限制在 2s¹⁰+s⁸+s² 列。 |
| [C11](notes/05-automata/05e_dense.md) 总定义同步机，问题可稠密，单向公币逐问固定 0<ε<1/2 | 线性当且仅当前缀式或后缀式增强索引模板存在。显式确定机 NL 完全，时间 O(L+s⁸+E⁸)，空间 O(L+s⁸)。承诺总定义单值的非确定机用十轨，时间 O(L+s¹⁰+E¹⁰)，空间 O(L+s¹⁰)，未计验证承诺。 |
| 无增强模板 | C11 证明 O((N+1)^α log(N+2))，某固定 α<1。整词相等说明不能改成零误差。字典序说明不能只找固定探针。[更强上界和失败尝试](notes/05-automata/05f_unfinished.md)均未证。 |

C10 核对 4,816 个局部成本、308 个整体判定。C11 的 296 台机、32,294 份关系与逐锚搜索相符。另核对 560 次搜索。920 组合成解码有 5,707 个局部位置仍不唯一，8,620 个要求的乘积都唯一。[Hybrid](proofs/Hybrid.lean)证明给定降秩与局部修补条件的整体替换，不涵盖分解森林、误差和路径构造。

### 2026-12-21–2026-12-22 追加阶段：R9 与 P vs NL（第一至五阶段归档）

五阶段研究未解决一般 `≤_m^L` 下的 `P vs NL`（亦未无条件分离 `NC²` 与 `LOGCFL`），但彻底闭合了树历史精确零误差三分性、`R6_{tree,const}` 判据、立方 vs 平方分支阈值分离、固定二元字母表归约与固定/二进制多标记 $d\ge 1$ 推广。按四级证据边界分别列示如下：

| 证据级别 | 结论范围 | 主要定位 |
|---|---|---|
| **Lean 4.19.0 形式化验证**（仅 `Std`，零 `sorryAx`） | 第一至四阶段 10 份 127 条（`TreePair`/`TreeGen`/`TreeIndex`/`Strahler`/`PairWitness`/`CoprimePeriod`/`SacMagma`/`BoundedWitness`/`LayeredMagma`/`Phase4Repair`）；**第五阶段新增 6 份 43 条**（`CoprimeTriple` 10 条、`TripleWitness` 8 条、`Type1TreeIDA` 7 条、`FixedBinTrie` 6 条、`CanonicalTreeRep` 7 条、`MultiMarkTemplate` 5 条；**总计 16 份 R9 源码 / 170 条审计核心定理**） | [proofs/](proofs/CoprimeTriple.lean)、[TripleWitness](proofs/TripleWitness.lean)、[Type1TreeIDA](proofs/Type1TreeIDA.lean)、[FixedBinTrie](proofs/FixedBinTrie.lean)、[CanonicalTreeRep](proofs/CanonicalTreeRep.lean)、[MultiMarkTemplate](proofs/MultiMarkTemplate.lean) 等 16 份 |
| **人工纸笔证明**（未获外部同行审定） | 第一至四阶段 `05g`–`05m`；**第五阶段 [05n](notes/05-automata/05n_trichotomy_r6_const.md)（T5.1–T5.6）与 [05o](notes/05-automata/05o_multimark_fixed_d.md)（独立核验 GPT 命题 A–C + T5.8 二进制 $d$ / $O(s^4)$ 截断 + T5.9 任意 $d\ge 1$ 七轨 `Type 1`）**：精确零误差三分性（全 $d\ge 1$）、`R6_{tree,const}(d,k)` 七轨刻画与全谱系复杂度、$K_{\mathrm{const}}^{\mathrm{det}}(s)=\Theta(s^3)$ vs $K_{\mathrm{lin}}(s)=\Theta(s^2)$、自包含 5 行 Fano `GT` 紧界、固定二元字母表 `A_bin` 与固定/二进制 $d$ 复杂度分类 | [05g](notes/05-automata/05g_p_vs_nl.md)–[05m](notes/05-automata/05m_phase4_repair.md)、[05n](notes/05-automata/05n_trichotomy_r6_const.md)、[05o](notes/05-automata/05o_multimark_fixed_d.md) |
| **离线 Python 复算** | `src/strahler.py`、`src/bounded_witness.py` 与**第五阶段新增 [src/trichotomy.py](src/trichotomy.py) → [data/trichotomy.json](data/trichotomy.json)**（4,334 脊柱穷举 `A_EQ ≤ 4`/`A_GT ≤ 5`、`A_bin` 正负例、4 个跨预算/跨分支多标记构造 + 50 组随机规范代表交叉核验 0 冲突、精确 TD 与方向 C 见证）；另会话内深度审计覆盖 117/120 GPT 跨预算复核（0 冲突）、2,950/2,950 `Type 1` MITM 复测（0 反例）与 950 对 Q5.1 精确 TD 扫描 | [strahler.py](src/strahler.py)、[bounded_witness.py](src/bounded_witness.py)、[trichotomy.py](src/trichotomy.py)、[trichotomy.json](data/trichotomy.json) |
| **开放猜想与剩余缺口** | 一般 `P vs NL`；$\mathrm{NC}^2 \stackrel{?}{=} \mathrm{AC}^1[\mathrm{NL}] \stackrel{?}{=} \mathrm{SAC}^2$；**Q5.1 逐问公币随机三分性与 `Type 3` 必要性（及随机三次阈值上界 $K_{\mathrm{const}}^{\varepsilon}(s)\stackrel{?}{=}O(s^3)$）**；中间区 $k=\Theta(\log\log n)$；$K_{\mathrm{lin}}(s)/s^2$ 之 $1/4$ vs $1/2$ 与 $K_{\mathrm{const}}^{\mathrm{det}}(s)/s^3$ 之 $1/27$ vs $1/6$ 常数缺口（Mantel 三角形障碍）；部分合法域树自动机；树版 C11；无序 `FO(TC_k)` 元数下界；`R6_det` 张量-和乐坍缩；C9 `ρ`；C12 自举 | [05g](notes/05-automata/05g_p_vs_nl.md)、[05k](notes/05-automata/05k_logcfl_boundary.md)、[05n](notes/05-automata/05n_trichotomy_r6_const.md) §4/§7、[05o](notes/05-automata/05o_multimark_fixed_d.md) §5 |

## 二　证据、预测及工程

[证据模型](notes/08-evidence/08_evidence.md)分开无读权、已丢失、未生产、仍有影响但不可溯源。对独立目标位，只有事前可记 l、只有事后可查 r、两者均可 u、均不可 f。在逐位取得和全量精确恢复下，b 位档案、h 次检查够用当且仅当 f=0、b≥l、h≥r、b+h≥l+r+u。若只能走一次路径，[不可回滚与控制器](notes/08-evidence/08b_adaptive.md)至[联合等待约束](notes/08-evidence/08j_joint.md)进一步分开平均时间、误报、切换及内部记忆。

[中层预测](notes/10-observation/10_prediction.md)的无条件版本被反例推翻。仅在响应能力 R、解释障碍 U 固定且机会障碍 V 单调、两项干预各解除一道障碍时，重开减补内容的有符号差满足 ΔD=E[RΔV]≥0。绝对差可缩小。只看获准者可以反号。[有序与偏序](notes/10-observation/10b_doses.md)、[反证见证](notes/10-observation/10d_paths.md)、[时点](notes/10-observation/10f_timing.md)、[低可见性](notes/10-observation/10n_arrivals.md)、[实际机会](notes/10-observation/10q_access.md)到[后选问题与补查](notes/10-observation/10w_jointaudit.md)把 F1–F24 的机制、期限、选择与样本成本分开。

[H1](notes/15-19-recovery/19_path.md)给出建议经签署到执行的整链检验，[H2](notes/15-19-recovery/19b_adjacent.md)由相邻表约束影响区间，[H3](notes/15-19-recovery/19c_missing.md)说明每人漏一列时，15 关仍可漏掉 7/8 的最少例外比例。路径相容不能证明某项建议确实获得制度权力。

原 35 例的 24 当下不同、9 同决定异权重、2 同群权重得到复核。9 例外加反馈可区分，限定必须先获准才有反馈时只有 3 例可启动。[四组 984 个合成世界](notes/11-14-methods/12_core.md)中，[跨人对照](notes/11-14-methods/12b_gates.md)有 16/72 对第三人结果改变，方向各 8。建议按[工程议程](notes/11-14-methods/13_agenda.md)及[验证协议](notes/11-14-methods/13b_protocol.md)分开内容、派生状态、机会、实际执行与独立评价，保存合法且最小的来源和撤回回执。只做离线检验，未实施上线改造。

## 三　理论修正、查新与投稿判断

撤回由“通用结构因果模型可表达”直接推得“研究贡献为零”的评语。仍保留两条批判。纯改名不增加预测限制。能解释一个结果也没有证明独占性。SCP 在提出条件变化的代价、区分证据生产和读权、选择联合记录及生成反例上已有明确增量。在强机制下能识别若干结构限制并拒绝不合表格。尚无证据证明现实预测优于预先冻结的竞争模型。[九问逐项修正](notes/11-14-methods/11b_reappraisal.md)与[可识别和能行动的差别](notes/11-14-methods/11a_validity.md)记录论证。人类意识、人格连续性、实际自我改进及制度权威仍超出证据。

**优先权。** A 表示已有同一定理，B 表示已有通用结果可直接推出，C 表示需另补关键证明，D 只表示本次没有找到覆盖。映射闭式、条件染色、索引下界工具、R6 的主要组合及 H2 的局部多面体要按 A/B 处理。R3–R5 的特定联合分离、R7–R8 的参数构造、C10–C11 的具体判据与协议、H3 的具体缺列公式以及 `05g`/`05h` 中标为 C/D 的相变与常数可达性构造仍按候选审稿，不认定全球首创。详见 [09](notes/09-prior-work/09_prior_art.md) 到 [09f](notes/09-prior-work/09f_r9_complexity.md) 和各篇末节。[OpenAI 数学库](notes/11-14-methods/14_openai_math.md)以 `25d68c071b4859f800ddbe07a3d51f37830104d2` 固定，756 个目录条目、381 个系列，44 份重点正文记录，8 篇逐项深读。未把目录检视当作全部全文审读。

| 独立论文候选 | 当前可用部分 | 尚缺 |
|---|---|---|
| 限幅过程的修订空间 | 同号与异号分离、无穷同向实验族、参数宽度及先后 | 进一步核对反射过程与动态算法先例，外部独立验算 |
| 正则问题的随机单向成本 | C10、C11 的逆向、可判定性、协议与反例 | 同步输入与传统通信分割的逐项查新，独立证明审查。C12 不作结论 |
| 证据生产与修订预算 | 不可回滚核验、挑题、重开、独立样本 | 明确谁可获得什么证据，以及假设失效时的稳健性 |
| 从建议到执行的路径 | 整表、相邻表、缺一列的识别界 | 对照既有传输和编码理论，真实制度中的独立验证 |
| 递归观察的中层预测 | 机制、反号和失败判据 | 预先固定竞争解释、外部样本和跨环境表现 |

## 四　封存范围

70 个 Python 主实验模块（含第五阶段新增 `trichotomy`）、26 份 Lean 4.19.0 源码（原 10 份 + 第一至四阶段 10 份 + 第五阶段 6 份），另有基线 6 组验证与版本记录。本轮第五阶段完整重跑基线验证、全部 70 个 Python 主实验模块与全部 26 份 Lean 形式化检查。数学证明、局部形式化、有限穷举、合成软件实验、待检验社会命题分别计证。程序和数据能重现数值，不能替代手写证明的外部同行审核。

发布使用项目名 SCP Math。早期 Codex 研究、其他 OpenAI 会话、外部独立模型（GPT 对 Q5.4 命题 A–C 之原始证明框架）与 2026-12-21–2026-12-22 第一至五阶段独立 AI 辅助研究参与了证明、对抗性复核、实现、Lean 形式化、查新和撰写；相关机构或模型提供方未作独立背书。用户提出研究目标并区分来源（见[来源记录](notes/15-19-recovery/18_provenance.md)）。本阶段本地检查点完成后暂停，待审阅后再决定是否推送公开仓库。
