# SCP Math 版本记录 · Change log

时间均按 UTC。早期工作先在本地完成，公开仓库从首次授权时开始保留提交。不能从导入次序或 Git 时间倒推独创性。详细脉络和勘误见[研究沿革](notes/15-19-recovery/18_provenance.md)及[阶段日志](data/log.tsv)。

## 2026-12-31　第一批论文小修 · Minor revisions to Papers I–VI

- [六篇修订稿](papers/revisions/2026-12-31/README.md)保留原编号与页数。点击定理、引理、命题和推论的编号可查看相应的 Lean 声明。[对照表](papers/revisions/2026-12-31/PROOFS.md)列出每项结论涉及的各条声明。<br>
  The [six revisions](papers/revisions/2026-12-31/README.md) preserve numbering and page counts. Each numbered result links to a Lean declaration. The [index](papers/revisions/2026-12-31/PROOFS.md) lists the corresponding declarations for all 77 results.
- 第一篇补引 Pothula 关于布尔语义只读一次下界的工作并致谢 Jukna 教授，第六篇同步更新相关工作。原公开稿和 Lean 源码保持不变。<br>
  Paper I cites Pothula’s work on the Boolean semantic read-once lower bound and thanks Stasys Jukna. Paper VI updates the related work accordingly. The archived PDFs and Lean sources are unchanged.

## 2026-12-29　公开稿核对 · Publication audit

- [论文首页](papers/README.md#fulltext)可直接打开七篇 [PDF 原文](papers/pdf/)。文件与当日核对的作者公开版逐字节相同。[增量评级与简评](papers/ASSESSMENTS.md)单独维护。<br>
  The [paper index](papers/README.md#fulltext) links to seven [PDFs](papers/pdf/) identical to the author-posted copies. [Assessments](papers/ASSESSMENTS.md) are maintained separately.
- [论文索引](papers/README.md)登记第一批六篇和 XI 4.0，标明 I、VI 的 arXiv 版本。24 个编号中 7 篇有公开全文，17 项待写或复核。<br>
  The [index](papers/README.md) records the first six papers and XI v4.0, including arXiv versions for I and VI. Seven of 24 entries have public texts.
- [逐篇核对](papers/AUDIT.md)区分原有证明、写作时新增的结论和验证边界。有限重试均值估计 [F14](papers/RESERVE.md#r11) 保留为独立备选。原研究文稿、冻结档与证据等级不变。<br>
  The [audit](papers/AUDIT.md) traces inherited results, extensions and verification scope. [F14](papers/RESERVE.md#r11) is a separate candidate. Research notes, frozen archives and evidence grades are unchanged.

## 2026-12-25　文稿归档与论文索引 · Research notes and paper index

- 将原根目录的 84 篇编号文稿移入 [notes](notes/README.md) 下的八个主题目录，保留编号与文件名。按旧路径查阅请使用[整理前的版本](https://github.com/Science-Frontier-Organization/scpmath/tree/c56a0373)。<br>
  The 84 numbered notes now live in eight topic folders under [notes](notes/README.md), with their original IDs and filenames. See the [previous layout](https://github.com/Science-Frontier-Organization/scpmath/tree/c56a0373) for old paths.
- 增加[论文与复核材料索引](papers/README.md)，更新相对链接和根目录校验清单。第六阶段与 Phase 7B 冻结档保持原样。<br>
  Added a [paper and evidence index](papers/README.md) and updated relative links and the root manifest. The frozen Phase 6 and Phase 7B archives are unchanged.

## 2026-12-23　Phase 7B 研究冻结 · Research freeze

- [Phase 7B](research/phase7b/README.md) 转入成果管理和独立审计，Phase 7A 继续暂缓。保留[交接](research/phase7b/PHASE7B_HANDOFF.md)与[成果清单](research/phase7b/REGISTRY.md)。<br>
  Phase 7B is frozen for records management and independent review. Phase 7A remains paused. See the [handoff](research/phase7b/PHASE7B_HANDOFF.md) and [register](research/phase7b/REGISTRY.md).
- 归档 65 个 Lean 数学源文件和复用 17 个第六阶段模块的[依赖链](research/phase7b/DEPENDENCIES.md)。全库检查入口加入本阶段清单及可选的内核重放。保留第六阶段 38 个单元原貌。<br>
  The archive adds 65 mathematical Lean sources with 17 imports from Phase 6, a manifest and optional kernel replay. All 38 Phase 6 units remain unchanged.
- [先例补记](research/phase7b/LITERATURE.md)记录了 1998 年已有的存在配额模型。受限输入访问结论不解决一般 L 与 NL 或 P 与 NL。<br>
  The [prior-art note](research/phase7b/LITERATURE.md) records the existential quota model from 1998. Restricted access results leave both L versus NL and P versus NL unsettled.

## 2026-12-23　第六阶段公开审查稿 · Phase 6 working papers

- 合并[第六阶段](phase6/README.md)，按 [38 个单元](phase6/INDEX.md)组织证明、实验、反例和[未决问题](phase6/BARRIERS.md)。保留截至第五阶段的文稿及其历史判断。<br>
  Added [Phase 6](phase6/README.md) with [38 review units](phase6/INDEX.md) linking proofs, experiments, counterexamples and [open questions](phase6/BARRIERS.md). Earlier texts preserve their historical assessments.
- 新增[中英研究者声明](RESEARCHER_STATEMENT.md)、[全库目录](CATALOG.md)、[统一复算入口](REVIEW.md)和[第六阶段勘误](phase6/EDITION.md)。双语材料以中文为准。<br>
  Added the [bilingual statement](RESEARCHER_STATEMENT.md), [catalogue](CATALOG.md), [combined offline checks](REVIEW.md) and [Phase 6 corrections](phase6/EDITION.md). The Chinese text prevails in case of discrepancy.
- 第六阶段的有限检验、纸笔论证与 [Lean 检查范围](phase6/FORMAL.md)分列。项目未解决一般 P 与 NL 问题，未主张学术优先权。<br>
  The new materials distinguish finite checks, written arguments and the [scope of Lean verification](phase6/FORMAL_SCOPE_EN.md). No resolution of P versus NL or priority claim is made.

## 2026-12-22　R9 第五阶段（Phase 5A/5B）　精确三分性、七轨 `Type 1`、三次分支阈值、固定二元字母表与多标记 $d\ge 1$ 推广

- **精确零误差三分性与正式 PDF 文献核验（[05n_trichotomy_r6_const.md](notes/05-automata/05n_trichotomy_r6_const.md) §1）**：逐页核验 Gallot–Lhote–Nguyễn 正式发表版 60 页 PDF（*TheoretiCS*, Vol. 5, Art. 20, Nov 27, 2026 / `arXiv:2501.10270v5`；统一修正 Phase 5A HTML 偏移编号为 Def 2.7, Thm 2.8, Def 2.14, Thm 2.15, Thm 3.8, Claim 3.10, Cor 3.11, Thm 3.12），将单份历史单标记答案表归约为 MSO 集合查询，证得 $B_{A,\le k}(N) \in \{O(1), \Theta(\log N), \Theta(N)\}$（T5.1，证据 B）。
- **$\mathrm{R6}_{\mathrm{tree,const}}(1, k)$ 七轨 `Type 1` Tree-IDA 精确刻画（[05n](notes/05-automata/05n_trichotomy_r6_const.md) §2、[Type1TreeIDA.lean](proofs/Type1TreeIDA.lean)）**：绕开双指数代表自动机，证明非常数信息需求等价于 7 轨单洞 `Type 1` 见证，确立固定 $k\ge 1$ $\mathrm{NL}$-complete、$k=\lfloor\gamma\log_2^c n\rfloor$ $\mathrm{AC}^c[\mathrm{NL}]$-complete / $\mathrm{NC}^{c+1}$-hard、可变/无界 $k$ $\mathrm{P}$-complete（T5.2）；1,250 台多样化自动机 / 2,950 个 `(A, k)` 对 MITM 全量复测 0 超时、0 反例。
- **立方 vs 平方最大有限分支阈值分离与自查修复（[05n](notes/05-automata/05n_trichotomy_r6_const.md) §3、[CoprimeTriple.lean](proofs/CoprimeTriple.lean)、[TripleWitness.lean](proofs/TripleWitness.lean)）**：构造全状态 $\le 7$ 节点可达之三互素周期机 $A_{\mathrm{EQ}}, A_{\mathrm{GT}}$ 并以 $S_3$ 无序三元组剪枝确立 $K_{\mathrm{const}}^{\mathrm{det}}(s)=\Theta(s^3)$（$s^3/27 - O(s^2) \le K_{\mathrm{const}}^{\mathrm{det}}(s) \le s^3/6 + O(s^2)$）与 $W_{\mathrm{triple}}(s)=2^{\Theta(s^3)}$，严格高于 $K_{\mathrm{lin}}(s)=\Theta(s^2)$（T5.3）。Phase 5B 对抗复核捕获并修正 Phase 5A 中 $A_{\mathrm{EQ}}$ `eval_0=D` 营救疏漏（4,334 条脊柱穷举实测 `rescues_from_D=952`，严格证得 `A_EQ ≤ 4`、`A_GT ≤ 5` 表），并严格拆分 $\kappa_{\mathrm{const}}^{\mathrm{det}} \le \kappa_{\mathrm{const}}^{\varepsilon} \le \kappa_{\mathrm{lin}}$，保留 $K_{\mathrm{const}}^{\varepsilon}(s) \ge s^3/27 - O(s^2)$ 而将随机三次上界降级为条件/猜想。
- **公币 `GT` 5 行 Fano 紧界、固定二元字母表与方向 A/C 探索（[05n](notes/05-automata/05n_trichotomy_r6_const.md) §4–§7、[FixedBinTrie.lean](proofs/FixedBinTrie.lean)）**：自包含 Fano 证明将 `A_ge1` / `A_GT` 公币逐问随机下界收紧至精确 $\Theta_\varepsilon(\log N)$（T5.4）；双字典树机 `A_bin` 在固定二元字母表 $\Sigma_X=\{0,1\}$ 下保持任意固定 $\gamma>0$ 之 `AC^c[NL]`-complete / `NC^{c+1}`-hard 并给出计数障碍 CE5.5（T5.6）；完成 Q5.1 950 对随机精确阈值维数复测（97/97 非 `Type 3` 对数机全 $\mathrm{TD}\le 4$）与方向 C 4-状态原群 `HS=5 > 4^2/4` 及 Mantel 三角形捷径分析。
- **独立复核并扩展 GPT Q5.4 至任意固定/二进制 $d\ge 1$（[05o_multimark_fixed_d.md](notes/05-automata/05o_multimark_fixed_d.md)、[CanonicalTreeRep.lean](proofs/CanonicalTreeRep.lean)、[MultiMarkTemplate.lean](proofs/MultiMarkTemplate.lean)）**：独立核验并机械化 GPT 命题 A/B/C（规范最小历史代表双射 + $(2d+1)$ 块空白锚点切割彻底消除 `05g` 固定 $d\ge 2$ 跨簇障碍；补测回收 GPT 跳过 37 例中的 34 例，117/120 零冲突）；新增 **T5.8**（`size`-最小 `G4` 双剪枝得预算无关 $O(s^4)$ HS 截断，结合固定 $k$ Pascal 多项式节点截断与 Knuth 广义 Dijkstra，将固定 $k$ `NL`-complete 与可变/无界 $k$ `P`-complete 推进至**二进制输入 $d$**）与 **T5.9**（$(4d+4)$ 块相邻空白对切割 + Subcase B2 加倍块归约确立任意 $d\ge 1$ 之 $\mathrm{R6}_{\mathrm{tree,const}}(d, k)$ 精确 7 轨 `Type 1` 刻画，117/120 零冲突）。
- **形式化与确定性回归**：新增 6 份无 mathlib Lean 4.19.0（仅 `Std`）源码共 **43 条**审计核心定理（仓库 R9 线累计 **170 条**，全库共 **26 份** `.lean` 文件，零警告、零 `sorryAx`）；新增离线确定性验证模块 [src/trichotomy.py](src/trichotomy.py) → [data/trichotomy.json](data/trichotomy.json)（注册入 [run.py](run.py)，全库共 70 个 Python 模块）；同步更新 `09f`、`README`、`FINAL_REPORT`、`RESEARCH_HANDOFF`、`18_provenance` 与 `SHA256SUMS`。本地建立第五阶段检查点提交与标签，等待进一步审阅后再行远程发布。

## 2026-12-22　R9 第四阶段复核修订（针对 `5abb49a` 独立复核）

- **核心衔接修复（[proofs/LayeredMagma.lean](proofs/LayeredMagma.lean)、[proofs/Phase4Repair.lean](proofs/Phase4Repair.lean)）**：将两文件中 `liftShape .leaf` 由 5 节点梳树（无法生成 `V`）修正为 **3 节点樱桃 `.node .leaf .leaf`**（保留 5 节点树专作脊柱底座 `W`）；移除存在前提偏差的 `pad_lift_spine_hs_bound`，新增 `allVTree_liftShape_evalU`、`liftGenTree_evalU`、`magma_to_pad_rpair`、`padEncodeTree_hs_le`、`padEncodeTree_readout`、`padEncodeTree_ansTable_injective` 与端到端总定理 **`magma_to_pad_index_family`**（`Phase4Repair.lean` 增至 **25 条**定理，全仓 R9 Lean 定理累计 **127 条**，零 `sorryAx`），直接从原群生成树（`HS ≤ B + 1`）经单次提升与填充嵌入证出 `RPairLePad` 精确达 **`B + 2`** 及同一对树拼接 5 节点 `W` 底座得 `HS ≤ B + 3` 单射 `INDEX` 族。
- **六项精确修正与纯整数简化（[05m_phase4_repair.md](notes/05-automata/05m_phase4_repair.md)、[05k_logcfl_boundary.md](notes/05-automata/05k_logcfl_boundary.md)、[05l_bounded_witness.md](notes/05-automata/05l_bounded_witness.md)）**：统一漏洞 C 表述（“旧构造依赖精确门深度表，未证明满足 `FL`”），修正 DFS 顶点数精确上界为 **`3(3^{H+1}-1)/2`**（完全展开 `H=1..4` 精确 `12, 39, 120, 363`），修正 $U = s(s+1)/2-1 \le s^2$，修正 `CoprimePascal` 字母表规模为 `(m+n)(k+1)+1`（仅内部转移忽略标签），修正 `A_ge1` 随机下界索引为前缀长度 `ℓ ∈ {0..m}` 与 `1[q < ℓ]`，并改用纯整数 `d₀ = ⌈log₂ N⌉, D = a d₀^{c+1}, B = a d₀^c` 简化 `FL` 填充参数。
- **回归强化（[src/bounded_witness.py](src/bounded_witness.py) → [data/bounded_witness.json](data/bounded_witness.json)，9,484 字节）**：新增独立全状态对填充 DP `cp_min_witness_dp_with_pad`（9 组 `Q_full²` 实测通过）、完全二叉展开 DFS 计数 `H = 1..4`、3 节点樱桃 vs 5 节点梳树测试、`B = 1` 双守卫边 `v0→v1→v2` 最小 `HS = 3` 闭包测试、两元素 `GEN` 重复脊柱 `1..5` 次（4 种填充配置均正例 `[3,5,9,17,33]`、否例 `[3,3,3,3,3]`）。

## 2026-12-22　R9 第四阶段专项修复　漏洞 A/B/C 修复、`AC^c[NL]` 规范化与 `Phase4Repair.lean`

- **漏洞 A 修复（可达死状态填充 `PadState` 与字母表填充 `AlphaPad`，[05m_phase4_repair.md](notes/05-automata/05m_phase4_repair.md) §1）**：修复提交 `fc30f00` 之 [05k_logcfl_boundary.md](notes/05-automata/05k_logcfl_boundary.md) §2.3 使用“孤立死状态”破坏全状态 $\le 5$ 节点可达性的缺陷。改用 5 节点显式可达死状态 `D_i`（`(L, V, d_i) ↦ D_i`，严格满同态投影不变）并给出 `AlphaPad` 备选方案，补全 $N \ge 4$ 之精确 $K$ 取整公式与小 $N$ 查表，显式限定于大字母表模型（不外推至固定常数字母表）。
- **漏洞 B 修复（波及 [05i_strahler.md](notes/05-automata/05i_strahler.md) §1 与定理 3.1(2) 及 [05k_logcfl_boundary.md](notes/05-automata/05k_logcfl_boundary.md) §1，[05m_phase4_repair.md](notes/05-automata/05m_phase4_repair.md) §2）**：构造并形式化 5 状态二元反例 $A_{\mathrm{first1}}$ 与阈值变体 $A_{\mathrm{ge1}}$（及 $\le 3$ 节点全可达变体 $A_{\mathrm{first1}}^{\le 3}$），在 `HS = 1` 左梳 `leftComb m` 上精确得 $m + 1$ 张互异答案表（精确零误差 $\Theta(\log N)$；`A_ge1` 在公币逐问随机误差下经二分 + Fano 自包含证得 $\Omega_\varepsilon(\log N / \log\log N) = \omega(1)$），而在任意骨架上至多 $\mathrm{leftDepth}(S) + 1$ 张表（$O(\log N) = o(N)$，无 8 轨可重复脊柱模板）。将 `05i` 定理 3.1(2) 之 “$O_{s,k}(1)$ 表数”正式撤回并降级为 **$o(N)$**；修正 `05k` §1 语言定义与极性，另立 **Q3.4（$\mathrm{R6}_{\mathrm{tree,const}}(1, k)$）**；核查 `05`/`05b`/`05d`/`05e`/`05g`/`05h`/`05j` 均未受污染，H1–H4、$\kappa = \kappa_{\mathrm{template}}$、$K(s) = \Theta(s^2)$ 与 `NC²`-hardness 严格保留。
- **漏洞 C 修复（扩审新检，[05m_phase4_repair.md](notes/05-automata/05m_phase4_repair.md) §3）**：将 [05k](notes/05-automata/05k_logcfl_boundary.md) §2.3 与 [src/bounded_witness.py](src/bounded_witness.py) 中非 `FL` 的按门深度 `d(g)` 分层替换为标准 `FL` **`(t, g)`-副本严格分层**（无需计算深度，含过估 `D_bound` 验证），并将 DFS 切片建图改为无栈无访问集合 `FL` 枚举。
- **审查 D 与 E（[05m_phase4_repair.md](notes/05-automata/05m_phase4_repair.md) §4–§5）**：给出 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n))$ 完整形式定义与双轨 `IS` 补运算展开，明确对齐既有 `L`-uniform 单位深度 `NL` 预言机电路类 **$\mathrm{AC}^c[\mathrm{NL}]$**（Wilson 1987；对照 Cook 1985 `NC¹(NL)`），不作新复杂性类宣称；复核并收紧 [05l_bounded_witness.md](notes/05-automata/05l_bounded_witness.md) 之 `W(s, k)` 证明（1 节点叶可达精确 $s \ge 5k + 6$ 填充、警示固定 $k$ 常数不可外推、收紧误差项至 $2c\log_2^2 s - 3c\log_2 s\log_2\log_2 s - O_c(\log_2 s) \le \log_2 W \le 2c\log_2^2 s - c\log_2 s\log_2\log_2 s + O_c(\log_2 s)$，精确整数表扩至 $s = 2^{100}$）。
- 新增无 mathlib Lean 4.19.0（仅 `Std`）形式化文件 [proofs/Phase4Repair.lean](proofs/Phase4Repair.lean)（**19 条**核心定理，零错误、零警告、零 `sorryAx`）；升级 [src/bounded_witness.py](src/bounded_witness.py) / [data/bounded_witness.json](data/bounded_witness.json)（8,506 字节），永久纳入漏洞 A/B/C 回归测试与通用 8 轨模板 BFS 检验；同步更新 `05k`、`05i`、`05g`、`05l`、`09f`、`README`、`FINAL_REPORT`、`RESEARCH_HANDOFF`、`18_provenance` 与 `SHA256SUMS`。全量重跑基线 6 组、全部 69 个 Python 模块及全部 20 份 Lean 4.19.0 文件。本修复仍属 AI 辅助研究记录，无外部同行审定，暂不启动第五阶段。

## 2026-12-22　R9 第四阶段　`LOGCFL` 边界、`NC²`-hardness、$W(s, k)$ 紧界与 Bienvenu 等 (2017) 对照

- **困难性升级与 `LOGCFL` 条件反驳**（[05k_logcfl_boundary.md](notes/05-automata/05k_logcfl_boundary.md)）：将第三阶段 `SAC^c`-hardness 提升至无界扇入 `AC^c`-hardness（左梳 `AND` 仅令 `HS` 加 `+1`），并进一步通过 `FL` 严格分层 + 深度 `d₀ = ⌈β log₂ N⌉` 无栈有限 DFS 切片图 + 分层守卫图（`STCON`）原群证明：对**任意固定常数 $\gamma > 0$**，普通语言 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2 n \rfloor)$ 均为 **$\mathrm{NC}^2$-hard**（保留 $\le 5$ 节点全状态显式见证），且精确刻画为 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log n))$-complete，夹在 $\mathrm{NC}^2 \subseteq \mathsf{NL}\text{-}\mathsf{Depth}(O(\log n)) \subseteq \mathrm{SAC}^2 \cap \mathrm{NSPACE}[O(\log^2 n)] \cap \mathrm{DSPACE}[O(\log^3 n)] \cap \mathrm{P}$ 之间；故若属 `LOGCFL` 则推出 $\mathrm{NC}^2 = \mathrm{AC}^1 = \mathrm{LOGCFL} = \mathrm{SAC}^1$。
- **Bienvenu et al. (2017) 完整正文逐问审查**（[05k_logcfl_boundary.md](notes/05-automata/05k_logcfl_boundary.md) §4）：核验 `Vol-1879/paper64.pdf` 及完整证明版 `arXiv:1702.03358v2` 的定理 1、定理 2、引理 4/5（Huffman 编码）与 `logarithmic skinny depth`；给出固定 $k$ 线性化与一般 $k$ 重复平方 $\Pi_{A,k}^{\mathrm{sq}}$（宽度 `6`、`sd = Θ(k log s)`、在 $k = \Theta(\log n)$ 处重现第 5 页右图指数权重梯子得 `sd = Θ(log² n)`）的精确映射，并逐条回答五项迁移性与原创性问题。
- **$W(s, k)$ 精确 Pascal 双侧紧界与压缩分离**（[05l_bounded_witness.md](notes/05-automata/05l_bounded_witness.md)）：建立保 `HS` 无序对剪枝上界 $W(s, k) \le 2 \sum_{j=0}^{k} \binom{s(s+1)/2-1}{j} - 1$ 与 `CoprimePascal(m, n, k)` 匹配下界（`pascalTree(mn-1, k)` 精确打满），确立固定 $k \ge 1$ 时 $W(s, k) = \Theta_k(s^{2k})$、$k = \lfloor c \log_2 s \rfloor$ 时 $\log_2 W(s, k) = (2c \pm o(1)) \log_2^2 s$（首项常数 $2c$ 紧匹配）；同时证明共享骨架 DAG 见证仅需 $\le s^2(k+1)$ 节点，严格区分显式树 / 压缩 DAG / 带标注 `L` 验证 / 无标注 `P`-complete 求值 / 构造与 `NAuxPDA` 无法使用工作带随机查询的机理。
- 新增两份无 mathlib Lean 4.19.0（仅 `Std`）形式化文件：[proofs/BoundedWitness.lean](proofs/BoundedWitness.lean)（13 条定理）与 [proofs/LayeredMagma.lean](proofs/LayeredMagma.lean)（12 条定理），零错误、零警告、零 `sorryAx`；新增独立 Python 验证模块 [src/bounded_witness.py](src/bounded_witness.py) 与 [data/bounded_witness.json](data/bounded_witness.json)（注册入 [run.py](run.py)），涵盖 `CoprimePascal` 精确 DP、7 边界 + 60 随机 `AC` 电路、`depth4_d0_2`/非平凡 `depth6_d0_3`（实测 `max_out_hs = 3 < 6`）+ 40 随机 `NC²` 切片电路、Bienvenu `skinny depth` 实算及 20 台随机 3/4 状态机共享 DAG 检验。
- 同步更新 [05i_strahler.md](notes/05-automata/05i_strahler.md)、[09f_r9_complexity.md](notes/09-prior-work/09f_r9_complexity.md)、[README.md](README.md)、[FINAL_REPORT.md](FINAL_REPORT.md)、[RESEARCH_HANDOFF.md](RESEARCH_HANDOFF.md)、[18_provenance.md](notes/15-19-recovery/18_provenance.md) 与 [SHA256SUMS](SHA256SUMS)。全量重跑基线 6 组、全部 69 个 Python 主实验模块及全部 19 份 Lean 4.19.0 文件。本阶段仍属 AI 辅助研究记录，无外部同行审定，未宣称解决一般 `P vs NL`。

## 2026-12-21　R9 第三阶段修复　SAC→GEN 单值原群编码修复、SacMagma.lean 与扩审回归

- 修复提交 `4aa960d` 中被独立审查检出的 [src/strahler.py](src/strahler.py) `check_sac_magma()` 验证漏洞：初版用 `op[('x0','x1')]='o1_1'` 编码 OR 门（实为 AND 语义，全真输入掩盖缺陷）；在 `B = {'x0'}` 下复现反例（原电路输出 `1`，旧闭包仅为 `['bot', 'x0']` 不含 `top`），并永久写入回归测试 `buggy_counterexample`。
- 改用不相交载体 `{bot, gate g, sel g, tag g, wire g}` 的全定义单值 `GEN` 原群编码（严格处理共享输入、扇出、重复操作数、相同输入对之多个 AND 门、空 `OR()`、`CONST0`/`CONST1` 与负文字），补齐确定性对数空间 `FL` 归约证明与精确 HS 界（原群 `≤ andDepth+1`、抬升 `+2`、脊柱 `+3`）；复核确认 `SAC^c`-hardness、`LOGCFL`-hardness、H1–H4 与两项渐近紧界均保留且无须降级。
- 新增独立 Lean 4.19.0（仅 `Std`）形式化文件 [proofs/SacMagma.lean](proofs/SacMagma.lean)（9 条定理，含可靠性、完备性、HS 界、语义等价、抬升与脊柱界及原四输入电路反例核验，零 `sorryAx`）。
- 扩审增强 [src/strahler.py](src/strahler.py) 与 [data/strahler.json](data/strahler.json)：穷举原四输入电路全部 16 种真值组合、8 个边界电路（含 `fanin8_or` 实测 `min_hs=1`）、80 个确定性随机 DAG 电路 × 8 赋值（640 次运行、10,168 次逐门核验）；新增 `check_stcon_h2_h4()` 验证 `A_G` 正例（`r+2` 块长，`HS=1`）与否例（9 种 1–4 叶骨架联合符号 DP，最大 2 表）；泛化 `has_hs_template` 移除硬编码状态名，补齐左右双侧标记符号无关断言、精确 $P_6$ 状态集、16 组鸽巢紧性反例、锐例 `tight3`（实测最大最小高度 `5 = s(s+1)/2-1`）及 100 台随机 3/4 状态自动机核验。
- 修正 [05i_strahler.md](notes/05-automata/05i_strahler.md) 两处正文笔误（`A_G` 位块长 `r+1 → r+2` 与 §3 Ramsey 阈值常数 `R_{\mathrm{Ramsey}}(s)`）及 [05j_pair_witness.md](notes/05-automata/05j_pair_witness.md) L6 偶数 `s` 证明（改用孤立死状态 `D'`），同步更新 [09f_r9_complexity.md](notes/09-prior-work/09f_r9_complexity.md)、[FINAL_REPORT.md](FINAL_REPORT.md)、[RESEARCH_HANDOFF.md](RESEARCH_HANDOFF.md)、[18_provenance.md](notes/15-19-recovery/18_provenance.md)、[README.md](README.md) 与 [SHA256SUMS](SHA256SUMS)（258 条记录）。重跑基线 6 组、全部 68 个 Python 模块及全部 17 份 Lean 4.19.0 文件。本修复仍属 AI 辅助研究记录，无外部同行审定，暂不启动第四阶段。

## 2026-12-21　R9 第三阶段　Horton–Strahler 分支复杂度、$K(s)=\Theta(s^2)$ 与 Lean 4.19.0 形式化

- 引入历史分支复杂度 $\mathrm{HS}(T)$ 与受限问题 $\mathrm{R9}_{\mathrm{tree}}(1, k)$（[05i_strahler.md](notes/05-automata/05i_strahler.md)）：建立单洞上下文重复稳定化、`monotone_const_subinterval` 鸽巢引理及 $R_0/R_{k+1}$ 一维闭包、精确阶数 4 轨 $R_{\mathrm{mark}}$、2 轨 $Q_{\mathrm{sep}}$ 与 8 轨脊柱模板分层算法（非确定性空间 $O((k+1)\log n)$，严格区分固定 $k$ 与可变 $k$）。
- 完整证明 H1–H4（不含一般 $\mathrm{P}$ vs $\mathrm{NL}$ 宣称）：$k=0$ 恒为常数；固定 $k\ge 1$ 为 $\mathrm{NL}$-complete（以显式 $\le 3$ 节点见证的 `STCON` 归约机 $A_G$ 确立）；$k=O(\log^c n)$ 为 $\mathrm{SAC}^c$-hard 且属 $\mathrm{NSPACE}[O(\log^{c+1} n)]\cap\mathrm{P}$（$\mathrm{R9}_{\mathrm{tree}}(1,O(\log n))\in\mathrm{LOGCFL}$ 保持开放）；可变 $k$（一元与二进制编码，利用 $O(s^2)$ 安全截断）在显式 $\le 5$ 节点见证下仍为 $\mathrm{P}$-complete。
- 证明无序对正反序剪枝上界（`height, HS ≤ s(s+1)/2 - 1`、`R_mark ≤ s(s+1)/2`、模板统一阶数 `≤ s(s+1)/2 + 1`）与互素周期同步自动机 $A_{m,n}$ 之引理 L1–L6（[05j_pair_witness.md](notes/05-automata/05j_pair_witness.md)），确立 $s^2/4-O(s)\le K(s)\le s^2/2+O(s)$ 与 $W_{\mathrm{pair}}(s)=2^{\Theta(s^2)}$，严格区分固定自动机 $\Theta_{m,n}(N)$ 与 $2^{\Theta(s^2)}$ 模板常数，并明确标注 $1/4$ vs $1/2$ 常数缺口。
- 新增三份独立 Lean 4.19.0（仅 `Std`）形式化文件：[proofs/Strahler.lean](proofs/Strahler.lean)（15 条定理）、[proofs/PairWitness.lean](proofs/PairWitness.lean)（8 条定理）、[proofs/CoprimePeriod.lean](proofs/CoprimePeriod.lean)（18 条定理），共 41 条核心定理通过 `#print axioms` 核验且零 `sorryAx`；新增离线确定性验证模块 [src/strahler.py](src/strahler.py) 与规范结果 [data/strahler.json](data/strahler.json)（并注册入 [run.py](run.py)）。
- 更新查新台账 [09f_r9_complexity.md](notes/09-prior-work/09f_r9_complexity.md)（补入 Ershov、FRV、Paterson–Hewitt、Esparza–Kiefer–Luttenberger、Esparza–Luttenberger–Schlund、Ganardi–Lohrey、Ruzzo、Venkateswaran、Salomaa、Gruska 等先例），同步更新 [FINAL_REPORT.md](FINAL_REPORT.md)、[RESEARCH_HANDOFF.md](RESEARCH_HANDOFF.md)、[README.md](README.md)、[18_provenance.md](notes/15-19-recovery/18_provenance.md) 与 [SHA256SUMS](SHA256SUMS)（257 条记录）。重跑基线 6 组、全部 68 个 Python 主实验模块及全部 16 份 Lean 4.19.0 文件验证。本阶段成果包含 AI 辅助推导与形式化（尚无外部同行审定）。

## 2026-12-21　R9 第二阶段　同形兼容性、05g 四项修订、Lean 4.19.0 形式化与归档发布

- 证明即使全状态均具有至多 5 节点的显式无标记生成树见证，`R9_tree(1)` 与 `R_pair` 成员判定在 `≤_fo` 与 `≤_m^L` 下仍保持 P 完全（引理 A–E，见 [05h_tree_pair.md](notes/05-automata/05h_tree_pair.md)）。
- 建立反方向复杂度分解定理：承诺正确 `R_pair` 表下 `R9_tree(1)` 为 NL 完全（4 轨 `R_mark`、2 轨 `Q_sep` 与内联 8 轨脊柱搜索），而验证最小不动点 `R = R_pair(A)` 为 P 完全（即便承诺 `Φ_A(R)=R` 且全状态至多 5 节点可达）。
- 复核并修订 [05g_p_vs_nl.md](notes/05-automata/05g_p_vs_nl.md)：修正定理 2 贪心簇划分计数错误（重置为 1 在 `k=3, N=7` 给出 3 标记 `> N/k`，改为重置为 0 得 `|B| ≤ 3N/k`、每簇 `≤ k-1`、簇总数 `≤ 6N/k`）；补全活跃簇路径引理 `a(u)+2 ≤ 4·2^{L(u)}`；将固定 `d ≥ 2` 的二分性与 P 上界明确降级为猜想；修正定理 5 及路线 D 中关于相对化、自然证明与代数化适用边界的表述；收紧定理 2(4) 有序/无序二元字母表与定理 4(1) 共同前后文表述。
- 新增三份独立 Lean 4.19.0（仅 `Std`）形式化文件：[proofs/TreePair.lean](proofs/TreePair.lean)、[proofs/TreeGen.lean](proofs/TreeGen.lean)、[proofs/TreeIndex.lean](proofs/TreeIndex.lean)（共 27 条核心定理通过 `#print axioms` 检查，无 `sorryAx`）。
- 新增两阶段统一查新台账 [09f_r9_complexity.md](notes/09-prior-work/09f_r9_complexity.md)，同步更新 [FINAL_REPORT.md](FINAL_REPORT.md)、[RESEARCH_HANDOFF.md](RESEARCH_HANDOFF.md)、[README.md](README.md)、[18_provenance.md](notes/15-19-recovery/18_provenance.md)、[09_prior_art.md](notes/09-prior-work/09_prior_art.md) 与 [SHA256SUMS](SHA256SUMS)。重跑基线 6 组、全部 67 个 Python 主实验模块及全部 13 份 Lean 4.19.0 文件验证。本阶段成果包含 AI 辅助推导与形式化（尚无外部同行审定），归档后暂停，暂不开始第三阶段研究。

## 2026-12-21　R9 与 P vs NL　独立复核、树历史相变与精确零误差降阶

- 逐项独立复核 C5、C10、C11 的 NL 完全性证明，并加强为固定二元字母表下与 STCON 的一阶等价（`R9 ≡_fo STCON`）。
- 新增树历史版本 R9_tree(1) 的单洞上下文脊柱模板二分性与 P 完全性证明，刻画词历史（NL 完全）与树历史（P 完全）之间的精确代数相变。
- 将精确零误差 R6 的常数 vs 对数边界（R6_det,const）由 2^{O(s²)} 确定化降至 9 轨 NL 完全；将精确线性边界（R6_det）上界压至 PSPACE 并定位配对关系半群核的 Rees 和乐障碍。
- 给出单调 NC 归约与无序 FO(TC+C) 归约下 R9_word 非 P 完全的无条件证明、六组反例与五项后续开放命题。本轮仅为纯文字证明与查新，未新增 Python 或 Lean 代码。

## 2026-12-20　暂停交付　研究续接和证据分级

- 冻结 C11 及以前的结果，另存 C12 草案、失败路线和待核条件。没有把草案计入定理。
- 汇总研究报告、适用范围、复现环境、证据等级和恢复步骤。

## 2026-12-20　C11　全定义稠密问题的随机线性判据

- 把前缀和后缀两种增强索引模板变成双向定理。无模板时用行指纹、已知位置的擦除恢复和分解森林给出次线性协议。
- 显式确定机八轨，承诺总定义且单值的显式非确定机十轨。比较 296 台机器的代数与路径判定，另做 560 次搜索和 920 组合成解码。Lean 核查混合前后文的局部到整体推理。

## 2026-12-20　C10　把所有 R9 锚点的判定合成一次搜索

- 显式同步机的确定性判定降到 O(L+s¹⁰+E¹⁰) 字操作，最短费用模板可限制为 2s¹⁰+s⁸+s² 列。保留 C5 的原推导。
- 形式化换锚点的费用引理。独立比较 4,816 个锚点及 308 个全图判定，加入不能忽略回程的五态反例。

## 2026-12-20　再评九问与独立验证的六臂设计

- 结合干预预算、挑题、实际机会与链式规则作用，对九问和七项批判分别修订。保留发现在现实预测上的未决状态。
- 给出不以结果倒算预测的两份独立样本方案、六臂区间计算、合成反例及五项额外回归测试。

## 2026-12-20　H3　缺一列的精确损失与覆盖数

- 将全部删一表仍可隐去的传导例外比例，精确化为半维立方体的支配数。给出切片证明、取等人口、精确额外位数及补充抽样的紧界。
- 加入小维度全部割的独立枚举、覆盖搜索和固定内列缺失的阻断反例。

## 2026-12-20　H2　相邻统计下的间接传导

- 从相邻二元记录求出所有个体影响比例的联合可行域，两次扫描返回锐界。附任意多份相邻表缺一不可的示例。
- 明确标注 Kimura-3 几何与整数分解的已有来源。新增 Lean 整数扫描证明及完整小人口计数。

## 2026-12-20　H1　建议、签署和真正生效之间的完整路径

- 以两种随机分配下的流程记录检验二元完整传导。允许每关响应类型相关，计算个人受影响比例、最少例外以及最少链外输入次数。
- 给出单关全过而联立不通过的四段反例。新增第七份 Lean 路径证明和独立的响应函数与匹配枚举。

## 2026-12-20　F24　择题与复核同时开放的预算域

- 在固定清单、平均互信息与不同阶数依赖预算下，同时允许事后选题和后期追加独立样本。给出期望下界与可预先封顶的上界。
- 用共同题目、后验换元和组内似然方差控制下界。上界提供两份有具体位置的方案并独立核对。附有限决策树和分组数据。

## 2026-12-20　F23　提问前与提问后核验的预算

- 给出追加独立样本与事先抽样之间的紧阶条件，分别处理连续区间并与少量点。
- 在前期样本上按组筛选有序候选，题目揭示后再比。下界仅截断前期似然，以原假设下追加费用控制第二阶段。

## 2026-12-20　F22　事后选题的依赖预算

- 计算报告可见时，任一固定清单内选题、互信息和不同阶数依赖预算的最坏抽样紧界。
- 给出稀有概率集中挑错的下界，保留独立随机解码，另附题目边缘次数完全均匀的反例。

## 2026-12-20　B8　可达历史函数的精确计数

- 由前缀高度图推导有限步长表的大小，区分新字母对可达集合和最短归一串的影响。
- 给出双字母不公度步长在窄、临界和宽区间的增长阶，核验整数格的逐点复合、分数宽度与二次无理数的圆周间隙。

## 2026-12-20　F21　先取样再指定范围

- 证明有序三项的抽样上界，用截断混合、翻位和联合译码分别证明四种服务的下界。区分连续档、多个区间、同时保证和取样不可调整。
- 给出精确有理数检验、二项计数演示及 F18–F21、C9 的补充查新。修正测试结果中混合分布与分量平均的 χ² 计量区别。

## 2026-12-20　研究阶段一

- 将 R1–R9 逐项复核与原先结果分开。建立实值同向全表规范形、共同尾块的精确参数范围、任意步长与阈值分界，区分预算和原词先后。
- 增补公共侧信息下的离线位数、有限状态局部读出的逆向证明、显式机 NL 完全判定、随预算增长的紧例和部分正则接口有理幂谱。
- 按生产、保留、授权和溯源区分旧证据，研究不可复位决策、长期核验、控制器规模、重试和误差成本。给出两类补救的准入与下游效果反例。
- 首次归档含 54 个新 Python 重算项、六份 Lean 4 源码，独立生成 984 个合成输入世界的数值侧记录。F21 在此次归档仅记作未决方向。
- 保留分级查新、外部数学文献的版本定位、反例和开放问题。过滤非公开稿件与项目本地信息。

## 2026-12-20　公开导入数学基线

- 先前的单点修订、同向预算、同号与异号分离、随机化和全定义正则接口。保留六组原数学计算及独立入口。
- 采用项目署名、分区授权和软件引用元数据。
