# 研究续接单　SCP Math

## 2026-12-23　冻结交接 · Frozen handoff

Phase 7B 已冻结，Phase 7A 继续暂缓。当前工作范围为档案管理、独立审计与出版准备。没有自动恢复数学研究的安排。现行入口为 [Phase 7B 最终交接](research/phase7b/PHASE7B_HANDOFF.md)、[分项成果](research/phase7b/REGISTRY.md)、[第六阶段](phase6/README.md)、[全库目录](CATALOG.md)和[复核指南](REVIEW.md)。一般 P 与 NL 未解决。<br>
Phase 7B is frozen. Phase 7A remains on hold. The current scope is records management, independent audit and publication preparation. Research does not resume automatically. Start with the [Phase 7B handoff](research/phase7b/PHASE7B_HANDOFF.md), [register](research/phase7b/REGISTRY.md), [Phase 6](phase6/README.md) and [review guide](REVIEW.md). The general P versus NL question remains open here.

## 第五阶段历史记录 · Phase 5 historical record

> 下文的文件统计、任务列表及本地状态截至第五阶段。<br>
> The counts, work lists and local status below describe Phase 5.

**状态为第五阶段（Phase 5A 开放探索 + Phase 5B 独立复核、理论扩展与 Lean 4.19.0 形式化）本地检查点归档完成（待审阅后再推送公开仓库）。** 早期主线在 2026-12-20 12:05 UTC 冻结；2026-12-21–2026-12-22 完成 R9 与 P vs NL 第一至五阶段研究（共 16 份新增 Lean 4.19.0 Std 源码 / **170 条**审计核心定理，全库 26 份 `.lean` 与 70 个 Python 模块）。保留本快照与独立本地版本标签，续作另建版本。先读[阶段总报告](FINAL_REPORT.md)与本单，再查[逐项复核记录](notes/15-19-recovery/18_provenance.md)。公开材料均为研究记录，包含 AI 辅助推导与形式化，未获外部同行审定。

## 研究对象与判定口径

问题起自撤回一项历史解释后仍存在的影响。用两个不同的资源模型回答。第一种给定可回放的完整历史，问答题前必须存多少位。第二种只有在当时确实生产且能保留、读取的证据，问现在是否有权限取得缺失信息，能否实现纠正。不能用第一种的回放权假设第二种的历史响应已存在。固定输入、逐问错误和同一份随机记录同时回答所有问题也要分开。

## 接上最后一条证明

| 状态 | 起点 | 已到哪里 |
|---|---|---|
| 原设想已修正 | [R9 与证书](notes/05-automata/05_local_codes.md)、[逆向](notes/05-automata/05b_anchors.md)、[独立证明](notes/05-automata/05c_growth.md) | 原单块需可达、全局共同合法、混合串接稳定。一般没有字面逆向。受限问题需要多段和共同外侧。 |
| 有完整文字证明 | [C10](notes/05-automata/05d_background.md)，提交 `d488444` | 显式同步、合法时单值。固定稀疏预算或每个公共侧词下候选问题为多项式。把背景强分量内的锚点合并搜索，保留回程费。 |
| 有完整文字证明 | [C11](notes/05-automata/05e_dense.md)，提交 `4a56f48` | 稠密、总定义、单向公币、逐输入逐问固定 0<ε<1/2。已知前缀或后缀之一的增强模板是线性的充要条件。无模板只证出某个固定 α<1 的次线性上界。 |
| 仅局部形式化 | [Local](proofs/Local.lean)、[Transport](proofs/Transport.lean)、[Hybrid](proofs/Hybrid.lean) | 分别审查局部编码、锚点拼接费用和混合路径替换。未机器核证整套逆向、复杂度和随机协议。 |
| 未完成 | [C12 与失败路线](notes/05-automata/05f_unfinished.md) | 用规范代表的公币消息替代原行编号，待证统一常数与误差。多对数上界、一般稠密部分域均开放。 |
| 有完整文字证明 + 局部形式化 | [05g](notes/05-automata/05g_p_vs_nl.md)（第一阶段提交 `58dd1e3` 及第二阶段四项修订） | 定理 1（`R9≡_fo STCON`）、定理 2（`R9_tree(1)` 二分与 `P`-完全；重置为 0 簇计数修正及活跃簇路径界补全）、定理 3（`R6_det,const` 9 轨 `NL`-完全）、定理 4（`R6_det ∈ PSPACE`）、定理 5（单调 `NC` 与无序 `FO(TC+C)` 分离；路线 D 障碍边界已勘误）。 |
| 有完整文字证明 + 局部形式化 | [05h](notes/05-automata/05h_tree_pair.md)（第二阶段） | 全状态 `≤5` 节点显式见证下 `R9_tree(1)` 与 `R_pair` 成员判定均 `P`-complete（引理 A–E）；承诺正确 `R_pair` 下 `R9_tree(1)` 为 `NL`-complete，而验证最小不动点 `R=R_pair(A)` 为 `P`-complete（定理 F）。 |
| 形式化机械核验（Lean 4.19.0 Std） | [TreePair](proofs/TreePair.lean)、[TreeGen](proofs/TreeGen.lean)、[TreeIndex](proofs/TreeIndex.lean) | 共 27 条核心定理通过 `#print axioms` 核验（无 `sorryAx`、无自设公理）。未覆盖复杂度归约、`NL`/`P` 类归属、公币熵界与 Ramsey 组装。 |
| 有完整文字证明 + 局部形式化 + Python 复算 | [05i](notes/05-automata/05i_strahler.md)、[05j](notes/05-automata/05j_pair_witness.md)（第三阶段） | `R9_tree(1, k)` 分层算法与 $O((k+1)\log n)$ 空间上界、H1–H4（固定 $k\ge 1$ 属 $\mathrm{NL}$-complete 且 $\le 3$ 节点见证；$k=O(\log^c n)$ 属 $\mathrm{SAC}^c$-hard 与 $\mathrm{NSPACE}[O(\log^{c+1} n)]\cap\mathrm{P}$；可变一元/二进制 $k$ 在 $\le 5$ 节点见证下 $\mathrm{P}$-complete）、无序对剪枝与互素周期 $A_{m,n}$ 之 L1–L6、$s^2/4-O(s)\le K(s)\le s^2/2+O(s)$ 与 $W_{\mathrm{pair}}(s)=2^{\Theta(s^2)}$。 |
| 形式化机械核验（Lean 4.19.0 Std） | [Strahler](proofs/Strahler.lean)、[PairWitness](proofs/PairWitness.lean)、[CoprimePeriod](proofs/CoprimePeriod.lean)、[SacMagma](proofs/SacMagma.lean) | 共 50 条新核心定理通过 `#print axioms` 核验（无 `sorryAx`、无自设公理），含修复 `4aa960d` 的 `SAC→GEN` 单值原群可靠性、完备性、HS 界、语义等价与反例回归。未覆盖复杂度归约、Immerman–Szelepcsényi、Ramsey 组装与公币熵界。 |
| 有完整文字证明 + 局部形式化 + Python 复算 | [05k](notes/05-automata/05k_logcfl_boundary.md)、[05l](notes/05-automata/05l_bounded_witness.md)（第四阶段） | 升级为 $\mathrm{AC}^c$/$\mathrm{NC}^{c+1}$-hard（任意固定 $\gamma>0$ 下 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor\gamma\log_2 n\rfloor)$ 均 $\mathrm{NC}^2$-hard 且 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log n))$-complete，属 $\mathrm{LOGCFL}\implies \mathrm{NC}^2=\mathrm{AC}^1=\mathrm{LOGCFL}$）；完成 Bienvenu et al. (2017) 完整正文五问审查；确立 $W(s,k)=\Theta_k(s^{2k})$、$\log_2 W(s,\lfloor c\log_2 s\rfloor)=(2c\pm o(1))\log_2^2 s$ 及 $W_{\mathrm{DAG}}(s,k)\le s^2(k+1)$ 压缩分离。 |
| 形式化机械核验（Lean 4.19.0 Std） | [BoundedWitness](proofs/BoundedWitness.lean)、[LayeredMagma](proofs/LayeredMagma.lean)、[Phase4Repair](proofs/Phase4Repair.lean) | 共 **50 条**新核心定理通过 `#print axioms` 核验（零错误、零警告、零 `sorryAx`）：Pascal 上下界、保 `HS` 无序对剪枝、`CoprimePascal` 下界与达标；无界扇入 `AC` 左梳原群、分层守卫图原群、无栈 DFS 切片等价与唯一输出（`liftShape .leaf` 已修正为 3 节点樱桃）；漏洞 A 之 `PadState`/`AlphaPad`、漏洞 B 之 `A_first1`/`A_ge1` 对数反例、漏洞 C 之 `copyLayer_correct` 及端到端 **`magma_to_pad_index_family`**（`R_{B+2}` 与脊柱 `≤ B+3`）。未覆盖 `FL` 转换器与 `IS` 归约的图灵机级形式化。 |
| 有完整文字证明 + 回归核验 | [05m](notes/05-automata/05m_phase4_repair.md)（第四阶段专项修复） | 修复 `fc30f00` 之漏洞 A（`PadState` 可达填充）、漏洞 B（`05i` 定理 3.1(2) 撤回 $O_{s,k}(1)$ 降级为 $o(N)$；`05k` §1 口径与极性修正）、漏洞 C（`FL` `(t,g)`-副本分层与无栈 DFS 枚举）；对齐 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n)) = \mathrm{AC}^c[\mathrm{NL}]$（Wilson 1987）并收紧 $W(s,k)$ 次阶项至 $-\Theta_c(L\log_2 L)$。 |
| 有完整文字证明 + 局部形式化 + Python 复算 | [05n](notes/05-automata/05n_trichotomy_r6_const.md)、[05o](notes/05-automata/05o_multimark_fixed_d.md)（第五阶段） | 精确零误差三分性（*TheoretiCS* 2026 正式 60 页 PDF Cor 3.11，全 $d\ge 1$）；`R6_{tree,const}(d, k)` 七轨 `Type 1` 充要刻画与全谱系复杂度；$K_{\mathrm{const}}^{\mathrm{det}}(s)=\Theta(s^3)$ vs $K_{\mathrm{lin}}(s)=\Theta(s^2)$ 及 $W_{\mathrm{triple}}(s)=2^{\Theta(s^3)}$（修正 `A_EQ ≤ 4`/`A_GT ≤ 5` 并拆分随机三次阈值）；5 行 Fano `GT` 紧界；固定二元字母表双字典树 `A_bin`；独立核验 GPT Q5.4 命题 A–C 并扩展 T5.8（独立于预算之 $O(s^4)$ `G4` 截断与**二进制 $d$** 分类）与 T5.9（$(4d+4)$ 块相邻空白对 + 加倍块归约）。 |
| 形式化机械核验（Lean 4.19.0 Std） | [CoprimeTriple](proofs/CoprimeTriple.lean)、[TripleWitness](proofs/TripleWitness.lean)、[Type1TreeIDA](proofs/Type1TreeIDA.lean)、[FixedBinTrie](proofs/FixedBinTrie.lean)、[CanonicalTreeRep](proofs/CanonicalTreeRep.lean)、[MultiMarkTemplate](proofs/MultiMarkTemplate.lean) | 第五阶段新增 **43 条**审计核心定理全部零错误、零警告、零 `sorryAx`（覆盖 $A_{\mathrm{EQ}}/A_{\mathrm{GT}}$、$S_3$ 剪枝、7 轨 `Type 1` / `Type 3`、`A_bin`、规范最小代表双射、$(2d+1)$ 与 $(4d+4)$ 块切割及 `G4` 双截断）。未覆盖 MSO 翻译（Thm 2.8/2.15）、Ramsey 对齐、`FL` 转换器与 `IS`/Dijkstra 机器级复杂度。 |
| 候选与开放猜想 | [05g](notes/05-automata/05g_p_vs_nl.md)、[05k](notes/05-automata/05k_logcfl_boundary.md)、[05n](notes/05-automata/05n_trichotomy_r6_const.md) §4/§7、[05o](notes/05-automata/05o_multimark_fixed_d.md) §5 | 一般 `P vs NL`；$\mathrm{NC}^2 \stackrel{?}{=} \mathrm{AC}^1[\mathrm{NL}] \stackrel{?}{=} \mathrm{SAC}^2$；**Q5.1 逐问公币随机三分性与 `Type 3` 必要性（及随机三次上界 $K_{\mathrm{const}}^{\varepsilon}(s)\stackrel{?}{=}O(s^3)$）**；中间区 $k=\Theta(\log\log n)$；$1/4$ vs $1/2$ 与 $1/27$ vs $1/6$ 常数缺口（Mantel 障碍）；部分合法域树自动机；树版 C11；无序 `FO(TC_k)` 元数下界；`R6_det` 张量-和乐坍缩；C9 `ρ`；C12 自举。 |

先核对 C11 第 2 节同一问题产生相同变换时能固定哪一侧的整行。第 3–4 节不可删去擦除产生的否定信息，右侧使用的是候选后缀。第 6 节只允许在仍有共同问题的一端闭合，不能直接套 C10。判定机没有被要求先最小化，代数证明要取可区分的变换。字典序比较与相等分别检验方向和误差量词。

## 复现环境与数据

主线基线环境为 CPython 3.12.16 与 Lean 4.19.0（Std），本轮第五阶段归档亦在 CPython 3.14.6 + Lean 4.19.0（Std）下完整通过基线 6 组、全部 70 个 Python 主实验模块（含新增 `trichotomy`）与全部 26 份 `.lean` 文件核验（均保留断言、无网络依赖）。下列命令从目录根运行。迁移时先比对清单，优先只读验证。

```sh
python -I -B -X utf8 run.py --quick
python -I -B -X utf8 run.py --only background dense densecheck hybrid
python -I -B -X utf8 run.py --quick --lean lean
python -I -B -X utf8 run.py
```

`src/名称.py` 的 `audit()` 对应 `data/名称.json`。运行器按规范编码逐字节比较。`--export` 只给未创建的目录。公开仓库另用 `python -I -B -X utf8 baseline/verify.py`。在 Git 工作副本以 `git rev-parse HEAD` 和 `git ls-remote --refs origin refs/heads/main` 对照完整对象名，`git status --short` 检查改动。仓库采用 SHA-256 对象格式。原始公开基线 `dba7f53`，首批接续 `d05172e`，理论重评 `5d2f5b1`，2026-12-20 冻结前最后数学提交 `4a56f48eb035ecd40f064b04ce27b906168f0982d97cb4eaee046176c02b9fac`，第一阶段提交 `58dd1e318c19064081b326225a5096f7da8f218582a360d50581c8b01b621fcc`，第二阶段提交 `23ff9ea74640414f368825aef1bf0891e0a0e03e689d162da4e179423c0a2a62`（标签 `phase2-r9-2026-12-21`），第三阶段提交 `4aa960dc513db803dadf7c9b066219aeb66682a59fb10fcee17f969a6b8e56ef`（标签 `phase3-r9-2026-12-21`，其 `check_sac_magma` 漏洞见修复归档），第三阶段修复提交 `cd324a69bb17ebe8bf10af02aa2e7fa4a44911bad9b8b0b47479420b6b8a6189`（标签 `phase3-fix-r9-2026-12-21`），第四阶段提交 `fc30f002a3cedb79bfc4293536b3a510c2ec6e09f9271527f90f499aade2fea9`（标签 `phase4-r9-2026-12-22`，其漏洞 A/B/C 见修复报告 [05m](notes/05-automata/05m_phase4_repair.md)），第四阶段专项修复提交 `5abb49a8d260cedba788b23c0bf2630f34c49289634e52a1c28f562e95671741`（标签 `phase4-fix-r9-2026-12-22`），第四阶段复核修订提交 `23e13c05f5b63d4f16f69e3589a095b6ed6650f0b4121aaf258431382aa6da32`（标签 `phase4-fix2-r9-2026-12-22`）。本轮第五阶段检查点提交与标签的对象名由 Git 自身记录，不能自嵌进同一提交。

## 再次获准恢复时的优先顺序

1. 原样验收清单和四项增量测试，复查 C11 是否偷用了真历史、对所有问题同时成功或对所有部分域答题的要求。
2. 按 05f 先独立核算自举，未通过前不升级结论。用 [06](notes/06-07-interfaces/06_graphs.md) 和 [07](notes/06-07-interfaces/07_spectrum.md) 的部分承诺反例检查适用范围。其余证明缺口见[议程](notes/11-14-methods/13_agenda.md)。
3. [09](notes/09-prior-work/09_prior_art.md) 至 [09f](notes/09-prior-work/09f_r9_complexity.md)、C11 末节和 [14](notes/11-14-methods/14_openai_math.md) 按具体定理查新，保留与先例重合时的降级。社会机制另按[独立方案](notes/11-14-methods/13b_protocol.md)验证，不能拿拟合数据重复评分。
4. 仅向[指定仓库](https://github.com/Science-Frontier-Organization/scpmath)发布经逐文件检查的原创公开记录，以 SCP Math 署名。代码与 Lean 用 Apache-2.0，原创公开论述用 CC BY 4.0，第三方权利保留。不得外发个人信息、未发表原稿、私人备忘、对话、密钥、未授权材料。本单无自动恢复授权。
