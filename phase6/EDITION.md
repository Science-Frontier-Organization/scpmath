# 版本、贡献与更正 · Edition, contributions and corrections

[首页 · Home](README.md) · [研究者声明 · Statement](../RESEARCHER_STATEMENT.md) · [证明依赖 · Dependencies](PROOF_DEPENDENCIES.md)

**本阶段公开的是待核查的研究稿，尚未经独立人类同行评议。** 中文优先。各单元的双语摘要明确列出主张、条件及核验边界。原始论证按原书写语言保存为专题正文或辅助材料，二者不一定逐段对应。尚未作出优先权判定。对任一争议请先比较定义与原论文，再核对证明和实际的 Lean 类型。早期稿中的“完成”“首次”“未解”等措辞只反映当时的记录。

**Public working drafts for independent review.** The Chinese text takes precedence. Unit summaries give claims, conditions and verification limits in both languages. Proofs and companion texts retain their working languages and may differ in structure. No independent human peer review or priority determination is claimed. Check definitions against the cited literature before reading the proof and the actual Lean type. Historical language about completion, priority or open status records only the view at that stage.

## 研究分工 · Who contributed what

研究发起人提出原始理论和工程问题，确定研究方向，提出危险路径冲突超图与击中集设想，组织审查并决定披露边界。早期 Gemini 和 GPT 工作提供投影、嵌入、负查询代价、共同困难分布、Odd 对照及模型复核。Codex 参与大量推导、反例搜索、文献对照、实验、Lean 编码和稿件整理。同一系统的复查和不同系统之间的一致意见都不能代替同行评审。模型名称按研究者声明列示，分工按可追溯的工作记录归纳。本文不推断每一行推导的具体模型版本。

The originator posed the initial theoretical and engineering questions, set priorities, proposed the conflict hypergraph and hitting-set approach, organized review and decided the disclosure boundaries. Earlier Gemini and GPT work contributed projection and embedding arguments, negative-query costs, a common-distribution proposal, an Odd comparison and model checks. Codex contributed extensively to arguments, counterexamples, literature comparisons, experiments, Lean code and editing. Checks by the same system and agreement between models cannot substitute for peer review. Model names follow the researcher’s declaration. The record does not identify a model version for each inference.

## 本版取舍 · Selection

- 源码、实验输入与结果按清单收录。早期一份结果文件统一换行，解析后的 JSON 不变。文稿调整导航、版本说明、复算入口与勘误，淡化无关的编辑时间。未附的旧观察笔记标为未收录。随机种子保留原值。<br>
  This edition lists code and reference outputs explicitly. Line endings in one early result were normalized without altering the JSON data. Editorial changes concern navigation, version notes, commands, corrections and incidental timestamps. References to omitted working notes are marked. Random seeds are preserved.
- 不附对话、私人审查输入、整卷备份、运行缓存、第三方论文副本或身份材料。第五阶段以[已公开的固定版本](https://github.com/Science-Frontier-Organization/scpmath/tree/0a6c1c63e32bfe34e455c78b06892dc4aecf39506a094905ae31c9f3d21d1807)作参考。本阶段与其他阶段共用[项目声明](../RESEARCHER_STATEMENT.md)和[仓库许可说明](../README.md#licensing)。原稿中的日期和审查结论只对应当时的版本。<br>
  Conversations, private review inputs, backup volumes, runtime caches, third-party paper copies and identifying records are omitted. Phase 5 is referenced at its [public revision](https://github.com/Science-Frontier-Organization/scpmath/tree/0a6c1c63e32bfe34e455c78b06892dc4aecf39506a094905ae31c9f3d21d1807). Phase 6 shares the [researcher’s statement](../RESEARCHER_STATEMENT.md) and [licensing notes](../README.md#licensing) with earlier phases. Dates and review judgments in the manuscripts refer to the versions examined at the time.

## 两处会改变复查结果的更正 · Two corrections that matter for review

1. **同名实验。** [区间交换](history/1256/scripts/audit_intervals.py)和[曲面](source/scripts/audit_intervals.py)曾共用文件名。核对 A、B、H 请用前者及[恢复结果](history/1256/audit/intervals_results.json)，核对 T 请用后者及[曲面结果](source/audit/intervals_results.json)。<br>
   Two different tests once shared a filename. A, B and H use the recovered interval-exchange test with seed 202612221254. T uses the surface test with seed 202612221831.
2. **Lean 依赖。** 旧清点漏掉了带属性的 13 条显式声明，另有一次把 Short.sub 误读为 Short。全图核查覆盖 652 条书面定理。Ports.all_lengths、Explicit.finite_bound、Windows.grid_union 的具名闭包数分别为 238、171、56。旧报告保留给复算程序对照。[当前索引](LEAN_INDEX.md)和[完整图](evidence/lean_graph.json)优先。<br>
   The older inventory missed 13 attributed declarations and one older parser confused Short.sub with Short. The new graph covers 652 written theorems. The three named closure counts above replace 230, 169 and 50. The runner retains the historical tables for comparison. Use the current index and graph for scope.


## 分题复核范围 · Claim-specific corrections

中文表的逐项英文说明见每行相应的单元页。
The English scope notes are on the linked unit pages.


| 对象 | 现行判定 |
|---|---|
| [6A 的投影及强化形式](units/L.md) | 基本保路要求严格小于块长。原输入和路径先固定，再揭示零块隐藏位置。清零后可靠性可由单调性保证，也可单独作为承诺条件。一般困难分布存在不自动给出高效采样。宽度方法已有 Jukna–Lingas 先例 |
| [关系生成](units/M.md) | 关系位与单值表格分开计。仅可靠程序不保证能接受所有正例。满生成的极小样本上逃逸盒为空，不能用该分布声称逃逸盒内成本 |
| [Odd](units/N.md) | 有短正证书。按原粗代入 $\log^4 N$ 直接得到分母幂 8，改用 $7/2$ 才给 7。早期幂界由更强的匹配分布版本覆盖。$n$ 常指配对数，普通图为 $2n$ 点。全部极小森林的均值结论见 [O](units/O.md)，不能互换分布 |
| [生成表](units/A.md) | GKM 单值定义逐相容前缀要求全部出边合法。正、负测试均受限的关系版是扩展。最优指数上界依赖外部黑卵石界。不能把上界用于未证明的确定性版本。早期条件式随后补了组装 |
| [共享 DAG](units/B.md) | 层宽和高度给指数项，另计程序位置的多项式因子。对所有纵横比的纯 $2^{O(\min(H,w))}$ 说法在长链上失败。全表、承诺、所有成功路、存在一条路和权重占比必须分开 |
| [布尔语义只读一次](units/C.md) | 移位构造的整数式已覆盖所有充分大位长。前一个有限域证明、额外重读、树宽和一致 L 资源分析不能一并标 H。允许随意重读时该函数有小程序 |
| [随机链](units/D.md) | 期刊版和早期预印本的 Conjecture 1.2 显示式不同。以期刊版为对照。耦合中应补足强度，原始的错误方向保留在[复核](source/CHAIN_REVIEW.md) |
| [压缩树](units/E.md) | 均匀选择同构类须避免按拓扑编号加权，二元三点已不同。数量级结论没有给出首项渐近常数或完整极限分布 |
| [匹配压缩](units/F.md) | 大图结论有阈值。四点完全图有四位实现。等号为正侧分布近似，负侧单向。普通图有三角形替换，不能宣称只有逐边置换 |
| [同一总函数](units/Q.md) | Q 和 [S](units/S.md) 是不同问题。Q 的 L 上界须保留补长。八元群卷积先换列，再取八次幂，不能从满秩直接断言平方为恒等 |
| [环秩及对偶多项式](units/CY.md) | 静态无环的数量级已有通信先例。DG 针对样例规律的普遍外推，未否定原作者已证的正变量定理。22:14 的消去论证已撤回。实际输入上的环和图上画出的环分开 |
| [线性表示](units/PJ.md) | 朴素齐次化会在拒绝输入留下非零解。所列线性非零交编码拒绝，另设归一化条件编码接受。域大小不能忽略 |
| [FR](units/FR.md) 与 [UF](units/UF.md) | 逐词无穷多和随词长指数增加是两种条件。固定长度可加时钟。特殊空间界在子序列上低于通常双对数尺度，强弱约束有别 |
| [双向秩](units/TW.md) | 任意有限字母表的极值与固定字母表的主指数属于不同结论。固定字母表特征零的底数为 3 是纸证候选，未给精确有限最优值。Lean 只触及两个相遇计数命题 |
