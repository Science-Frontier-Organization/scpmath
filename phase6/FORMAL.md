# Lean 核验范围 · Formal verification

[English](FORMAL_SCOPE_EN.md) · [完整索引 · Index](LEAN_INDEX.md) · [复算方法 · Replay](REVIEW.md) · [依赖图 · Graph](evidence/lean_graph.json)

“完整”只指写明的类型。请复查全部前提、量词、机器定义及其与文献问题之间的对应。下表的数字来自指定版本在本机的核验。这个项目没有形式化证明一般 P 与 NL 的关系。

## 一　已经完整检查的指定命题 H

下表的闭包只数项目内显式书写的定理，含端点自身，沿类型和证明项穿过辅助定义。它与导入了几个文件、某文件有几条定理均不同。

| 审查号和入口 | 已核验的确切范围 | 具名闭包 | 尚须纸笔核查 |
|---|---|---:|---|
| [A · AssemblyRate.gen_lower](source/lean/AssemblyRate.lean) 第 226 行 | 存在正整数 $K$ 和阈值，对其后所有大小 $n$、状态预算 $S$、指定不同起终名，满足 PrefixSI、Sound、Complete 的单值全表程序均有 $n\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor\le K\lfloor\log_2 n\rfloor\lfloor\log_2 S\rfloor$，以 Nat.log2 为准 | 167 | GKM 与 Wehr 的机器口径、外部卵石上界、匹配上界及双符号关系版 |
| [B · FullDag.all_sizes](source/lean/FullDag.lean) 第 84 行 | 存在正整数 $c$，对每个 $m\ge c$ 确有满足 Proper 的图和整数 $k$，顶点数不超过 $m$，$m<ck^2$。合法表有唯一节点值，确有合规程序，Hard 要求每个正确且 Dag.Thrifty 的状态清单长严格大于 $2^k$ | 136 | 全表模型对外部问题的对应、显式图选择、补齐顶点及确定性上界 |
| [C · Ports.all_lengths](source/lean/Ports.lean) 第 184 行 | $N\ge2\,\mathrm{step}+1$ 时确定坐标数量和显式目标，正域非空且精确。可靠程序在 $S\le2^{\lfloor N/\mathrm{step}\rfloor}$ 时，正例中有一次读数据见证的个数乘同一幂不大于正例总数。附 NoRepeat 语义的下界 | 238 | 对应 Jukna 题目、标准一致 L 资源、允许少量重读和出现图树宽、另一有限域构造 |
| [DG · DualDag.certificates](source/lean/DualDag.lean) 第 238 行 | 两份具体路径三元列表有多项式表示。系数不为单位以及另一支撑无并的反例在给定编码中成立 | 13 | 图到完整路径列表的人工翻译、一般 GapP 结论 |

这里 A–C 是各自正式整数陈述的全参数核验。笼统写成“只验证几个算例”会低估这三条。将全稿的上下界、公开问题对应、任何高层类结论全部标成 H 则会高估它们。

## 二　部分覆盖与复用

- [Semantic.states_exponential](source/lean/Semantic.lean) 第 838 行有 45 条具名依赖含自身。在 SI、可靠、完备、给定 Expensive 与无重名标签池等假设下给 $2^\ell\le|\mathrm{states}|$。gkm_bound 在第 974 行，闭包 52。早期价格假设明确写在类型中。后续反例针对失败试走、只限制成功路或最终域的错误外推，没有在该模型内产生反例。字节摘要为 0590355363222b1fe306f8c5a566cc8cd18245c5520937dea0753e25d921f483。
- [Optimum.optimal](source/lean/Optimum.lean) 是带构造输入的有限式，闭包 97。后来的 A 通过具体组装获得全长结果。A 的主闭包含 optimal 及 Semantic 中的多项工具，**不以 states_exponential 这条终点本身为前提**。B、C 使用同一文件的有限计数工具，没有调用该指数终点。共同导入不代表循环证明。
- [Bridge.all_sizes](source/lean/Bridge.lean) 的承诺下界闭包 127。B 后续使用限制桥和求值及合规存在性。早期 EndToEnd 的单独检查不替代全表终点。[Stack](source/lean/Stack.lean) 和 [Displace](source/lean/Displace.lean) 分别保留区间外前件与离散位移结论。rootCharge 计 13。实际布线、秩、概率和量词翻译另审。
- [Projection](source/lean/Projection.lean)、[Reach](source/lean/Reach.lean)、[Odd](source/lean/Odd.lean)、[Cover](source/lean/Cover.lean)、[Shatter](source/lean/Shatter.lean)、[Conflict](source/lean/Conflict.lean) 涵盖投影保路、命中计数、清零、闭包、簇奇偶、有限覆盖、打散以及守卫等组件。相应外部单调下界、共同抽样分布和渐近参数没有由上述文件联合形式化。
- [FR](units/FR.md) 的 [periodic_bound](source/lean/FiniteRuns.lean)、[equalize](source/lean/Sandwich.lean)、[blank_slot](source/lean/BlankSlot.lean) 闭包 22、8、4。只核对带假设的有限访问计数、序幺半群和空位引理。编码、比较开关、外部定理、长度和一致机器后果是纸证。
- [TW](units/TW.md) 本阶段新文件 [TWWindow](formal/TWWindow.lean) 的 no_two、shared_bound 分别在第 33、51 行，闭包 1、8。后者复用 6 个旧计数引理及本文件两条定理。假设已经给定方向次序、首次标记、局部无环或允许邻域等数据。穿越匹配、转录、容斥、秩分解、二元生成器和渐近界属于纸笔候选。
- [D](units/D.md)、[E](units/E.md)、[F](units/F.md) 整体没有 Lean 证明。其他只含继承组件、仅有实验或纯纸证的单元，按[逐项登记](INDEX.md)的 Mechanical scope 判断。不能由相关实验重放推出假设成立。

## 三　清点、依赖和公理

使用 Lean 4.19.0，提交 6caaee842e94，Windows x86-64。每份数学源码从 Std 或已列项目模块构建。检查从空目录和不含项目缓存的 LEAN_PATH 开始。数学文件不导入审查程序。单独的检查进程导入 Lean，读取类型、值所用常量和 collectAxioms 结果。工具版本可信、标准库和内核正确是本次核验前提。没有对 Lean 编译器本身作独立验证。

| 统计 | 数量和判定 |
|---|---|
| 当前文件 | 冻结 6B 共 52 份，6C 新 1 份，合计 53。两个历史前缀单列 |
| 写入源文件的定理 | 652。公开 647 条均另跑公理查询，另 5 条私有引理由环境读取并检查。每条均核对编译模块与定理种类 |
| 公理集合逐项计数 | 56 条为空，67 条仅 propext，4 条仅 Quot.sound，185 条用这两项，340 条再含 Classical.choice。没有额外数学公理、sorryAx 或未决占位证明进入这些类型或证明 |
| 其他计数 | 源文件原有 257 次公理输出。编译环境共 4,289 个本地声明，其中 2,101 个被标为 theorem，包含自动生成项。均不作研究成果计数 |
| 闭包检查 | 从所有书面定理出发合计到达 2,470 个不同本地声明。189 个超出数学公理名单的实现常量和 212 个只有模块索引的引用名与之交集均为零。所有超名单常量均不是 theorem 声明 |
| 反向复算 | [check_graph.py](tools/check_graph.py) 重新按源码位置和词元查找声明，从异常项沿反向边传播，另以位集不动点重建 652 个具名闭包，全部吻合。这是对图的独立计算，不能替代 Lean 再编译 |


编译器生成的部分实现符号含 lcProof，另一些只有索引。本版工具从每个书面定理的类型及证明项追踪本地常量，再用反向遍历独立核对，确认两类异常都没有进入书面定理的依赖。详细数字见[反向复算](evidence/graph_crosscheck.json)。早期的依赖记录仍供编译工具比对，引用现行结果请见[更正](EDITION.md)。

[对应英文说明](FORMAL_SCOPE_EN.md) · [审查入口](INDEX.md)
