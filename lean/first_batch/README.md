# 第一批 I–VI 的 Lean 4 形式化

[六篇总入口](FirstBatch.lean) · [77 项编号结论与源码](FirstBatch/Index.md) · [论文目录](../../papers/README.md#first) · [第四篇修订与反例](FirstBatch/IV/Revised.md)

**2026 年 12 月 31 日修订稿**　[六篇 PDF 和 TeX](../../papers/revisions/2026-12-31/README.md)沿用本工程的证明，点击 PDF 中的结论编号可打开[对应的 Lean 源码行](../../papers/revisions/2026-12-31/PROOFS.md)。下表、复验程序的 PDF 指纹和文末校勘均对应修订前的底本。

本目录对应 [scpmath 的第一批公开稿](https://github.com/Science-Frontier-Organization/scpmath/tree/209a4400a45f3e86236e2113e64e8f8b9b3cdb3bbe8e6b09e3677ac103cda59a/papers)，共 117 页。第四篇按作者 2026 年 12 月 29 日博客修订稿核对，同时保留仓库原稿和两版差异。所有证明由 [FirstBatch.lean](FirstBatch.lean) 导入。下表的“编号”只统计论文编号的定理、引理、命题和推论。“索引定理”按篇统计[索引](FirstBatch/Index.md)中不同的 Lean 定理名，含补充核对点。各篇说明还覆盖定义、推导、算例和附录。

| 论文和原文 | 页数 | 编号 | 索引定理 | Lean 入口 | 逐节说明 |
|---|---:|---:|---:|---|---|
| [I　布尔语义只读一次非确定性分支程序的指数下界](../../papers/pdf/2612.38952v1.pdf) | 14 | 14 | 30 | [I.lean](FirstBatch/I.lean) | [有限插值、八段计数与重读](FirstBatch/I.md) · [普通位址](FirstBatch/IFlat.md) |
| [II　部分正则接口的有理幂空间谱](../../papers/pdf/rational-powers-in-partial-regular-relations.pdf) | 7 | 5 | 24 | [II.lean](FirstBatch/II.lean) | [网络、同步机和随机通信](FirstBatch/II.md) |
| [III　二元传导链与超立方体支配数](../../papers/pdf/binary-mediation-chains-and-hypercube-domination.pdf) | 10 | 7 | 51 | [III.lean](FirstBatch/III.lean) | [运输、覆盖码与估计风险](FirstBatch/III.md) |
| [IV　Ulam–Kac 加法过程的对数不变原理](../../papers/pdf/ulam-kac-2026-12-29.pdf) | 39 | 17 | 75 | [IV.lean](FirstBatch/IV.lean) | [过程极限和越界](FirstBatch/IV.md) · [修订](FirstBatch/IV/Revised.md) · [12 月 24 日原稿](../../papers/pdf/ulam-kac.pdf) |
| [V　观测成本未知且与结果相关时的极小极大均值估计](../../papers/pdf/minimax-mean-estimation.pdf) | 21 | 12 | 63 | [V.lean](FirstBatch/V.lean) | [极小极大风险与区间](FirstBatch/V.md) · [几何重试](FirstBatch/VGeo.md) |
| [VI　非确定性对数空间中重读预算的严格常数因子层次](../../papers/pdf/2612.42041v1.pdf) | 26 | 22 | 89 | [VI.lean](FirstBatch/VI.lean) | [层级和附录](FirstBatch/VI.md) · [固定表](FirstBatch/VI/Sweep.md) · [计数器](FirstBatch/VI/Counter.md) · [确定性版本](FirstBatch/VIDet.md) |

## 编号定义和注释

[定理索引](FirstBatch/Index.md)之外，第一、六篇还为 7 个定义和 9 条注释单独编号。下表给出查阅位置。注释中的历史说明、证明范围和开放问题与可证明的数学断言分开处理。

| 论文 | 页 | 原文 | 对照位置 |
|---|---:|---|---|
| I | 2 | 定义 1 | [图、可靠性与相容步行](../../phase6/source/lean/Eight.lean) · [普通输入上的查询](FirstBatch/I/FlatWalk.lean) |
| I | 3 | 定义 2 | [敏感性和网格排除](../../phase6/source/lean/Mix.lean) |
| I | 11 | 注 16 | [原阈值的比较](FirstBatch/I/FreezeFinal.lean) · [较小阈值下的界](FirstBatch/I/FlatBounds.lean) |
| VI | 5 | 定义 3.1 | [固定转移表](../../research/phase7b/lean/TapeMachine.lean) · [计算与查询投影](FirstBatch/VI/FootprintRuns.lean) |
| VI | 6 | 定义 3.2 | [重读数和全局可靠性](FirstBatch/VI/FootprintSupport.lean) |
| VI | 7 | 注 3.3 | [停机的双轨构造](FirstBatch/VI/SweepTimed.lean) · [独立计时轨下的全部前缀](FirstBatch/VI/ClockTrace.lean) |
| VI | 7 | 定义 3.4 | [图模型](../../phase6/source/lean/Eight.lean) · [逐次查询轨迹](../../research/phase7b/lean/Trace.lean) |
| VI | 9 | 注 4.3 | [预读时的非确定选择](FirstBatch/VI/CacheBits.lean)。确定性消除问题仍然开放。 |
| VI | 11 | 定义 5.1 | [缩放对、尾部恒等式和上下极限](FirstBatch/VI/Admissible.lean) |
| VI | 13 | 注 5.5 | [有限候选与选择范围](FirstBatch/VI/Candidates.lean) |
| VI | 14 | 注 6.3 | [左端点为零时的见证](FirstBatch/VI/SweepRational.lean) |
| VI | 14 | 注 6.4 | [线性范围](FirstBatch/VI/SweepHierarchy.lean) · [附录 B 的计数](FirstBatch/VI/Wider.lean) |
| VI | 16 | 注 6.6 | [逆填充障碍](FirstBatch/VI/InverseBarrier.lean) |
| VI | 17 | 注 6.9 | [确定性模型、上界和严格分离](FirstBatch/VIDet.md) |
| VI | 18 | 定义 7.1 | [严格递增轨迹](../../research/phase7b/lean/OrderedCut.lean) · [有序见证类](FirstBatch/VI/DetOneTape.lean) |
| VI | 20 | 注 7.6 | [单向读入与复制投影](FirstBatch/VI/DetOneTape.lean) · [预算单调性](FirstBatch/VI/SweepPatching.lean) · [双向头与 NL](FirstBatch/VI/TwoWayEquivalence.lean) |

<a id="verify"></a>

## 复验

在完整仓库的 `lean/first_batch` 目录运行。需要 Git、Lean 4.19.0 和 Python 3.10 或更高版本。`lean-toolchain` 固定 Lean 版本，[lake-manifest.json](lake-manifest.json) 固定 mathlib 与递归依赖。首次取得工具链、依赖仓库和 mathlib 缓存需要网络。本地已有对应版本时，证明检查可以离线运行。

```sh
lake exe cache get
lake build
python -B verify.py --jobs 2
```

若只复验一篇，以下命令会连同它实际依赖的模块一起检查。

```sh
lake build +FirstBatch.IV
python -B verify.py --paper IV
```

第四、五篇另有可选的版本和数据比对。仓库也收录了[第四篇 12 月 29 日修订稿](../../papers/pdf/ulam-kac-2026-12-29.pdf)。下方命令用 `--revised-iv` 比对该文件与[博客 PDF](https://fishelket.com/wp-content/uploads/2026/12/ulam-kac-2026-12-29.pdf) 的已知指纹。`--reproduce-iv` 另用存档的两个 Python 脚本重现第四篇附录 B 的输入。`--reproduce-v` 核对第五篇附录 B 所引的 `retry.py` 和 `retry.json`，并重算 12 组完全相关的例子。两组脚本都先核对文件摘要，建议使用 CPython 3.12。以下命令仍复验全部六篇。

```sh
python -B verify.py --jobs 3 --revised-iv ../../papers/pdf/ulam-kac-2026-12-29.pdf --reproduce-iv --reproduce-v
```

省略可选参数时，修订后的数学证明和有限样本的 Lean 检查仍然运行。若已有外部 mathlib 工作树，可传 `--mathlib PATH` 指向它并用 `--lean PATH` 指定 4.19.0 的可执行文件。校验器核对依赖仓库的提交号。根目录的 `python -B run.py --quick` 只用于仓库文件清单检查，Lean 内核重放由此目录的 `verify.py` 执行。

## 检查怎样进行

1. [verify.py](verify.py) 按[论文版本记录](../../papers/AUDIT.md#versions)核对所选原稿的 SHA-256。传入 `--revised-iv` 时还会核对第四篇修订稿。程序逐个核对存档模块的摘要，再从入口沿导入关系建立依赖图。选中目录中无法从入口到达的文件会令复验失败。
2. 用临时目录单独编译图中的全部本地源码。清除环境继承的 Lean 和 Lake 搜索路径，只加入临时产物、指定工具链及锁定的依赖库。上次本地构建留下的 `.olean` 无法替代这一步。结束前再次检查源码、索引和校验程序的指纹。
3. `verify.py` 逐项比对索引和六份 PDF 的编号与起始页清单。[audit.lean.in](audit.lean.in) 检查[编号索引](FirstBatch/Index.md)每个链接所列的定理是否存在、种类正确且归属对应文件。它拒绝本地新增公理，遍历所有本地逻辑声明及其传递依赖，只接受 `propext`、`Classical.choice`、`Quot.sound`。源文件还禁用证明占位、直接相信本机求值等写法。
4. 校验器分组建立 `trustLevel := 0` 的导入环境，调用 `Lean.Environment.replay`，确认当前组声明没有预先存在，重放后逐项检查。私有证明、辅助声明及自动生成的等式也包括在内。非逻辑的代码生成项单独计数。mathlib 和 Lean 工具链沿用锁定版本的本地库，本次不从头重建整个 mathlib。

Lake 构建时，mathlib 的 `Cache.*` 与 [Phase 7B 的 Cache](../../research/phase7b/lean/Cache.lean) 会占用同一模块名前缀。[lakefile.lean](lakefile.lean) 在 `.lake/archive` 中把后者映射到 `RereadCache`，同步替换 `Coverage` 中的一条导入。独立校验器使用原文件名和原始字节。两种构建都不改写存档。

## 复验记录

2026 年 12 月 30 日在 Windows x86-64 上复验，使用 Lean 4.19.0（`6caaee842e94`）、mathlib（`c44e0c8ee63ca166450922a373c7409c5d26b00b`）和 CPython 3.12.14。`lake --no-cache build` 构建六篇入口成功。独立校验器从空的本地构建目录编译后执行内核重放，并启用了第四篇版本核对和两组实验复算。

| 核对项 | 结果 |
|---|---|
| 论文清单 | 6 篇，77 项编号结论，64 组补充核对点，332 个不同的索引定理 |
| 来源 | 838 个本目录证明模块（含总入口），另有 82 个逐字核对的存档模块 |
| 内核重放 | 19,677 项逻辑声明，其中 13,781 个定理声明，含辅助引理和自动生成的等式 |
| 编译结果 | 920 个模块，0 条警告。8,808 项非逻辑代码生成声明不计入内核重放数 |
| 两种构建的比对 | 332 个索引定理经 Lean 打印的类型均一致。还原 `Cache` 别名后，每项本地声明的名称、种类、所属模块与出现次数均一致 |
| 传递公理 | `propext`、`Classical.choice`、`Quot.sound` |
| 第四篇附录 B | 512 个整数终值、27 组共 324 次试验、249 个保留区间与存档脚本相符。Lean 逐一核对 11,124 个前缀 |
| 第五篇附录 B | 存档脚本与 `data/retry.json` 相符，另复算 12 组完全相关的例子 |
| 迁移前独立复验的输入 SHA-256 | `37a022c56376fd50d68af7647dbf652ea7e6009554f9c9e022ffd5ffb9adcae1` |
| 当前六篇完整输入 SHA-256 | `a3ac01acf5fc241e3aa4f4536cc4f0b229ec91bb628eab7ac0008fd5cdb71daf` |

工程迁至 `lean/first_batch/` 后，复验程序从仓库根目录定位 `papers/AUDIT.md` 和 `papers/pdf/`。这项路径调整改变了输入指纹。838 个证明模块、依赖锁、Lake 配置、编号索引和内核重放模板均与迁移前逐字节一致。

迁移后使用 Lean 4.19.0 和 CPython 3.12.16 运行 `lake --no-cache build`，复用本地已有的构建产物。按上文的 `RereadCache` 别名对照模块后，对 Lake 构建结果执行公理检查和内核重放，核对了 920 个模块、332 个索引定理和 19,677 项逻辑声明。第四篇两版 PDF 的指纹及第四、五篇附录 B 的复算均通过。上表中从空目录编译的记录来自迁移前的独立复验。

输入指纹覆盖本地 Lean 源码闭包、依赖锁、工具链版本文件、Lake 配置、编号索引和复验代码。论文、存档与实验数据另行核对。单篇复验的依赖可能重叠，尤其第一篇与第六篇互用部分引理。各篇单独运行得到的模块数不能直接相加。

<a id="corrections"></a>

## 文本校勘与范围

**原稿中无法按字面成立的说法有单独的反例或适用条件。** 这些地方的勘误和主结果的依赖关系详见各篇说明。

| 位置 | 处理 |
|---|---|
| [I，第 3 页](FirstBatch/I.md) | 核实 $\log_2 C<88$。原稿的近似值末两位为 83，按所示精度四舍五入为 84，偏差小于 $10^{-14}$。 |
| [IV，引理 2.4 和 §2.5](FirstBatch/IV/Revised.md) | 旧稿 (2.9) 的内侧窗口公式有计数为 4 而右侧为 3 的反例。博客修订稿改为外侧窗口，并把整窗泊松点数均值改为 $t^2/2$。修订式、四标签例子和尺度证明均已纳入。 |
| [IV，两版附录 A.3–A.5](FirstBatch/IV/Revised.md) | 对有符号泛函写有限协方差时补足乘积可积性。修正 (A.6) 后统一估计的系数为 4。层蛋糕公式取 $0<p<q$。代码分别给出缺少条件或沿用原常数的反例。两项主极限定理的参数范围保持不变。 |
| [V，§4.2、§7.2 与附录 A.2](FirstBatch/V.md) | 确定等待时间的可见结果用权重 1，随机等待方案依原文使用 $\sqrt T$。二项式左尾在 $p=1$ 时单独证明。 |
| [V，§8.4](FirstBatch/V.md) | 当且仅当 $0<q<1$，已知 $q$ 后下一次尝试仍有两种可能。若要提前从无限序列中选出立即成功的对象，需有 $\nu((0,1])>0$。 |

第四篇附录 B 的模拟以记录的整数终值及保留区间为输入。[样本统计](FirstBatch/IV/SampleRounded.lean) 核验四个印刷数的严格舍入范围，[耦合记录](FirstBatch/IV/PPPBench.lean) 核验保留项和前缀计数。固定种子的 Python 执行与 Lean 逻辑分开检查。没有形式化 Python 解释器或伪随机数生成器，也不把模拟当作极限定理的证明。

本文档的数学对应关系由逐节核对建立。内核检查 Lean 声明及其证明，不能自动判定自然语言翻译是否忠实。论文引用的背景结论以正文实际使用的版本为范围。第五篇表 8.1 中引自其他工作的对照列、各篇的优先权、历史版本的验证状态、叙述性评价和开放问题均未作为已证的新结论。
