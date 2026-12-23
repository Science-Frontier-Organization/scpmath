# 技术记录节选 · Dated technical record

2026-12-23 UTC。本页按原时序保留技术断点。早期的待办与临时名称已过期。冻结结果和未完成项以[交接报告](../PHASE7B_HANDOFF.md)为准。省去工作流指令。<br>
These historical notes preserve intermediate steps and provisional module names. The [final handoff](../PHASE7B_HANDOFF.md) supersedes all task lists. Operational instructions are omitted.

- 只读基线 688032eb8612caa3041e43c65e340d031f0826125473b673b5f378dbe789a642。C 单元与 Ports.all_lengths 已定位。工具 tools/compile.py 对照 phase6/SHA256SUMS，按依赖重建了 17 份 Lean 4.19.0 + Std 源码。临时 .olean 在 build。未使用其他项目的缓存。
- 已确认 Ports 的全长定理针对每个正例存在一条接受见证。小程序的均匀正例覆盖率至多 2^(-floor(n/M))。尚需连接数值地址、统一机器与上界。源构造是移位版，不用有限域。
- 预定的 RR 转换独立于函数。枚举至多 k 个坐标及猜测值，先验证猜测，随后在原图中把匹配这些坐标的文字变为自由边，删去相反文字。在每个固定记录上应用同一只读一次覆盖定理。记录总数靠二项式加权计数控制。整个图始终需要可靠，不能排除越预算假阳性。
- 先例正在复核。Jukna、CEMP 的全称路径条件和 Jukna 的时间存在条件不能互换。待查 Jukna–Razborov、1NL、近期结果。
- 分级沿用 A 文献、B 直接推论、C 完整纸证待审、D 缺口、E 条件、F 实验、G 否证、H 具体类型机械核验。本文件最早几段为当时记录，按末尾最新进展和最终验收记录恢复。

08:46。Trace、Cache、Coverage、Linear 四个新模块通过初编，定理 shift_transfer 的公理打印仅见标准三项。TRANSFER.md 已落盘。一般转移损失 2^k V(n,k)，显式预算 floor(n/(1024M))，全正例覆盖上限 2^(-509g)，对任意可靠图成立。未完成实际数值地址、机器和统一判定算法。

08:48。Address.lean、Flat.lean、Growth.lean 已通过初编。hard 采用零起始 seal, source, tail, coeff 顺序，短长 n<den 全拒，分母 den=1024*step。binary_coverage 直接给 Fin n 上完整正例枚举的比例，nonuniform_lower 已排除所有最终不超过 quota 的预算和非一致多项式状态族。还没有引用统一性或任何外部结果。构造机器时直接使用 SmallWitness 和 nonuniform_lower。

08:58。Configurations.System.trace_iff 和 TapeMachine.Machine.compile 通过，实际低层双工作轨机器按有限表运行，每次读取记录完全保留。查新关键纠正见 LITERATURE.md，Jukna–Razborov 1998 §4 pp.236–237 定义 16 之后未编号段落即 ordinary strong 版本。请勿宣称存在量词原创。下一步按 notes/UNIFORM_PLAN.md 构造固定语法的守卫解释器、统一机器和困难函数上界。

09:09。Arithmetic、Schedule、WordMachine、Execution、Decider、FoldLaws、ShiftLayout 已分别初编。Program.exact_trace 通过，逐步接受轨迹与整轮 Macro 的双向等价。test_exact 证明一次判定的查询串和真值。ShiftSeries 的 series_ok 点值已通过，all_ok 的形式核验在调整，勿递归展开极大的固定 D。之后封口、目标分离、审查与干净重放。考虑按比例填充给出各个小正比例之间的严格层次，不能混淆 logspace 归约和保留查询的编译。

09:11。ShiftSeries.raw_test 泛型化避免展开 D，ShiftSeries、ShiftTest、Separation 已初编。精确语法模型内 Uniform.read_once、linear_rate、against_tape 通过 Lean，判定算法 Verifier.in_L 只用算术、顺序折叠、二元逻辑和单比特读。当前 outer 对更大类需包含前提，后续补多项式时间求值，统一性桥与独立重放。

09:20。Stabilize → Tables → Tabulate → Reachability 通过，具体同步布尔表 P 的 Uniform.to_P、strict_P 已闭合。WordBounds、Prices、TableBounds 通过，所有子项、循环变量和表计费多项式。通常图灵机时间的解释需纸证。Phase6 原有 BOOLEAN_EXPLICIT.md §4 末已有移位版线性数据重读纸证，当前改用函数无关缓存转移 H，勿重复计作首次线性推广。文献补查含 1NL、擦除和配额。下一阶段考虑最小指令集建模，填充、层次、反例、重放。

09:24。主结果四项固定字程序与布尔表内均已闭合初编，待全程干净重放。当前方向见 notes/PROBE_PLAN.md，强检固定语法至每次单探针的编译与统一性，以及填充的影响。尚需完整中文证明、查新审查、依赖图、可复现材料。

09:32。SourceTrace, ProbePath, ProbePair, ProbeLoop, Expressible, LowerGuard, Counted, Packed, PackedSyntax, Continuation, ProbeNormal 已初编。Probe.single_probe 使任意守卫程序化为仅一读项、确定性选择指数原封保留、任意成功查询串双向等价。Probe.normal_limit 保持所有预算。未用额外编译器公理。下步虚拟长度 m(n) 与前缀缩放、层次、模型审查。

09:43。Window/Virtual/Rescale 已得到精确查询串投影，Rates/Hierarchy 以短长度切除法闭合有理小比例的严格层次。SavedAddress/CacheProgram/CacheExact/Allowance 验证单次预读缓存，任意预算加常数类不变，最终单调性成立，仅适用于非确定性存在预算。Plateau 给出第二份更一般的层次证明，若两有理比例相同则较小档已饱和至 NL；L 内版本也成立。直取 hard 的有限个比例填充之一见证，非有效地确定哪一个。后续可做有序读一次比较，主定理与编译报告、干净重放。

09:44。发现初编误用了与 Phase6 同名的 Rates 模块，已将本轮文件改名为 BudgetRates.lean，未改命名空间。旧 build 目录不列为验证证据。构建器加入两树重名检查、导入环检测及对象与日志的散列检查。正在从基线重建依赖。在干净重放前，上述初编均不视为最后核验。

09:49。64 模块（17 旧、47 新）修名后已全部由 compile.py 重新编译。DEFINITIONS.md、RATES.md 已补。Halves/OrderedCut/Ordered 初编通过，有序见证严格弱于任意 RO，前后半相等使用 2^m 截点下界，哪怕各半内部任意重读。下一步用逐步复制投影形式检验读序和编码，另检查标准机器桥、文献、依赖与复现。

09:53。Copies/CopyCode/CopyWalk/OrderedCopy/Projection/PullL 初编。Covering formula 通过复制投影表示每个 NL 语言，副本输出 M=(n+2)^(d+3)，每块 n 位加两个 0，新程序每步取下一块的一个位置或静默。逆像保持确定性 L。Copy.limited_vs_L 对任意 k 给出 Sub (Limited k) L ↔ L=NL，故没有证明 RO 与 L 无条件不可比。对 hard 的非封闭有具体见证。

09:58。复编 73 个模块通过。Projection 文件为避免与旧版未导入的模块重名，已改为 CopyProjection。Tests.cost_total / time_lower 通过初编。Phase6/check.py --unit C --strict 对 341 个清单文件、once 和 shift、依赖图回读均通过，最终还要自动收录报告。01:24 工作时长左右，当前按 notes/TAPE_PLAN.md 交叉核验精确模型。

10:04。TapeDigits → TapePack → TapeCode → TapeSyntax → TapeReplay → TapeCompiler 初编通过。Machine.simulate 保持所有接受请求串，从低层固定表机器到单探针程序，Theorem contained 直接包含受限类。原 Machine.compile 仍可独立使用。下一步文档、复现、先例复核与必要的底层上界交叉检查。对照数学结论，不声称已将任意字程序反编译到特定的两轨表机器。
