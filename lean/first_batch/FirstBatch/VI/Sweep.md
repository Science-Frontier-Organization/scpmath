# VI　固定转移表、空间和轨迹

[第六篇总说明](../VI.md) · [计数器编译](Counter.md) · [确定性版本](../VIDet.md) · [原文](../../../../papers/pdf/2612.42041v1.pdf)

主要命名空间是 `FirstBatch.VI.Footprint` 和 `FirstBatch.VI.Sweep`。底层机器直接采用仓库的 [TapeMachine](../../../../research/phase7b/lean/TapeMachine.lean)。一台机器的有限控制数、空间乘数、规则列表与接受控制号列表固定，不依赖长度 $n$。每个输入有两条可写二进制轨道，一个共享读写头和一条只读长度轨道。单步查看当前格、长度位及左右端标志。

## 定义 3.1–3.4 和命题 3.5

* 一次查询使用全部地址位。地址小于 $n$ 时把它记入轨迹，即使结果随后被丢弃。越界查询返回 0，计为内部转移。真实运行的转移项序列、查询投影和接受条件见 [FootprintRuns](FootprintRuns.lean) 的 `acc_iff`。不将轨迹或预算作为转移输入。
* [FootprintSupport](FootprintSupport.lean) 的 `rereads_card` 证明至少出现两次的不同坐标数等于机器的成本。`class_iff` 把定义 3.2 拆为两条。对所有输入，存在接受计算当且仅当语言取真。对每个正例，至少一条接受计算的成本不超过预算。反例上即使超预算也不能接受。
* [FootprintEncoding](FootprintEncoding.lean) 和 [FootprintSpace](FootprintSpace.lean) 给出四字段编码、解码和位数证明。设有限控制数为 $s$，轨道长度为 $w=(a+1)(\lfloor\log_2(n+2)\rfloor+1)$。编码长度为 $\lceil\log_2 s\rceil+\lceil\log_2 w\rceil+2w$，上界为 $(\lceil\log_2 s\rceil+6(a+1))\log_2(n+2)$。
* [FootprintGraph](FootprintGraph.lean) 的 `ExactGraph` 合并状态计数、独立汇点、全局可靠性、全部接受轨迹以及任意给定预算的等价。图有 $sw2^{2w}+1$ 个状态。若前述位数界的系数为 $c$，则状态数至多为 $(n+2)^{c+1}$。[Footprint](Footprint.lean) 的 `proposition35`、`budget_witness` 把这些性质落实到同一个固定机器与图族。

## 固定表和算术程序的双向模拟

从固定转移表到算术程序用 [TapeCompiler](../../../../research/phase7b/lean/TapeCompiler.lean) 及其依赖。确定性版本见 [DetTape](DetTape.lean)。反向从任意固定程序出发，先经 [Counter.compile](CounterCompile.lean) 把有限算术表达式、循环、分支和查询转成固定计数器指令。其后各步如下。

| 步骤 | 证明 |
|---|---|
| 有限控制 | [Sweep](Sweep.lean) 定义 `Cmd`、`State` 与执行关系 `Run`。[SweepStack](SweepStack.lean) 把复合控制改成执行栈，[SweepSites](SweepSites.lean) 的 `finitePC` 证明可出现的程序位置集合有限。 |
| 生成规则 | [SweepTable](SweepTable.lean) 枚举有限控制和局部视图，生成原机器格式的规则表。[SweepExact](SweepExact.lean) 的 `table_iff` 对每条轨迹双向证明执行一致，`table_det` 保证确定性。 |
| 实现位运算 | [SweepPass](SweepPass.lean) 从左到右扫过轨道并复位。[SweepBits](SweepBits.lean) 证明进位、借位和零测试。[SweepLayout](SweepLayout.lean) 把 $J+1$ 个计数器的同一位交织在一组工作格中，地址轨仍按连续二进制排列。[SweepJob](SweepJob.lean) 和 [SweepPrimitive](SweepPrimitive.lean) 给出读写和溢出条件。 |
| 读取输入 | [SweepTransfer](SweepTransfer.lean) 证明寄存器与地址之间的内部搬移。[SweepRead](SweepRead.lean) 的 `read_run` 给出搬移、一次实际查询、结果回写和清空地址的完整轨迹。初始化从长度轨取值，不探测输入。 |
| 复合程序 | [SweepLower](SweepLower.lean)、[SweepConstruct](SweepConstruct.lean) 和 [SweepRestore](SweepRestore.lean) 处理顺序、分支、选择和循环。`program_iff` 的两边保留相同的完整查询序列。 |

[SweepCompile](SweepCompile.lean) 的 `reverse_compiler` 对每个程序构造一台固定表机器，同时对所有 $n,x,t$ 给出接受轨迹等价。`tape_class` 给出任意预算的类相等，`tape_NL` 给出无预算限制时的等价。[SweepPhysical](SweepPhysical.lean) 的 `tape_D` 和 [SweepTransducer](SweepTransducer.lean) 的 `tape_L` 给出确定性版本。

<a id="twoway"></a>

## §8.2　独立双向输入头的比较

[TwoWay](TwoWay.lean) 在 `FirstBatch.VI.Textbook` 下固定一种双向机器。输入头独立于工作头，每一步只能原地、左移或右移一格。可见当前输入位、首格和右端标志。工作头在四条二进制轨上同步读写。`HeadL` 和 `HeadNL` 允许查看定义 3.1 的只读长度位。`PlainL` 和 `PlainNL` 要求改变任何一格的长度位都不会改变转移关系，因而可以去掉这条只读轨。两种模型都有工作带的左右边界。有限控制、观察字母和可写操作组成的关系对所有输入长度相同。接受仍为有限可达。输入为空时，读头起点就是右端标志。

- [TwoWaySpace](TwoWaySpace.lean) 的 `TM.space` 给出配置的单射编码。包括两个头的位置和四条工作轨在内，位数至多 $(\lceil\log_2|Q|\rceil+12(a+1))\log_2(n+2)$。
- 从随机访问表到双向头，[TwoWayControl](TwoWayControl.lean) 标记原工作头位置。[TwoWayScan](TwoWayScan.lean) 首次从地址轨逐位减一写入计数轨，后续从计数轨减一。每次没有借位溢出时向右走一格。计数为零或输入到达右端就保存回答。随后机器[重置计数轨](TwoWayTally.lean)，逐格数到输入右端。`Shuttle.countLength` 在[长度恢复](TwoWayLength.lean)中证明计数轨恰为 $n$ 的二进制展开。最后[两个头回位并清除标记](TwoWayReturn.lean)，从计数轨取得所需长度位。`Shuttle.blind` 证明整张表均不读取预装长度位。[TwoWayRead](TwoWayRead.lean) 的 `Shuttle.deliver` 证明回答准确，包含越界访问与空输入。[TwoWaySimulation](TwoWaySimulation.lean) 的 `Shuttle.simulate` 证明接受等价与确定性保持。
- 反向用 [HeadPacked](HeadPacked.lean) 的两层编码保存有限控制、输入位置、工作头及四条轨道。[HeadFields](HeadFields.lean)、[HeadSelect](HeadSelect.lean) 和 [HeadTable](HeadTable.lean) 由当前观察筛选可执行的有限表项，并翻译为固定算术语法。确定表只需取第一个可行项。[HeadRun](HeadRun.lean) 证明装载后的逐步模拟。[HeadCompile](HeadCompile.lean) 的 `TM.compile_single` 给出同语言的固定程序，确定机器无需猜测。

[TwoWayEquivalence](TwoWayEquivalence.lean) 合并两向证明得到 `Textbook.unbounded`、`Textbook.deterministic` 和 `Textbook.equivalence`。`Textbook.two_way` 进一步证明去掉预装长度位的双向头模型给出相同的 L 和 NL。这一步不要求移动输入头的路径等于随机访问查询序列，也不把两种读头的重读预算视为相等。

## 停机、长度输出和统一性

**停机。** [SweepSafe](SweepSafe.lean)、[SweepEnds](SweepEnds.lean)、[SweepFinite](SweepFinite.lean) 对实际规则表的可执行后继关系定义良基可达性。`AllHalt.no_chain` 排除从初始配置开始的任何无限执行，包括无法到达接受态的分支。[SweepClock](SweepClock.lean)、[SweepSafeLoop](SweepSafeLoop.lean) 和 [SweepClockTable](SweepClockTable.lean) 把私有计数器的有限性传给表中每一步。[SweepTimed](SweepTimed.lean) 的 `totalize` 证明语言、确定性及任意预算类不变。每条新的接受轨迹在原机器也能实现。每条原接受轨迹可以找到一条成本不增的新接受子序列。这里允许删去环路，区别于上面无时钟编译的逐轨迹等价。

**全部执行前缀。** 为核实注 3.3 中计步本身不产生额外查询的说法，[ClockTraceScan](ClockTraceScan.lean) 直接给原表附加独立二进制计时轨和读写头。固定的 32 项局部表逐格进位，回到首格后才允许原表继续执行。[ClockTraceMachine](ClockTraceMachine.lean) 和 [ClockTraceReplay](ClockTraceReplay.lean) 证明运行在任意位置截断时投影保留查询序列。对给定的原配置 $q$ 与轨迹 $t$，带钟前缀存在当且仅当原系统存在不超过 $2^w$ 步的相应前缀，$w$ 为计时轨宽度。[ClockTraceSpace](ClockTraceSpace.lean) 将控制、轨道、独立头和可选拒绝位计入对数空间。

[ClockTrace](ClockTrace.lean) 的 `remark33` 给出有效边语义的前缀、空间、时间、确定性、接受和预算结论。若显式选择了错误答案，控制可以在实际探测后进入拒绝态。[ClockTraceReject](ClockTraceReject.lean) 将这类终止动作与存档选择器逐步对应。`remark33_checked` 把触发拒绝的最后一次探测也计入前缀，`checked_iff` 证明两种带钟语义的接受轨迹相同。上述独立计时轨和前述 `Sweep.totalize` 的双轨编译是两种构造。

**长度输出。** [TapeOutput](TapeOutput.lean) 的 `TapeMap` 要求同一台确定性、无查询规则的机器对每个 $n$ 都停在输出所需数值的状态，二进制输出在地址轨上。[SweepOffline](SweepOffline.lean) 和 [SweepTransducer](SweepTransducer.lean) 编译这类无输入查询的计算。[SweepLength](SweepLength.lean) 的 `length_iff` 证明 `LogMap K ↔ TapeMap K`。

**一元输入。** 第 9 页关于一元转录机的等价见 [TwoWayUnary](TwoWayUnary.lean)。[UnaryOutput](UnaryOutput.lean) 用双向输入头读取 $1^n$，停机时由地址轨给出二进制输出。`UnaryMap` 只允许不读取长度位的确定表。[UnaryArithmetic](UnaryArithmetic.lean) 和 [UnaryCompile](UnaryCompile.lean) 把一元输入上的转移编成固定算术程序，精确保持部分输出关系。另一方向用 `Shuttle.prints` 证明双向头模拟保留终态的地址轨内容。`Textbook.length_iff` 因此给出 `LogMap K ↔ UnaryMap K`。

**统一电路。** [SweepNetwork](SweepNetwork.lean) 的 `Generator` 对输入数、门数界和每种局部连线查询使用固定的长度计算表。`generator_iff`、`tape_AC` 把它和 [Network](Network.lean) 的分层电路定义连接起来。[SweepFirst](SweepFirst.lean) 的 `proposition4` 也给出第一篇命题 4 的固定表版本。[第一篇的固定表定理](../I/Physical.lean) 进一步给出总停机判定机和逐位打印机。这两条交叉结论均能从第一篇入口复验。

## 逐位输出电路

[SerialDescription](SerialDescription.lean) 使用三个头字段，依次为深度、使用的输入数、宽度。接着从输出层开始按层号和门号列出每个门的类型、元数、输入编号、真值表和端口。自然数 $k$ 编为 $k$ 个 1 后接一个 0。[SerialIndex](SerialIndex.lean)、[SerialFetch](SerialFetch.lean) 和 [SerialCode](SerialCode.lean) 给出寻址、解码、规模界与解码后的求值。

[SerialTable](SerialTable.lean) 使用固定确定性转移表。生成器只知道长度，长度参数计入两个端标。输出指令向 0 或 1 号端口写位，收到固定应答，写出的位不能回读。[SerialForward](SerialForward.lean) 中 `tapeAC_presentation` 同时给出逐位正确性、精确字段数、多项式位数与工作空间界 $2c_A\log_2(n+2)$，包括长度 0。

[SerialBounds](SerialBounds.lean)、[SerialSignal](SerialSignal.lean)、[SerialMonitor](SerialMonitor.lean) 和 [SerialReverse](SerialReverse.lean) 给出反向构造。`tapeAC_iff_serialAC` 从只要求固定机器产生正确电路串的定义恢复局部连线查询，未在顺序输出定义中预设局部可查询性或多项式位数。[Serial](Serial.lean) 证明虚拟长度的生成器复用原电路的每一位。
