# 第六篇的确定性结论、对数前缀和单向读取

原文为 [Strict Constant-Factor Hierarchies for Reread Budgets in Nondeterministic Logspace](../../../papers/pdf/2612.42041v1.pdf)。可分别导入 `FirstBatch.VI.DetLog`、`FirstBatch.VI.Halt`、`FirstBatch.VI.DetOneTape`，省略命名空间 `FirstBatch.VI`。

## 注 3.3 第四项

[Halt](VI/Halt.lean) 的 `Halt.totalize` 从任意固定程序构造一台在所有分支上均停机的程序。保留猜测指数、语言和单探针性质，同一个构造对任意预算函数保持等价。任意原接受轨迹在新程序中都有一条成本不增的接受子序列，每条新接受轨迹也都是原程序的接受轨迹。确定性情形的接受轨迹集合完全相同。`Halt.limited_iff` 和 `Halt.deterministic_iff` 分别给出非确定性与确定性预算类不变。

- [HaltSimple](VI/HaltSimple.lean) 的 `erase_cycles` 对一般系统删去输入固定时重复的配置，计入起点和终点，重读坐标集合只会缩小。[HaltShort](VI/HaltShort.lean) 在程序的整轮边界应用这一结论，得到轮数严格小于原程序控制字容量的接受计算。
- [HaltGuard](VI/HaltGuard.lean) 和 [HaltCompile](VI/HaltCompile.lean) 直接处理嵌套条件与折叠。计数器用原控制字容量为基数编码，用尽时读地址全部改成输入长度并拒绝。[HaltReplay](VI/HaltReplay.lean) 的 `Compiled.exact_clock` 给出了限时整轮计算的精确双向对应。
- [HaltBranches](VI/HaltBranches.lean) 的 `AlwaysHalts` 使用真实机器内部步和查询步，对任意起点与输入约束所有有限执行前缀和无限状态序列。只有接受、拒绝两态无后继。[HaltRank](VI/HaltRank.lean) 的严格递减秩还计入条件内每一条实际指令，[HaltTotal](VI/HaltTotal.lean) 给出统一多项式界。
- [HaltNoExtra](VI/HaltNoExtra.lean) 的 `Compiled.no_extra` 将原系统的终点测试放宽到任意状态，证明每条新程序的有限查询前缀可由原程序原样发出，包括拒绝计算和只执行了部分指令的情况。

## 注 6.9 和相关结论

`D k f` 要求同一个 `Phase7B.Uniform.Program` 的猜测指数为零、全局语言恰为 f，并在每个正例上满足预算 k。重读成本沿用原有 `Phase7B.cost`，只统计至少出现两次的不同下标。`D.unique_trace` 与 `D.all_traces` 验证该程序在固定输入上的所有接受轨迹相同且满足预算。

| 原文 | Lean 结论 | 实现 |
| --- | --- | --- |
| 引理 4.7 和注 6.9(1) | `patch_once` 对任意程序保持猜测指数。n 小于截止值时，接受轨迹恰为 0 到 n−1 的完整扫描，且仅当真值表接受时存在。其余长度的全部接受轨迹与原程序一致。 | [DetTable](VI/DetTable.lean) 把读过的前缀作为带定界位的整数状态，按长度和状态号编译有限表。[DetPatch](VI/DetPatch.lean) 在长输入分支保留原状态上界检查，避免扩大状态空间产生新的接受计算。 |
| 注 6.9(1) | `patch_limited`、`D.transfer` 同时允许语言有限修改与预算最终支配。`D.lemma47`、`D.eventually_mono`、`D.simulate` 分别给出修补、单调性与定理 4.5 的确定性版本。 | [Deterministic](VI/Deterministic.lean) |
| 注 6.9(2) 和定理 5.2 | `D.R h a` 对应 D(h,a)，`D.Star` 取所有正常数倍的并。`D.saturation_witness` 给出最小迭代下标及相应的统一电路性质。`D.theorem52` 给出两条等价式。 | [DetSaturation](VI/DetSaturation.lean) |
| 推论 5.3 和命题 5.4 的确定性版本 | `D.star_linear`、`D.corollary53` 的极限类为 L。`D.proposition54`、`D.plateau`、`D.hard_list` 给出有理线性预算的有限候选与具体困难语言。 | [DetList](VI/DetList.lean) |
| 注 6.9(3) | `D.theorem62`、`D.theorem62_wide`、`D.explicit_zero` 给出线性严格分离、附录 B 扩展范围与零端点显式填充。`D.cut_upper` 对受限前缀给出确定性上界。`D.theorem65` 和 `D.corollary68` 给出一般次线性尺度及多对数实例。 | [DetHierarchy](VI/DetHierarchy.lean) |
| 注 6.9(4) | `D.outer_to_inner`、`D.inner_to_outer`、`D.corollary67` 用 a < a′ < b′ < b 的两次包含，给出单层外取整有理幂预算的严格分离。 | [DetHierarchy](VI/DetHierarchy.lean) |

## 第 6.5 节

[DetStore](VI/DetStore.lean) 证明前缀位的存取算术与状态容量。[DetStoreProgram](VI/DetStoreProgram.lean) 编译预计算、装入、内部模拟三段。取第 i 位所需的 2^i 通过逐次翻倍计算，使用已有的寄存器指令。[DetStoreProof](VI/DetStoreProof.lean) 通过剩余轮数严格减少证明接受计算双向对应。[DetPrefix](VI/DetPrefix.lean) 的 `Store.compile` 对每个 L 中的源语言给出确定性程序，全部接受轨迹恰好依次读取前 m(n) 位，内部模拟不再访问输入。

[DetLog](VI/DetLog.lean) 的 `logarithmic_prefix_exact`、`logarithmic_prefix` 使用最终的大 O 条件和 `LogMap`，证明前缀限制属于 L、零重读类和递增轨迹类，且图下界中的指数项至多为多项式。`logarithmic_cut` 取 m(n) = min(n, d h(n)) 和论文的困难语言 H。结论只涉及这种前缀限制构造。一般对数预算分离与确定性常数开销消除仍属原文开放问题。

## 第 7.1 节和定理 7.2

- [DetCache](VI/DetCache.lean) 中 `Buffer.buffer` 给出单格缓存的完整编译。它保留猜测指数，静默步骤不丢失缓存。接受轨迹恰为原轨迹合并连续重复下标后的结果，反向也成立。`Buffer.weak_to_onePass` 只要求每个正例有一条非递减轨迹。
- [DetOneWay](VI/DetOneWay.lean) 的 `Reader` 是同一有界寄存器模型的单向读头版，允许读取长度和头位置，读头可停留或右移。`Reader.compile`、`oneWay_increasing` 验证这种 1-NL 的包含关系。`ordered_separation` 合并已有的半串相等下界与 `halves_deterministic`，得到单向类包含于 O，O 真包含于零重读类，且半串相等由同一台确定性程序零重读实现。
- 统一机器与长度可计算性分别使用 `Uniform.Program` 和 `LogMap`。与归档双轨机的衔接见 [Counter](VI/Counter.md) 和 [SweepCompile](VI/SweepCompile.lean)。

## 第 7 节的固定转移表版本

[DetOneTapeModel](VI/DetOneTapeModel.lean) 的 `OneTape.Machine` 具有单向输入头、共头的两条对数长二进制工作轨和只读长度轨。输入头从第 0 格开始，允许原地停留与向右移动，转移可区分首格和末尾标记，也可忽略输入位。所有转移都来自固定有限表。空输入下起点同时是末尾。配置数恰为归档工作机的配置池长度乘以 n+1。

[DetOneTapeReader](VI/DetOneTapeReader.lean) 的 `OneTape.Machine.compile` 把表编译成 `Reader`。每条接受计算在另一边都有对应计算，源机的查询轨迹是读取程序轨迹的子序列。读取程序会在初始化和静默操作时查看当前格。经单格缓存并还原成随机访问双轨机后，[DetOneTape](VI/DetOneTape.lean) 的 `OneTape.ordered_table` 证明目标机全部接受轨迹都严格递增。

`OneTape.ordered_eq` 按定义 7.1 的存在性见证给出固定表有序类与 `OnePass` 的等价性。`OneTape.theorem72` 至 `OneTape.corollary75` 覆盖单向包含、半串相等严格分离、复制投影表示与逆像非封闭、反向包含判据。`OneTape.inverse_L` 结合双轨机的 `Sweep.tape_L` 与归档 `Copy.inverse_L`，给出确定性固定转移表对该复制投影逆像的封闭性。

## 核验

Lean 4.19.0 编译入口 `FirstBatch.VI.DetLog`，共 13 个 Det 模块。逐模块汇总全部定理声明（含自动生成项），传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。在这些声明的依赖闭包中，非确定性 `add_constant`、`drop_one`、`memoize`、`Uniform.eventually_mono` 均未被使用。

另核验 `FirstBatch.VI.Halt` 的 13 个 Halt 模块共 135 项定理声明，以及 `FirstBatch.VI.DetOneTape` 的 6 个 DetOneTape 模块共 81 项定理声明。两组均只依赖上述三项标准公理。
