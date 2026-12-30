# 第六篇的固定算术程序与计数器代码

导入 [CounterCompile](CounterCompile.lean)，命名空间为 `FirstBatch.VI.Counter`。

`compile P` 对任意固定的 `Phase7B.Uniform.Program` 给出一份固定的 `Code` 和常数 d。对每个 n、每条输入 x、每条查询轨迹 t 和任意 k ≥ (n + 2)ᵈ，源程序的 `Success P x t` 当且仅当计数器的 `Accept c k x t`。若 P 的猜测指数为零，生成的代码不含选择。量词允许同一代码对应多个容量。对空输入也成立。

## 基本指令和算术

[Counter](Counter.lean) 定义寄存器、语法及执行关系。自增溢出时没有合法后继，自减在零处饱和。查询用原地址读取后将位值写回同一寄存器。执行语义只收集有限完成轨迹。[CounterExec](CounterExec.lean) 的 `Exec.unique` 证明确定性代码的完成轨迹和末状态唯一。

| 原语 | 核验 |
| --- | --- |
| 清零、字面量、搬移、加减 | [CounterMove](CounterMove.lean) 给出所有寄存器的精确更新。 |
| 复制、累加和乘法 | [CounterCopy](CounterCopy.lean) 消耗源后再从临时格恢复。[CounterMultiply](CounterMultiply.lean) 逐轮累加并保持低位寄存器前缀。 |
| 整除和取模 | [CounterDigits](CounterDigits.lean) 保持商乘除数、余数及未消耗数之和不变。[CounterDivide](CounterDivide.lean) 另处理除数零，商取零、余数保留原数。 |
| 最高位 | [CounterHigh](CounterHigh.lean) 每到下一个二的幂时翻倍，实现 2^⌊log₂ a⌋。输入 0 按 Lean 的 `Nat.log2` 约定返回 1。 |
| 全部算术项、条件分支 | [CounterLoad](CounterLoad.lean) 与 [CounterTerm](CounterTerm.lean) 对语法作结构归纳。两子项使用相邻起始位置，比较使用饱和减法和零测试。 |

`Sources` 规定长度、当前状态、选择值与每个索引从何处读取。若 `L.Below i`、`L.Reads e r`、`Term.Fits e b` 且 2(t.limit b + 1) < k，则 `exec_load` 将 t 在 e 下的值放入寄存器 i，前 i 格不变。若另有 j < i，`exec_assign` 将结果放入 j，前 i 格内其余值不变。`assign_exact` 证明任意完成执行都无输入查询并符合这一规约。起始位置 i 及更高位置可以用作临时空间。

## 完整程序

1. 使用归档的 `single_probe` 把每轮守卫化为单个地址项。这一变换保持全部接受轨迹及猜测指数。
2. [CounterBounds](CounterBounds.lean) 在第 0 至 4 格依次保存长度、状态、选择、零和运行标志。`Sim.room_poly` 同时控制所有算术项的中间值。空间指数独立于 n 和执行轮数。
3. [CounterPick](CounterPick.lean) 与 [CounterChoice](CounterChoice.lean) 用二选一的有限语法精确生成每个合法猜测。猜测指数为零时直接跳过。
4. [CounterRound](CounterRound.lean) 的 `Sim.forward_round` 和 `Sim.back_round` 双向模拟单轮。一次地址越界按原约定读到假值，无轨迹项。越界状态按原程序的 `clip` 变成拒绝状态。
5. [CounterRun](CounterRun.lean) 通过循环归纳和 `Program.exact_trace` 把单轮对应提升到整个程序的接受轨迹。无需给接受路径长度设定时限。

Lean 4.19.0 与 mathlib v4.19.0 下，入口及其导入的 16 个 `FirstBatch.VI.Counter*` 模块共 352 项定理声明，含自动生成项。全体传递公理检查仅见 `propext`、`Quot.sound`、`Classical.choice`。

## 确定性双轨机的逆向模拟

另导入 [DetTapeOutput](DetTapeOutput.lean)，命名空间 `FirstBatch.VI`。双轨机沿用归档中的共享读头、工作轨、地址轨、只读长度位和显式输入探测指令。

* [DetTapeSeek](DetTapeSeek.lean) 以控制、视图和指定答案为参数，顺序查找第一条使能规则。确定性条件 `Sweep.Deterministic` 保证同控制、同视图下不能同时存在内部规则和探测规则，且同一答案的规则相同。
* [DetTapeAction](DetTapeAction.lean) 将查找编译成固定语法。若某回答没有使能规则，进入无接受后继的状态 2。[DetTape.simulate](DetTape.lean) 在不增加猜测的条件下生成 `guesses = 0` 且 `Single` 的程序。对所有 n、x、t，双轨机与该程序具有完全相同的接受轨迹。
* [Sweep.TapeMap.logMap](DetTapeOutput.lean) 证明任意按 [TapeOutput](TapeOutput.lean) 定义的无查询确定性长度转换器都给出 `LogMap`。保留终止控制的完整配置编码，到达终止控制后输出地址轨的二进制数值。这里的额外初态专门用于初始化读头位置。
* 四个 `FirstBatch.VI.DetTape*` 模块的 54 项定理声明同样只依赖上述三项标准公理。
