# VI　非确定性对数空间中重读预算的严格常数因子层次

[六篇总览](../README.md) · [论文](../../../papers/pdf/2612.42041v1.pdf) · [Lean 入口](VI.lean) · [编号索引](Index.md) · [固定表与轨迹](VI/Sweep.md) · [计数器](VI/Counter.md) · [确定性和单向读取](VIDet.md)

入口 `FirstBatch.VI` 将 [Phase 6 的分支程序下界](../../../phase6/source/lean/)、[Phase 7B 的机器与层级](../../../research/phase7b/lean/) 和这里的新增证明合并。以下名称省略 `FirstBatch.VI`。`Sweep` 下的版本以与长度无关的固定转移表表述结论，`D` 是确定性预算类的程序版本。文中的 $N$ 和 $n$ 都是输入长度，$M$ 在代码中记作 `step`，$B=1024M$ 记作 `den`。预算计算使用自然数除法或非负实数的向下取整。

## §§1–3　语义和空间

[FootprintRuns](VI/FootprintRuns.lean) 的 `Footprint.Clauses` 原样分开 (1) 的全局正确性和 (2) 的合规见证存在性。[FootprintSupport](VI/FootprintSupport.lean) 证明 `cost` 恰为出现至少两次的不同下标数。任意有限转移项序列与接受查询轨迹的对应、越界查询、可逆编码、位数界和命题 3.5 的同一张配置图见[固定表与轨迹](VI/Sweep.md)。[Footprint](VI/Footprint.lean) 的 `budget_witness` 同时给出两条语义要求、对数空间和图上版本。

[计数器](VI/Counter.md) 及 [SweepCompile](VI/SweepCompile.lean) 给出从算术程序返回固定转移表的构造。它与已有正向编译一起证明 `Sweep.tape_class`、`tape_NL`、`tape_L` 和 `tape_D`。注 3.3 的停机变体由 [SweepTimed](VI/SweepTimed.lean) 的 `totalize`、`halting_class` 及 `halting_det` 给出。[ClockTrace](VI/ClockTrace.lean) 的 `remark33`、`remark33_checked` 还为独立计时轨实现验证了全部有限前缀，包括在选择错误回答后拒绝时发生的探测。允许非停机分支的原定义以有限接受计算为准。

## §4　缓存、改变长度和有限修补

| 原文 | Lean 实现 |
|---|---|
| 引理 4.1、定理 4.2、注 4.3 | [SweepPhysical](VI/SweepPhysical.lean) 的 `lemma41` 构造一个可任选预读位置的固定表，给出全部新接受轨迹与 `saved` 的精确等价。[CacheExact](../../../research/phase7b/lean/CacheExact.lean) 证明其程序语义。[CacheBits](VI/CacheBits.lean) 的 `dedicated_registers` 给出可回读的 $\lceil\log_2(n+2)\rceil+1$ 位地址及回答寄存器。`cache_step`、`cache_run` 和 `lemma41_registers` 验证真实预读、哨兵分支和复用。该位数只计专用缓存字段。`theorem42` 对任意函数 $k$ 和自然数 $c$ 给出 $R(k+c)=R(k)$。[SerialUnion](VI/SerialUnion.lean) 的 `constant_budget_union` 证明 $\bigcup_{c\in\mathbb N}R(c)=R_0$。预选位置使用非确定性，此处没有断言相同的确定性消除定理。 |
| 推论 4.4 | [SweepPatching](VI/SweepPatching.lean) 的 `corollary44` 由最终预算支配得到类包含。 |
| 定理 4.5(1)–(2) | [Length](VI/Length.lean)、[Composition](VI/Composition.lean)、[LogClosure](VI/LogClosure.lean) 给出确定性长度程序的多项式界与复合。[Compiler](VI/Compiler.lean) 和 [Simulate](VI/Simulate.lean) 在真实长度模拟虚拟长度，精确删除仅查询填充位的记录。`Sweep.exact_simulation` 对全部接受轨迹双向成立。预算上界可取 $\min\{k(K(n)),K(n),n\}$。 |
| 定理 4.5(3) | [Keys](VI/Keys.lean) 编码生成器查询，[Network](VI/Network.lean) 给出分层门、布尔求值与局部连接，[Embed](VI/Embed.lean) 和 [Connections](VI/Connections.lean) 给出 `asNet_correct`、`Network.uniform`。对所有 $K(n)\le n$，生成器保留常深度、奇偶门及多项式规模界。[SweepNetwork](VI/SweepNetwork.lean) 的 `theorem45`、`theorem45_det` 合并三项。 |
| 引理 4.6–4.7 | [Patch](VI/Patch.lean) 与 [SweepPatching](VI/SweepPatching.lean) 的 `lemma46`、`lemma47` 证明窗口复合、准确复原与有限修改不变性。`finite_patch` 的短输入接受轨迹严格按顺序扫描一次，长输入上的所有原接受轨迹保持不变。 |

[Serial](VI/Serial.lean) 补充定理 4.5(3) 的顺序输出版本。`Serial.reindex` 对任意可计算的长度映射 $K$ 构造描述串完全相同的生成器。`Serial.serial_prefix` 与 `Serial.theorem45_serial` 在 $K(n)\le n$ 时验证前缀求值，详见[输出格式和机器](VI/Sweep.md)。

## §5　一般尺度的饱和

[Admissible](VI/Admissible.lean) 用实数的下极限和上极限表述定义 5.1。`bounded` 明确上极限是有限的，避免对无上界序列使用 Lean 条件完备序中的默认值。下界零由 `ratio_bound` 自动给出。$K,U$ 的可计算性由 `LogMap` 表示，等价于[无查询固定表](VI/SweepLength.lean)的 `TapeMap`，也等价于[一元输入转录机](VI/TwoWayUnary.lean)的 `Textbook.UnaryMap`。$K(n)\le n$、$n\le U(n)$ 和 $K(U(n))=n$ 在一个共同的尾部成立。

[Telescoping](VI/Telescoping.lean) 的 `Admissible.eq3`、`eq4` 对应两条极限估计。[Saturation](VI/Saturation.lean) 证明传播与逆向恢复，[SweepSaturation](VI/SweepSaturation.lean) 的 `theorem52` 同时给出非确定性和确定性三项结论，包括与 L 相交的版本。若 $F$ 在所有正常数倍的并中而不在较低一级，存在固定的 $j$ 使迭代后的语言分离两级。源语言的 L 性质得以保留。当 $K(n)\le n$ 对所有长度成立时，统一电路性质也保留。

[Linear](VI/Linear.lean) 和 [SweepRational](VI/SweepRational.lean) 的 `corollary53` 与 `proposition54` 处理线性尺度、整数比例的精确取整及有限候选。[Candidates](VI/Candidates.lean) 的 `Admissible.candidates` 对给定有效上界 $j_0$ 找到最小的合格下标 $j\le j_0$。这一存在性证明使用语言类的成员关系，未给出从常数端点计算具体分离下标的算法，与注 5.5 的限制一致。

## §6 和附录 A–C　严格层级

| 位置 | 核对内容 |
|---|---|
| §6.1、附录 A | [Transfer](VI/Transfer.lean) 将缓存引理写为对任意有限坐标集、无重复输入列表及任意可靠图的 `theoremA1`，状态数用 `Nat.card` 度量。`propositionA2` 对 $n\ge B$、$s+g(n)\le 2^{\lfloor n/M\rfloor}$ 给出正例非空和覆盖比例至多 $2^{-509g(n)}$。`Sweep.theorem61` 给出同一困难语言 $H$ 的 L 与统一电路上界及图下界。[Coordinate](VI/Coordinate.lean) 的 `provenance`、`inverse_iff` 证明 $n<B$ 时为空，$n\ge B$ 时与第一篇函数一致，并给出坐标双射、两台计算正反方向的固定无查询表及回读的唯一性。`query_bits` 把配对后的查询长度换回原始 $n$，配置位数至多 $125c_A\log_2(n+2)$。 |
| 常数、附录 B | [Constants](VI/Constants.lean) 和 `Phase7B.Results.constant_value` 验证 $C=2^{88}-2^{45}$、$2^{503}<B<2^{504}$，以及 $1/B$ 与 $\lceil(C+7)/7\rceil$ 的十进制近似。[Entropy](VI/Entropy.lean) 验证 $\kappa=1/(1024C)$ 的二元熵条件及 $0.09809$ 的近似。 |
| 注 6.4、附录 B | [Overlap](VI/Overlap.lean) 的 `cor17_budget` 从第一篇推论 17 得到 $1/(16M)$ 的排除结论。[Wider](VI/Wider.lean) 与 `wide_finite` 只对重读的数据坐标计数，证明在 $s\le 2^{4u}$ 时，预算 $\lfloor n/(7M)\rfloor$ 的覆盖比例至多 $2^{-u}$。这也推出原文 $s+r\le 2^{4u}$ 下的结论。 |
| §6.2 | [SweepHierarchy](VI/SweepHierarchy.lean) 的 `theorem62` 给出 $0\le a<b$、$a\le 1/B$ 的严格分离。`remark64` 把范围扩至 $a\le 1/(7M)$。[SweepRational](VI/SweepRational.lean) 的 `remark63` 在 $a=0$ 直接构造对每个次线性预算均不属于较低类的前缀语言。 |
| §6.3 | [Sublinear](VI/Sublinear.lean) 的 `Grows` 以任意整数常数倍的最终不等式表示 $h=\omega(\log n)$ 和 $h=o(n)$。[Suffix](VI/Suffix.lean) 固定输入后缀，在每个长度得到受限的图。`cut_obstruction` 比较多项式状态上界和前缀图下界。`Sweep.theorem65` 由此证明一般尺度的严格层级。 |
| 定理 6.5 前的反例和注 6.6 | [Dyadic](VI/Dyadic.lean) 对不超过 $\sqrt n$ 的最大二次幂构造尺度，证明可计算性、增长条件和 $a/b\ge1/2$ 时不存在所需缩放对。[InverseBarrier](VI/InverseBarrier.lean) 的 `no_log_padding` 对增长慢于任意正幂的尺度证明所需的逆填充无法由对数空间长度程序完成。 |
| §6.4、附录 C | [Roots](VI/Roots.lean) 处理有理幂和整根。[Bisection](VI/Bisection.lean) 与 [BisectionRoots](VI/BisectionRoots.lean) 给出二分查找、迭代界和向上、向下取整的固定表输出。`lemmaC1_tape` 对任意正分子分母成立。[ScaleLimits](VI/ScaleLimits.lean) 与 [Scales](VI/Scales.lean) 给出缩放极限及幂次、对数尺度的增长证明。 |
| 推论 6.7–6.8 | `Sweep.corollary67` 使用单次外取整 $\lfloor c n^{p/q}\rfloor$，$0<p<q$。`sqrt_example` 取 $1$ 和 $1.01$ 两个常数。`Sweep.corollary68` 使用 $\lfloor\log_2(n+2)\rfloor^p$，$p\ge2$。三个结论都含非确定性和确定性分离，分离见证兼有 L 与统一常深度奇偶电路上界。 |
| 注 6.9、§6.5 | [确定性说明](VIDet.md) 展开确定性转移、取整和对数前缀缓存。`logarithmic_prefix`、`logarithmic_cut` 给出长度仅为对数级的受限前缀可存储且只需按序读取一次的结论。 |

## §§7–9　读取顺序、复制投影和结论边界

[DetOneTape](VI/DetOneTape.lean) 以固定单向读取表和随机访问表给出 §7 的结果。`OneTape.theorem72` 证明单向类包含于有序查询类，后者严格小于零重读类。两半相等语言是分离见证。`theorem73` 对任意 NL 语言给出有序语言和复制投影。`corollary74` 在最终不超过 $g$ 的预算下证明逆像封闭失败。`corollary75` 对所有预算函数给出 $R(k)\subseteq L\ \Longleftrightarrow\ L=NL$。该等价式没有决定 L 与 NL 是否相等。

§8.2 还涉及通常的双向只读输入头。[TwoWayEquivalence](VI/TwoWayEquivalence.lean) 的 `Textbook.equivalence` 与 `Textbook.corollary75` 把两种机器的 L、NL 和推论 7.5 对接。`Textbook.two_way`、`Textbook.plain_corollary75` 进一步证明双向头不读取预装长度位时，等价仍成立。机器的有限控制、工作轨、独立输入头及两向编译见[模型说明](VI/Sweep.md#twoway)。该等价只比较无预算语言。重读预算仍在随机访问模型下判断。

§8 记录原论文写作时的验证范围。此次入口复用存档中的原始证明，并补入文中标注尚未机械检查的数学结论。归属、历史记录和文献比较不充当证明前提。

[Threshold](VI/Threshold.lean) 将 §9 的 $\alpha_*$ 定义为饱和参数集合的下确界，给出 $0<1/B<1/(7M)\le\alpha_*\le1$，在下确界之前严格增长、之后等于 NL。阈值点的归属、一般对数预算问题、有效下标选择、确定性常数消除和全称与存在量词的分离仍按原文列为开放问题。
