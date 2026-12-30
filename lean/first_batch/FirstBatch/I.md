# I　布尔语义只读一次非确定性分支程序的指数下界

[六篇总览](../README.md) · [编号索引](Index.md) · [论文原文](../../../papers/pdf/2612.38952v1.pdf) · [Lean 入口](I.lean) · [按位址和图模型展开的对照](IFlat.md)

入口 `FirstBatch.I` 直接引用存档的 [Phase 6 源码](../../../phase6/source/lean/) 和 [Phase 7B 源码](../../../research/phase7b/lean/)。它们和本目录一起从源码检查。下文的 `Flat` 与 `Freeze` 位于 `FirstBatch.I`，电路在 `FirstBatch.Circuits`。

## 定义、主定理和上界

| 位置 | 声明和内容 |
|---|---|
| §1、定义 1、2 | [Eight](../../../phase6/source/lean/Eight.lean) 的 `Graph`、`Walk`、`Reliable` 与 [Segments](../../../phase6/source/lean/Segments.lean) 的 `Reads` 允许免费边和环。[Mix](../../../phase6/source/lean/Mix.lean) 的 `Sensitive`、`RectFree` 分别表示正例之间不能只差一位和每个坐标二分都排除规定大小的直积。[FlatJukna](I/FlatJukna.lean) 处理全称弱只读一次与存在有效见证之间的关系。 |
| §2.1，式 (1)–(3) | [Upper](I/Upper.lean) 中 `f` 对短串直接检查偶校验，对长串使用移位多项式和全局校验。`exact_layout` 给出商余数和总长度。[FlatInput](I/FlatInput.lean) 验证普通二进制串上的运算。[Fiber](I/Fiber.lean) 的 `scales` 与 [Parameters](I/Parameters.lean) 的 `numerical` 用整数计算核对常数。 |
| 定理 3 | [FlatBounds](I/FlatBounds.lean) 的 `Flat.theorem3` 在所有 N ≥ 2M+1、所有可靠图和所有有限状态类型上给出正例基数非零、覆盖比例与结点数下界。`weakly_read_once_lower` 是对 §1 所述模型的直接推论。端口版本见 [Upper](I/Upper.lean) 的 `theorem3`。 |
| 命题 4 | [Upper](I/Upper.lean) 的 `proposition4` 和 `circuit_bounds` 对全部长度给出确定型程序、常深度多项式大小的带奇偶门电路族。[Circuits](I/Circuits.lean) 以有界扇入二元门、无界扇入合取和异或展开表达式，证明求值、深度及规模界。[Finite](I/Finite.lean) 证明有限长度例外可以编入固定程序。 |
| 命题 4 的一致性 | [Gates](I/Gates.lean) 的 `inspect_path`、`wire_at` 以 (深度, 路径编码) 寻址。基数为 N+2，路径长度有固定上界。[Generator](I/Generator.lean) 的 `direct_terms`、`proposition4_direct` 给出生成门类型、常量、地址、元数与子门连线的固定算术程序。寄存器的数值多项式有界。D 是与 N 无关的固定常数，构造未实际枚举天文数量的门。 |

[Physical](I/Physical.lean) 的 `proposition4_tables` 对接[第六篇的固定转移表模型](VI/SweepFirst.lean)。对全部长度，给出每个输入上都停机的确定型判定机，配置编码长度不超过 $c_A\log_2(n+2)$。另给出一台只知道长度的确定性机器，顺序输出整张电路的二进制描述。证明包括输出位数界、工作空间界和解码求值正确性。第一篇入口会自动导入所用的[编译、时钟与序列化证明](VI/Sweep.md)。

[Decimal](I/Decimal.lean) 的 `log_lengths` 证明十进对数在论文所示四位小数的舍入区间内。`log_block` 给出
$87.999999999999835 < \log_2 C < 87.999999999999837$。
原稿写的近似数 87.99999999999983 与真值相差不到 $10^{-14}$，若按所示位数四舍五入则末两位为 84。严格不等式 $\log_2 C < 88$ 成立。

## 有限插值和八段计数

| 位置 | 证明 |
|---|---|
| 引理 5 | [Shift](../../../phase6/source/lean/Shift.lean) 的 `act_comm`、`distinct_onto` 证明两个移位算子交换以及不同输入的差算子满射。 |
| 引理 6，式 (4) | 同文件的 `finite_interpolation` 给出有限支撑插值。[Fiber](I/Fiber.lean) 的 `interpolate_many`、`equal_fibers`、`lemma6` 对 D ≥ d、任意长为 d 的互异点列、每个输出及全零输出给出精确概率 $2^{-\ell d}$，包含 d = 0。[FlatCount](I/FlatCount.lean) 的 `equation4` 给出正例总数。 |
| 引理 7，式 (5) | [Windows](../../../phase6/source/lean/Windows.lean) 的 `grid_union`、`sense`、`free` 和 [Boolean](../../../phase6/source/lean/Boolean.lean) 的 `union_bound`、`rate_count`，由共同零点、所有坐标二分和两侧点列的并集界推出坏行概率。 |
| 引理 8、推论 9，式 (6)、(7) | [Triangle](../../../phase6/source/lean/Triangle.lean) 的 `private_tail` 和 [Frequency](../../../phase6/source/lean/Frequency.lean) 的 `small_count`。[Combinatorics](I/Combinatorics.lean) 的 `lemma8` 反向排列存档的类表，保证后面的证书排除前面的类。`binomial_volume` 把递推体积换成通常的二项式和，`corollary9` 使用论文中的严格不等式。 |
| 引理 10–12 | [Mix](../../../phase6/source/lean/Mix.lean) 中 `tag_unique`、`private_tag`、`small_values`、`half_images`、`halves_cap`，依次处理标签、私有证书、大标签投影及两个半支撑的重数。 |
| 引理 13、14，式 (8)、(9) | [Wring](../../../phase6/source/lean/Wring.lean) 的 `density_bound` 给出 513/512 增量递推。[Margin](../../../phase6/source/lean/Margin.lean) 的 `partition_count` 给出三支撑界，`lemma14` 还处理空坐标集。 |
| 引理 15，式 (10) | [Parameters](I/Parameters.lean) 中 `tail`、`parameters`、`strict_margins`、`eq10` 核对体积、整数参数和固定签名的计数。[Rates](../../../phase6/source/lean/Rates.lean)、[Signature](../../../phase6/source/lean/Signature.lean)、[Eight](../../../phase6/source/lean/Eight.lean)、[Segments](../../../phase6/source/lean/Segments.lean) 完成从八段表到七个中间顶点的求和。`lemma15` 对任意满足假设的谓词成立。 |
| §5 的条件化和长度换算 | [Explicit](../../../phase6/source/lean/Explicit.lean) 的 `restrict_sound`、`project`、`positive_count` 固定辅助位，投影见证并计算正例数。`Boolean.exponential`、[Ports](../../../phase6/source/lean/Ports.lean) 的 `all_lengths` 合并好坏两类并恢复普通长度。[FlatWalk](I/FlatWalk.lean) 证明投影准确保留数据坐标上的重读数。 |

[Private](I/Private.lean) 按原文的下标和集合重述三处结果。`lemma6_indexed` 对互异点列及逐点指定值证明插值和精确纤维概率。`lemma8_sets` 允许空类，证书条件本身保证类间不交。`corollary9_set` 只要求映射 $\varphi:X\to Y$ 在给定的子集 $X$ 上有定义，并用各纤维的基数定义大桶，包含 $X=Y=\varnothing$ 的情形。

## 注 16 与推论 17

二元熵的参数使用概率定义域 $0<\kappa\le 1$。[Entropy](I/Entropy.lean) 中 `H₂` 按位计量，`entropy_volume` 从生成函数证明二项式尾界，`entropy_records` 给出 $2^k V(m,k)\le2^{8u}$。原稿中记录的重读数是至少测试两次的**不同数据坐标数**。辅助坐标可任意重读。

1. [Freeze](I/Freeze.lean) 的 `sensitive`、`grid`、`sound`、`delete_frozen` 把自由坐标上的网格延拓回原空间，证明删去冻结测试后的可靠性和只读一次性质。[FreezePad](I/FreezePad.lean) 依字典顺序取补位，`free_size`、`lower_chunks` 证明剩余长度与段数，`all_records` 证明原文的记录预算。[FreezeCount](I/FreezeCount.lean) 逐条应用引理 15，合并同一冻结坐标集上所有取值。由于自由维数同步减少，幂次可以直接抵消。[FreezeFinal](I/FreezeFinal.lean) 的 `by_restriction` 得到 $2^{23u-6} X_\kappa\le Y$，`paper_threshold` 独立核对文中阈值 $7u\ge C+7$ 处两项误差之和的比较。
2. [Rereads](I/Rereads.lean) 对固定辅助位后的图使用每个重读坐标一个验证状态的缓存。这里使用第六篇附录 A 的通用转移，它只依赖图和计数引理。`aggregate` 是两条证明共用的条件化步骤。`finite_rereads` 得到 $2^{24u-13} X_\kappa\le Y$。

[FlatBounds](I/FlatBounds.lean) 中 `reread_display`、`Flat.corollary17` 给出原文两项之和的上界、覆盖比例 $2^{-16u}$ 以及全覆盖下的状态数结论。后一比例界从 u ≥ 2 即成立。第六篇 [Overlap](VI/Overlap.lean) 再把这一结果用于其附录 B。

§6 原有的核验表记录写作时的覆盖范围。上述入口补入了当时列为纯文字证明的命题 4 和推论 17。文献评价、外部审稿、优先权及作者说明不作为数学前提。
