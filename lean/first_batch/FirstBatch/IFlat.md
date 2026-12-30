# 第一篇 · 普通二进制输入与图模型

[原文](../../../papers/pdf/2612.38952v1.pdf) 的 §1、§2、公式 (4)、§5 与 §6。入口为 `FirstBatch.I.FlatBounds`，以下定理均在 `FirstBatch.I.Flat` 下。底层采用 `FirstBatch.I.Upper` 的 `FirstBatch.I.f`，使用原有 Phase 6 的有向图与 Phase 7B 的坐标双射。所有输入都是普通的 `Fin N → Bool`，状态数写作 `Nat.card Q`，只要求 `Q` 有限。

## 定义与准确计数

原文规定四部分的大小，未指定物理次序。这里沿用归档验证器的零起始编号。位 0 为校验位，1 至 m 为数据位，接着是 p 个填充位，最后顺次放 D 行系数，每行 ℓ + Dm 位。M、u、m、ℓ 分别对应 `step`、`units N`、`width (units N)`、`4 * units N`。

| 源文件 | 结论 |
|---|---|
| [FlatInput](I/FlatInput.lean) | `positions`、`binary`、`binary_iff`、`target_iff` 给出地址、整词双射和判定等价。 `exhaustive` 与 `flat_parity` 覆盖全部位。 `shift_eq`、`expansion`、`polynomial` 证明移位及 Horner 递推恰好实现原文公式 (2)、(3)。 `specification` 和 `sensitive_all` 对所有 N 成立，包含 0。 |
| [FlatCount](I/FlatCount.lean) | `Y` 为正例子类型的基数。 `equation4` 给出公式 (4) 的整式形式。 `Y_large` 给出 N ≥ 2M + 1 时的精确值 2^(N−1−4u)。 `Y_short` 给出更短长度的精确值 2^(N−1)，自然数截断减法使空串对应 1。 `Y_pos` 对所有 N 成立。 |
| [FlatWalk](I/FlatWalk.lean) | `rereads` 按真实位址统计位于 1 至 m 且至少测试两次的坐标基数。 `hits_number`、`rereads_number` 与 `rereads_decode` 证明逐位次数和重读数与端口投影一致。 `reliable_relabel`、`budget_relabel`、`once_relabel` 双向传递可靠性和存在一条符合相应条件的接受游走。 `X_eq_select`、`Xk_eq_select` 把普通串的精确基数转成归档列表长度。 |

## 图模型与下界

[FlatJukna](I/FlatJukna.lean) 采用论文 §1 对弱只读一次的表述。`Labelled` 首先在图上生成文字序列，允许自由边。`consistent_iff` 证明没有相反文字当且仅当某个输入满足整个序列。 `labelled_iff` 和 `masked_iff` 分别与测试轨迹和掩码游走互译。 `weaklyReadOnce_iff` 对每一条一致的接受路径量化。 `noRepeat_of_weaklyReadOnce` 提取所需见证。 `exact_tests` 证明可靠且满足弱只读一次的图上每条一致的接受路径都恰好测试所有 N 位一次。这些证明允许环，因而也覆盖无环图。这里验证的是本篇给出的定义及其逻辑蕴含，未对外部教材版本做文本考证。

[FlatBounds](I/FlatBounds.lean) 的 `theorem3` 给出 X/Y ≤ 2^(−16u) 以及覆盖所有正例时 S > 2^(4u) 和 S > 2^⌊N/M⌋。 `weakly_read_once_lower` 将全称路径条件直接接到普通二进制图的结点数下界。 `corollary17` 使用实数条件“重读数据坐标数 ≤ κm”，`fraction_iff` 证明与向下取整等价。 `reread_display` 与 `reread_exponential` 同时覆盖任意整数预算 k ≤ κm。参数 κ 显式限制在二元熵的概率定义域 0 < κ ≤ 1。借用 [Rereads](I/Rereads.lean) 与 [Entropy](I/Entropy.lean) 的缓存证明，两条比例界和状态下界在 u ≥ 2 已成立，包含原文较大的阈值。

上述五个文件通过 Lean 4.19.0 检查。对五个模块中全部定理声明递归收集依赖，仅出现 `propext`、`Quot.sound` 与 `Classical.choice`。
