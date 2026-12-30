# IV　标准布朗运动的构造

[原稿](../../../../papers/pdf/ulam-kac.pdf) 的式 (1.4) 和 §4 使用标准布朗运动作为极限过程。[Wiener.lean](Wiener.lean) 在 Lean 中构造了一个这样的过程，满足 [Brownian.lean](Brownian.lean) 的全部 `StandardBrownian` 条件。整个构造使用 mathlib 的可数乘积测度、一维高斯分布和特征函数唯一性。

## 结论

导入 `FirstBatch.IV.Wiener` 并打开 `FirstBatch.IV` 后可直接使用以下对象。

| 声明 | 含义 |
|---|---|
| `Wiener.Sample` | 样本空间，坐标以自然数对编号 |
| `Wiener.law`、`Wiener.law_prob` | 独立标准高斯的可数乘积及概率测度实例 |
| `Wiener.path` | 取值于 `Trajectory` 的过程 |
| `Wiener.standard` | `StandardBrownian Wiener.law Wiener.path 1` |
| `brownian_exists` | 存在一个概率空间及其上的标准布朗运动 |

每条路径都从零出发，每个实数时刻的坐标函数都可测。区间 $[0,1]$ 上的路径几乎处处连续，任意 $0\le s\le t\le1$ 的增量具有均值为零、方差为 $t-s$ 的正态分布。任意有限族互不重叠的时间区间对应的增量具有联合独立性。端点可以重合。

## 证明路线

1. [WienerChar](WienerChar.lean) 用点积对应的特征函数检验有限维分布。独立性通过证明向量的分布等于各坐标边缘分布的乘积得到。
2. [WienerNoise](WienerNoise.lean) 在一个共同的可数乘积空间上，把每个有限支撑实向量解释为高斯坐标的线性组合。由有限坐标投影定律计算特征函数。协方差由系数向量的点积给出。
3. [WienerRefine](WienerRefine.lean) 逐层二分时间区间。父增量为 $X$ 时，两个子增量分别为 $X/2\pm 2^{-n/2}Z/2$，其中 $Z$ 是新坐标。两个子增量逐点相加得到父增量。每层各增量的系数向量两两正交，平方长度为 $2^{-n}$。
4. [WienerGrid](WienerGrid.lean) 取已完成网格区间的增量之和，证明向下取整后的时间趋于原时刻。[WienerBound](WienerBound.lean) 用高斯四阶矩控制每层最大跳跃的尾概率。对层求和后使用第一 Borel–Cantelli 引理，得到几乎处处从某层起所有跳跃都不超过 $(9/10)^n$。
5. [WienerPath](WienerPath.lean) 用逐点上极限定义全空间上的可测坐标。在上述概率为一的事件上，后续各层的误差按几何级数求和，给出一致收敛。同层内距离小于一个网格宽度的两点至多相差一个跳跃。两种误差一起趋于零，从而推出极限路径连续。
6. [WienerCovariance](WienerCovariance.lean) 计算同层增量的方差，并证明不相交区间对应的增量协方差为零。[Wiener](Wiener.lean) 对模长为一的复指数应用控制收敛定理，把有限层的高斯定律和独立性传递到任意实数端点。

其中 `Wiener.standard` 直接给出构造结果，`brownian_exists` 将其封装为存在命题。两者均无布朗运动存在性或中心极限定理前提。
