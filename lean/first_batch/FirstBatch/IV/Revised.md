# 第四篇的版本与改动

[专题入口](../IV.md) · [博客文章](https://fishelket.com/work/a-logarithmic-invariance-principle-for-the-ulam-kac-adder/) · [12 月 29 日修订稿](../../../../papers/pdf/ulam-kac-2026-12-29.pdf) · [博客 PDF](https://fishelket.com/wp-content/uploads/2026/12/ulam-kac-2026-12-29.pdf) · [12 月 24 日原稿](../../../../papers/pdf/ulam-kac.pdf)

第四篇以 **2026 年 12 月 29 日作者修订稿** 为主要对照。保留仓库的 12 月 24 日版本，以便复核前后两种公式。两份 PDF 均为 39 页。

| 版本 | SHA-256 |
|---|---|
| 仓库 12 月 24 日 | `5e8553bdaf6693247c89d7a2fcd940a4ca02c1bfd6a6fa849ae014b6572b3547` |
| 博客 12 月 29 日 | `1039e3b51f0aff56a6a25bac6695eccc6735383edcfd7ab28767dbfd01c86619` |

在 [first_batch](../../) 下运行 `python verify.py --paper IV --revised-iv ../../papers/pdf/ulam-kac-2026-12-29.pdf` 可附加检查修订稿的字节指纹。省略该参数时仍编译并重放全部修订证明，只校验 12 月 24 日原稿的文件指纹。两种命令均不联网。指纹用于确定文本版本，论文到 Lean 的语义对应需结合下表和定理类型审阅。

## 主文修订

| 修订位置 | Lean 结果 |
|---|---|
| §2.3，引理 2.4、(2.9) | [RevisedCut](RevisedCut.lean) 的 `Revised.eq29` 允许不同标签具有相同端点、切点与端点重合，以及切点落在整个窗口的边界。选中跨切点的 $(x,y]$ 后，两侧可用的区间来自 $(s,x]$ 与 $(y,t]$。`emptyWindow` 给出零长度窗计数 1。 |
| §2.3 新例子 | 四个标签分别代表 $(0,1],(2,6],(3,4],(7,8]$。在 5 处切分，`Revised.Example.twelve` 得到 $4\cdot2+2\cdot2=12$。 |
| §2.5 | [WindowScale](WindowScale.lean) 的 `Process.expectedSize_eq` 给出整窗点数期望 $t^2/2$。`Process.window_scales` 证明点数期望、对数均值和对数标准差的不同尺度。在 [RevisedScale](RevisedScale.lean) 中，`counts` 比较离散的 $bn$ 个标签与泊松时刻 $t_{n+1}$ 的期望 $2b(n+1)$，`sd_scale` 给出对数标准差除以 $n^{1/4}$ 的极限 $\sqrt{2v\sqrt b}>0$，`time_change` 在 $[0,1]$ 上一致地得到 $\sqrt r$。 |
| §3.1 | [PPPWindow](PPPWindow.lean) 的 `Process.logZ_memLp` 对所有正实数阶均成立。[PPPProcess](PPPProcess.lean) 证明所构造的点过程满足 [Process](Process.lean) 的 `clear` 条件。每个预先给定的切点几乎必然没有端点命中，零测例外可随切点而变。 |
| §3.2 | [PPPCutRatio](PPPCutRatio.lean) 对实际有限点集验证 (3.6)–(3.8)。[PPPCutTiles](PPPCutTiles.lean) 对实际跨切点的区间应用 (3.9)。[泊松模型说明](PPP.md) 记录可测强度 $1\le\rho\le2$ 上的一致界。 |
| §4，(4.5)–(4.7) | [WindowSplits](WindowSplits.lean) 逐窗展开缺陷。[WindowTelescoping](WindowTelescoping.lean) 取 $j=\lfloor T^{1/3}\rfloor$，控制 $j-1$ 个缺陷的总和，并证明在 $\sqrt T$ 尺度下可忽略。 |
| §5.1 | [RevisedClock](RevisedClock.lean) 先用任意 $c>0$ 设 $t_i=c\sqrt i$、$\Delta_i=t_{i+1}-t_i$。[RevisedMeans](RevisedMeans.lean) 的 `discrete_mean` 与 `poisson_mean` 从两种概率律算出 $b/i$ 和 $\Delta_j\Delta_i$。若 $i\to\infty,\ j<i,\ j/i\to1$，`match_iff` 证明二者之比趋于 1 当且仅当 $c=2\sqrt b$。 |

仅适用于旧版的两个检查保留在源码中。原 (2.9) 取内侧两个窗，[Erratum](Erratum.lean) 中两个区间的实际计数为 4，旧式右侧为 3。原 §2.5 的点数线性增长说法与 `Process.no_linear_window_count` 矛盾。这两处在 12 月 29 日文本中均已修正。

## 两个版本共同的附录边界

- **A.3，式 (A.3)–(A.4)**　非负泛函的加点恒等式成立，允许两侧无穷。用有限实数协方差时，要求 $H$ 和 $H\Pi(A)$ 都可积。仅有 $H$ 可积并不足够。[IntegrabilityWindow](IntegrabilityWindow.lean) 的 `Poisson.Integrability.counterexample` 在原文齐次点过程上选择面积为 1 的三角窗，以其点数 $N$ 定义 $H=(-1)^N e\,N!/(N+1)^2$。$H$ 可积，$NH$ 的正负两部分积分却都无穷。正文中的对数计数满足所需可积性，详见 [PPP](PPP.md)。
- **A.4，式 (A.6) 后**　$w=1$ 时 $w^2+2w^{a+1}+w^{2a}=4$，故系数 3 不成立。[PPPAddProducts](PPPAddProducts.lean) 的 `coefficient_three_fails`、`coefficient_four` 和 `coefficient_four_uniform` 给出反例和系数 4 的估计。式 (A.5) 仍成立。
- **A.5，式 (A.7)**　[LayerCake](LayerCake.lean) 证明 $0<p<q$ 的积分公式和矩界。若把原文的 $p<q$ 延伸到所有实数，[TailOrder](TailOrder.lean) 给出的 $(0,1]$ 均匀变量有满足条件的上尾和发散的负一阶矩。零阶矩本身存在，但 (A.7) 的表达式不能直接代入 $p=0$。

以上限定均在证明中显式处理。正向与越界极限定理的参数范围保持不变。
