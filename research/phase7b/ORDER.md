# 顺序、复制投影及与 L 的准确关系

证据 C 和 H，依赖固定程序的单探针正规形与有界可达表。这一部分给出与本阶段不同读序模型的实质比较，未假定 L 与 NL 不同。

## 1　任意顺序只读一次严格强于递增见证

记 $\mathcal O$ 为每个正例至少有一个严格递增接受查询串的统一语言类，负例仍要求没有任何接受计算。单向扫描的 1-NL 包含于 $\mathcal O$，因为可把反复停留在一格的读取合并到保存该位的内部步骤。即使没有预告长度的传统单向机更弱，也不影响这项包含。$\mathcal O$ 的其他路径可以逆行，未主张它等于 1-NL。

取 $m=\lfloor n/2\rfloor$，语言 E 要求第 $i$ 位和第 $m+i$ 位相等，$0\le i<m$，奇数长度最后一位任意。确定性地依次读取
$$
 0,m,1,m+1,\ldots,m-1,2m-1
$$
并累积比较结果，使用对数空间且没有重读。故 $E\in\mathrm L\cap\mathcal R_0$。

对长度 $2m$ 的任一可靠图，假定在每个正例 $uu$ 上都能找到一条成功游走可切成只访问前半及只访问后半的两段，段内读序不作要求，连重复读取也允许。每个 u 选一个切点状态 $p_u$。若 $p_u=p_v$，可在输入 $uv$ 上连接前者左段和后者右段，全部文字仍为真。可靠性强制 $u=v$，所以至少有 $2^m$ 个状态。切点可落在自由边之间，允许空段。严格递增轨迹必有此切口。配置数为多项式加一的图无法对所有 m 达到这个规模。由此
$$
 \text{1-NL}\subseteq\mathcal O\subsetneq\mathcal R_0.
$$
[Halves](lean/Halves.lean) 证明 E 的机器上界，[OrderedCut](lean/OrderedCut.lean) 证明切口下界，[Ordered](lean/Ordered.lean) 得出后一项严格分离。前一项与文献机器的比较是纸证。

## 2　固定的物理复制可以消除约束

对固定 $d\ge0$，令
$$
 D_d(x)=(x00)^{(n+2)^{d+2}},\quad n=|x|,\qquad |D_d(x)|=(n+2)^{d+3}.
$$
括号上的幂表示串的重复。第 j 个输出位若 $j\bmod(n+2)<n$ 则取该原坐标，否则为零。每个输出位都是单个输入位或常量。它是一个统一、长度规则、可用对数空间生成的投影，允许多次使用同一变量。

**表示定理。** 任意 $F\in\mathrm{NL}$ 都有一个固定 d 及 $G\in\mathcal O$ 满足 $F(x)=G(D_d(x))$。

取 F 的单探针程序，其边界状态容量 $R=(n+2)^{d+2}$。若接受则有一条少于 R 轮的计算。可在边界配置上删环，也可以使用 [Copies.accepts_short](lean/Copies.lean) 中的逆向可达表。构造 G 如下。

1. 对任意长度 M，猜 n 并验证 $M=(n+2)^{d+3}$。无解则拒绝。n 若存在便唯一，该步不请求输入。
2. 保存 n、旧状态 q、轮次 i。每次只模拟旧程序的一步，在第 i 块的相应位置取位。无有效读取的步骤也推进到下一块。越界请求回答零，不能落入下一块。若 $i\ge R$ 仍非终态，拒绝。无效控制字或选择也拒绝。
3. 任意接受计算的真实请求都严格递增，因为相邻使用的块不会重叠。此性质也覆盖**不一致的副本**。G 的定义就是这台机在所有输入上的普通接受语言，不检验块是否相等。仅对 $D_d(x)$，每一步使用的确为 x 上的相应位，故旧机的短接受计算可重放，任何新接受计算也可还原。没有承诺输入。

[CopyCode](lean/CopyCode.lean) 给出定长算术控制字，[CopyWalk](lean/CopyWalk.lean) 和 [OrderedCopy](lean/OrderedCopy.lean) 核验计时、双向执行和顺序，[CopyProjection.representation](lean/CopyProjection.lean) 得到语言等式。

**结果。** 一旦 $F\in\mathrm{NL}\setminus\mathcal R(k)$，$\mathcal R(k)$ 就不在这些复制投影的逆像下封闭，因为 G 已属于只读一次子类。特别地，对 $k(n)\le\lfloor n/B\rfloor$ 最终成立的所有预算，有同一个移位语言可作为反例。[failure_of_closure](lean/CopyProjection.lean) 直接验证此项。这是对一类保预算推理的反例，不排除其他满足地址条件的归约。

## 3　能否反向排除 L

对于每个预算 k，
$$
 \mathcal R(k)\subseteq\mathrm L\quad\Longleftrightarrow\quad
 \mathrm L=\mathrm{NL}.
$$
因为 $\mathcal O\subseteq\mathcal R_0\subseteq\mathcal R(k)\subseteq\mathrm{NL}$，如果 $\mathcal R(k)\subseteq\mathrm L$，表示定理给出每个 NL 语言都能由确定性的 G 和上述复制投影决定。确定性机器请求第 j 位时，在对数空间内求出它落在哪个原坐标，再请求该位，原始地址允许重复访问。于是 $F\in\mathrm L$。反方向由包含关系直接得到。[PullL.inverse_L 与 limited_vs_L](lean/PullL.lean) 已对这一个具体投影构造并验证确定性模拟，不把通常的归约封闭性作为未证明前提。

因此已知小预算档与 L 之间的关系只有一侧无条件严格失败。另一侧即使对只读一次类，证明失败也会推出 $\mathrm L\ne\mathrm{NL}$，证明成立则会推出 $\mathrm L=\mathrm{NL}$。当前没有证明其中任一项。

在教科书复杂度类中，取一个已知 NL 完全问题作 F，上一节给出的 G 已经在普通对数空间多对一归约下 NL 完全。用到的外部事实是 [Trevisan 讲义 §3 的 STCONN 完备性](https://theory.stanford.edu/~trevisan/cs172-04/notenl.pdf#page=3)。这并不要求假设所有 NL 程序都有只读一次的原输入接受路径。
