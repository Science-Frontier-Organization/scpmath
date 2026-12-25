# OpenAI 数学库逐项核对

直接取自 [openai/math 固定提交](https://github.com/openai/math/commit/25d68c071b4859f800ddbe07a3d51f37830104d2)。提交为 `25d68c071b4859f800ddbe07a3d51f37830104d2`，提交时间 2026-12-20 01:19:35 UTC。本轮 02:25 UTC 取得目录，04:23、06:55 UTC 再查提交记录仍为该版本。[README](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/README.md)说明稿件核验进度不一，部分可能有问题。下文凡述结果，均指这些手稿的**主张和适用前提**，不作确认或反驳其全部证明的公告。

**取证。** 首次对全库递归列树有截断，未据此计数。改用根树及完整的 `preprints` 子树，与同一提交的 [CONTENTS.md](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md) 相交。子树 16,309 个条目。目录实际 756 个 PDF 入口、381 个不同系列编号。覆盖全部目录的行号、系列、大小与对象定位见 [catalogue.json](../../data/catalogue.json)。用目录行号作为稳定局部键。正文重点组 44 份 PDF 均按原字节长度及 Git 对象标识核验。只读取得公开资料，未向仓库或外部检索服务提交未发表稿件、聊天或项目文本。

**阅读层次。** 八篇指定稿逐项对照主结果与证明入口。F122 另读三篇。其余作定向核对，特别偏远的项目只核验定理范围。这里没有把 756 篇全部正文读完，也没有以库中某个 Lean 目录存在推断整篇论证通过。定向选择器见 [catalogue.py](../../src/catalogue.py)，逐项表可读 [papers.json](../../data/papers.json)。下文 44 项标题均指向固定版 PDF，目录行号是另一条独立定位。C 表示仅方法有邻近性或研究对象需另建归约。B 的子类推论只在列明的假设及手稿结论成立时有效。

**总判断。** 本轮没有在这些正文中找到直接推出 R2–R5、R7–R9、C1、D、F3、J、K 或 L 的同一定理。R6 与条件版的主要来源仍是传统自动机理论。尤其不能把双向机器的“指数状态数”取对数就当作本项目的“线性历史位数”。两个参数和可执行动作都换了。

## 优先审查的自动机、有限幺半群与学习

### F129 · [An exponential state lower bound for two-way nondeterministic complementation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/An-exponential-state-lower-bound-for-two-way-nondeterministic-complementation-September-25-2026/paper.pdf)

[目录 L3118](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3118) · 指定重点，定理与证明支点 · pp.1,4–5,9,11–12,15–16，Thm 1.1、2.1，Prop 2.3、3.3、4.3，Lem 4.1

字母是 H 上任意二元关系。路径图的四个方向关系按相邻折返闭包乘起来。识别关系积为空要求子幺半群满射到全部关系，并反转包含序。用最小幂等角提升置换，以 64×64 对的逐项添加和嵌套链损失放大，给补语言的 2NFA 状态下界 2^{⌊(n−4)/127⌋}/2−1。

C（C1 的角和上下文技术）。一般修订输出没有反序满射，也不要求 2NFA 求补。参数 n 在该文是原机状态数，不能作历史长度。把最小幂等角当作检验证书时的候选。若要对商做提升，先证明乘法满射及相关幂等元有原像。不能假定每个操作都能在原合法域提升。

### F129 · [An exponential two-way deterministic state lower bound for one-way liveness](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/An-exponential-two-way-deterministic-state-lower-bound-for-one-way-liveness-September-25-2026/main.pdf)

[目录 L3127](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3127) · 指定重点，定理与证明支点 · pp.2,5–8,12–14,18–19，Thm 1.1、3.1、4.1，Cor 3.2，Lem 2.2–2.4、5.2

OWLₕ 是关系乘积非空。单向非确定机可用 h+3 状态，双向确定机要满足 4(s+2)²≥2^{⌊(h−2)/31⌋}。将确定机同汇点配置树的巡游编码为配对图。两侧单点关系可挑乘积中的任一项，所以配对图子幺半群有全关系商。最小秩角允许置换提升，32 个共轭构成 256 次关系增加的秩损失放大。

C（上下文与局部单子）。对本题没有相同下界。一般合法标记不是任意左右单点关系，固定机可只有一个输出位。独立使用 Lem 5.2 的思路前先检查端点是否合法。全关系字母表上读矩阵第 (i,j) 项的演示见文后。对 C1，环境可区分必须与同时合法一起证明。

### F134 · [Finite Monoid Computations and a Uniform Generalized Star-Height Bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finite-Monoid-Computations-and-a-Uniform-Generalized-Star-Height-Bound-September-25-2026/Finite-Monoid-Computations-and-a-Uniform-Generalized-Star-Height-Bound-September-25-2026.pdf)

[目录 L3243](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3243) · 指定重点，定理与证明支点 · pp.1,5–6,16,27–30,40，Thm 1.1，Lem 2.2–2.3、4.5–4.6、6.2–6.4，Prop 7.1、8.2

广义星高上界 13。对前缀码上的确定更新，把可切分首段与跳过段分开。首段切分须在给定域上既可靠又覆盖要求的输入。两次外切分和五个对齐阶段控制标记、错位与读尾。

C（有限幺半群分段）。星号嵌套高度不限制表达式长度、历史答案类数或消息位数。用其首段可靠性问题审查 R9 的拼接。只有局部可切而不能排除跨段假切时，先把合法性机放进直积，不直接重复单次见证。

### F134 · [Generalized Star Height at Most Four](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Generalized-Star-Height-at-Most-Four-September-25-2026/Generalized-Star-Height-at-Most-Four-September-25-2026.pdf)

[目录 L3252](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3252) · 指定重点，定理与证明支点 · pp.1,4–5,17,21–22,25–29,31–32，Thm 1.1，Lem 2.1–2.3、5.4–5.5，Prop 4.5、6.5

声称广义星高至多 4。在二元域上比较同一仿射复合在 v 与 0 的输出消去偏置。计数平移差而非各位配对，限制内部歧义，分三次切开并对退回的子域恢复原乘积。

C。线性部分恢复需要同一复合、可取两个起点。限幅及隐藏合法域一般不满足。做成迁移试验。仿射复合差分能完整恢复乘积的线性部分，换到限幅后偏移影响截断位置，该结论可失败。

### F134 · [Generalized Star Height at Most Three](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Generalized-Star-Height-at-Most-Three-September-25-2026/article.pdf)

[目录 L3261](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3261) · 指定重点，定理与证明支点 · pp.2,6–9,21–23,25,27–29,32–35，Thm 1.1，Lem 2.1–2.4、6.2–6.3、8.3，Prop 7.1、8.2、9.1、10.2

声称广义星高至多 3。有限域齐次提升、共享段尾和全模板稀疏性使第二次切分不再有跳过类，前缀有限、尾部用周期模板编译。正文明确不保证长度或运行时间。

C。即使此处的星高上界完全正确，也不蕴含 R6、C1、D 或 J 的位数上下界。读出只在真实域上成立。C1 的稀疏标记是每个冲突的查询证书，文中的模板稀疏是错误槽对的数目，不能互换。

### F140 · [Memory and precision in noiseless Gaussian regression](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf)

[目录 L3366](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3366) · 指定重点，定理与证明支点 · pp.2–3,7–8,11,17–19,34–35，Def 1.1，Thm 1.2、3.1，Prop 5.3、B.6–7

单位球上的未知方向，每轮新高斯行及精确内积，有限状态、预定轮数。每个固定 A，M≤A d² 位达到角误差 ε≤.1、均匀先验成功率至少 2/3，要求 T≥c_A d log(1/ε)。从环境球质量上界控制投影密度，以有限步成功界逆推。

C（量词与参数）。A 必须固定，观察有实数精度且逐轮在线，目标是角误差。不能套给有权查看整词的编码器。明确区分角误差、逐问题错误、整表失败、实数状态和实现精度。最坏承诺可推出先验平均，通过一个先验下界可以否决最坏保证。

### F140 · [Posterior replicas and conditional information in Gaussian regression](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf)

[目录 L3375](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3375) · 指定重点，定理与证明支点 · pp.3–4,14–16,22,26–29,39，Thm 1.1–1.2、3.3、5.1，Cor 3.4，Prop 6.1、8.1

给有界密度球面先验，W 来自矩阵 A 及精确 AS，另一矩阵 B 独立。对 t 与维数同阶的后验副本，共有数据下条件独立抽样，比较加侧投影前后的总相关，条件信息的主项为 H(W)/t，另有维数与密度项。用当前状态作条件逐块迭代。

C。副本离开原数据后一般相关，分母 t 的增益需高斯几何。这里的侧信息可与同一历史完全确定，且样本政策会改变可见性，不能凭副本数除消息位数。改成有限纤维的副本冲突率，对应条件 Gini 不纯度，给出零错误识别和贝叶斯错误的独立检查。见下文。

### F140 · [Localization costs and information growth for exact Gaussian observations](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf)

[目录 L3384](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3384) · 定向抽核 · pp.10,21,35–37，Thm 3.2、7.1，Prop 4.4、6.4

球面信号的局部坐标与嵌套二进网格，在每个分块增补分析用分区，约束扩展记录的信息量和定位深度。

C。球面连续先验与本题有限全词、无误差目标不同。若证明额外告知分区，须在后续熵账上计费。L3 的分类码即单独计费。

### F140 · [Projection moments, positive cap domination, and Riesz estimates on the sphere](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf)

[目录 L3393](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3393) · 定向抽核 · pp.7,11–14，Thm 2.4、3.3，Prop 3.7

球面先验下次二次位内存的精度代价。用正交投影矩控制各半径上球质量在一次有限路由后的增长。

C。几何球和离散不可辨类并非同类对象。保留先验、有限消息和误差事件三个量词。

### F140 · [Replacing Gaussian observations in memory-constrained inference](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf)

[目录 L3402](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3402) · 定向抽核 · pp.9,14,25,45–46，Prop 2.4、6.1，Thm 4.1、8.4

控制已见高斯行与新抽行替换前后的条件信息差，逐行替换需为结束状态带来的选择偏差记账。

C。实际登记的分支可能完全无支持，不能把独立行估计直接搬到选择性回应。先检查本次资料是否参与决定了其被看见的条件。

### F140 · [Subsphere methods for memory-sample lower bounds in noiseless Gaussian regression](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Subsphere-methods-for-memory-sample-lower-bounds-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf)

[目录 L3411](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3411) · 定向抽核 · pp.2,16,20，Thm 1.2、6.1，Prop 7.1

对球面目标与新高斯行，用半径加权分块和仿射后缀，给次二次内存时带显式常数的 d log(1/ε) 数量级下界。

C。真实标签、角准确度、维数渐近均与本题不同。可借逆向传播误差界的形式，具体几何引理不适用。

## 轨迹重建

### F122 · [Uniform quasipolynomial-time trace reconstruction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Uniform-quasipolynomial-time-trace-reconstruction-October-5-2026/uniform-trace-reconstruction.pdf)

[目录 L2995](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L2995) · 近邻，定理与关键步骤 · pp.1–2,5–6,9–12，Thm 1.1、2.2，Prop 3.1，Lem 3.2–3.5

固定二元输入，经已知有理留存率的独立删除信道取得多份子序列。用错误前缀与正矩泛函的分离、多尺度平衡傅里叶乘积选择可行扩展。固定留存时样本和位运算准多项式，整体成功率至少 2/3。

C。这里既不提供独立完整子序列，也未要求统一有界时间的计算机。不同于一次允许位置的重置读出。检验坏前缀先须证明能在给定观测下分离。下文对 P/Q 的全子序列与末值观测分开算。

### F122 · [A latest-anchor induction with spectrally compact masks for worst-case trace reconstruction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-latest-anchor-induction-with-spectrally-compact-masks-for-worst-case-trace-reconstruction-October-5-2026/paper.pdf)

[目录 L3004](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3004) · 近邻，定理与关键步骤 · pp.2–3,6,11,14，Thm 1 与掩码、复插值步骤

独立删除，保留符号读出准确。用最晚锚点安排带权相位比较、控制频率支撑，对固定留存 p 给出指数中约 p⁻¹(log n)³(1+log log n)⁶ 的样本上界；该文不主张相同计算复杂度。

C。旧决定选择曝光时，缺失与符号和策略可相关，且可能有零支持。启示是要单列锚点可见性与相对次序，不能把观察数、算法运行时间与摘要位数合为一个成本。

### F122 · [Quantitative lower bounds for trace reconstruction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf)

[目录 L3013](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3013) · 近邻，定理与关键步骤 · pp.1–3,7–10,13,17，Thm 1.1–1.2，Lem 3.2–3.3、4.2–4.3

针对固定删除率和固定正成功率主张最坏样本数 n^{Ω(log log n)}。从相邻重复次数的共同质量出发，多尺度掩藏位置差，使某些不同词的一份轨迹分布的总变差超多项式变小。

C。非零但很小的差距不同于 R7 的精确不可区分。样本下界没有直接换算为额外档案位。先查可识别性，再查区分要的精度、次数和噪声。有限 n 下无删除事件仍有正质量。

## 图、灵敏度、信息和查询

### F106 · [Hardness of finding large independent sets in three-colorable graphs](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Hardness-of-finding-large-independent-sets-in-three-colorable-graphs-September-24-2026/Hardness-of-finding-large-independent-sets-in-three-colorable-graphs-September-24-2026.pdf)

[目录 L2645](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L2645) · 定向抽核 · pp.1,4，Thm 1.1、2.1

显式 3-CNF 经完全完备的 Label Cover 等步骤，区分三可染与独立集密度小于任意预定 δ<1/3 的显式图。

C。输出规模相对显式公式多项式。没有直接给同步自动机描述或长度编码的复杂性。通过顶点名和边列表编成前缀树可转给显式实例。G2 的指数规模隐图还要局部可检验构造。

### F119 · [Sharp binary-information contraction on the discrete cube](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026/main.pdf)

[目录 L2938](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L2938) · 定向抽核 · pp.1–2,4，Thm 1.1、1.3

均匀立方体、独立坐标噪声。由熵产生率的微分比较积分出软输出通道的尖锐收缩曲线，单坐标达等号。

C。受限二元对称信道，和共用 p 的限幅终态、历史依赖合法性均不同。比较独立随机噪声与依赖状态的缺失时须先列出真正的转移核。

### F119 · [Hellinger contraction with arbitrary Boolean output bias](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026/main.pdf)

[目录 L2947](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L2947) · 定向抽核 · pp.1,4–5，Thm 1.1、3.1，Lem 3.2

均匀立方体上的布尔函数可按坐标排序保持均值并压低相应的噪声后 Hellinger 泛函，进而讨论任意输出偏置。

C。没有在成对历史的自适应选点下给 TV 或额外位数。L2 直接用亲和系数的乘法，无需借用这里的极值猜想。

### F126 · [Exponential PSD rank of positively shifted matching matrices](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/shifted-matching-psd.pdf)

[目录 L3070](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3070) · 定向抽核 · pp.1–2,7,9，Thm 1.1、4.1

固定 0<ρ<1 时正平移匹配矩阵的半正定秩指数下界，端点 1 有小分解。证明工具包括矩阵平方的 Fourier 平滑。

C。半正定分解的大小和经典单向固定消息数没有在本题建立等价。提醒必须把参数端点分开，例如 L1 在 p=1 完全合并。

### F127 · [Average sensitivity of polynomial threshold functions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026/main.pdf)

[目录 L3086](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3086) · 定向抽核 · pp.1,6,10，Thm 1，Lem 3，Cor 4

均匀立方上 d 次实多项式的符号函数平均敏感度 ≤8d√n。由加权分级算子和反对易子比较立方体边。

C。未证明给定门限的整个历史函数有固定低次数，且平均敏感度与回答表空间不同。把一点翻转的平均响应与预设异号双改的最坏读出分开。

### F132 · [A superquadratic separation between sensitivity and block sensitivity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-superquadratic-separation-between-sensitivity-and-block-sensitivity-September-25-2026/paper.pdf)

[目录 L3184](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3184) · 定向抽核 · pp.2–5,7，Thm 1.1，Lem 2.1–2.3，Prop 3.1

总布尔函数中可使 bs(f)/s(f)² 任意大。分层谓词、锦标赛与阻断坐标分开追踪正负输入的灵敏度。

C。块敏感度对同一输入寻找许多不交的致变块，未要求对应不同历史的公共读位键。用同一奇偶函数的高敏感低摘要、坐标查询族的低敏感高摘要作反向检查。

### F133 · [Parity lifts and bounded-treewidth witnesses for Weisfeiler–Leman equivalence](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Parity-lifts-and-bounded-treewidth-witnesses-for-Weisfeiler-Leman-equivalence-September-25-2026/paper.pdf)

[目录 L3200](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3200) · 定向抽核 · pp.2,4–6，Thm 1.2–1.3，Lem 2.2–2.3

固定维数与更新约定，把选择系统转成两个图，成功选择对应细化直方图区分。以同态计数约束见证树宽；时间结论还用 ETH。

C。固定维数近似同构与历史冲突图最少着色没有给定归约。区分图直方图和具体顶点的可辨。ETH 后果不能当无条件。

### F133 · [The complexity of identifying a graph by Weisfeiler–Leman refinement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-complexity-of-identifying-a-graph-by-Weisfeiler-Leman-refinement-September-25-2026/paper.pdf)

[目录 L3209](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3209) · 定向抽核 · pp.2,4–5，Thm 1.1，Lem 2.1–2.2

给出邻接矩阵和维数，识别一张图能否被 WL 唯一确定的 EXPTIME 完全性。用带 k+1 对位置的双射博弈对应联合细化。

C。这里是对所有候选图的量词，本题问是否存在一个摘要。核查把两词比较变为识别全类时增加的量词。

### F133 · [Unconditional time lower bounds for Weisfeiler–Leman equivalence](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Unconditional-time-lower-bounds-for-Weisfeiler-Leman-equivalence-September-25-2026/paper.pdf)

[目录 L3218](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3218) · 定向抽核 · pp.1–2,5，Thm 1.1，Lem 2.3

固定充分大 k 的 WL 等价确定时间下界。联合或分立更新对应不同数目的成对棋位。

C。依赖机器时间模型与图规模。未推出摘要位数下界。保留表示成本和协议中每一步可用的比较范围。

### F133 · [Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026/paper.pdf)

[目录 L3227](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3227) · 定向抽核 · pp.2,5–6，Thm 1.1，Lem 2.2、2.4，Prop 2.3

给定两个图和 k 判等，含最大度 3 情形，声称 EXPTIME 完全。先以图阶截断维数，再连到双射游戏。

C。受限图类的难度需单独证明，没有自动转移到同步图三染色。区分固定接口、机器也在输入和精简长度编码的复杂性。

### F139 · [Subpolynomial query complexity for well-conditioned log-concave sampling](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/article.pdf)

[目录 L3350](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3350) · 定向抽核 · pp.1–2,5–7，Thm 1.1、2.1，Lem 2.3

良态对数凹采样在一阶预言机模型的查询数介于对数与任意给定正幂上界，正文不限制位复杂度。

C。输入、响应精度及抽样目标不匹配。明确调用次数不等于收到的信息位。

### F157 · [A counterexample to Hadwiger's conjecture](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf)

[目录 L3750](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3750) · 定向抽核 · pp.3,7，Thm 1.1，Cor 1.2，Lem 2.2

构造独立数至多 2 而连通匹配很小的图，利用无三角的缺边关系，再用独立集大小约束普通与分数色数。

C。无自动统一表示保证。单个有限图可编码，不等于有固定接口给出整族。|V|/α≤χ_f 的计数在本题可直接用，无须接受其关于 Hadwiger 猜想的结论。

### F157 · [A counterexample to the Colin de Verdière chromatic conjecture](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-counterexample-to-the-Colin-de-Verdiere-chromatic-conjecture-September-23-2026/paper.pdf)

[目录 L3759](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3759) · 定向抽核 · pp.4–6，Thm 1.1–1.2，Cor 1.3

通过特定符号模式及单负特征值矩阵的秩限制，构造分数着色数也超过相关谱不变量加一的图。

C。谱参数为此类图提供障碍，不给最小消息位的一般等式。不要用单个谱参数替代 χ。

### F157 · [A linear list-coloring bound in terms of the Hadwiger number](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-linear-list-coloring-bound-in-terms-of-the-Hadwiger-number-September-23-2026/paper.pdf)

[目录 L3768](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3768) · 定向抽核 · pp.1,4，Thm 1.1、2.1–2.3，Cor 1.2

声称所有有限简单图的列表色数至多为常数倍 Hadwiger 数。正文分别列出分数界、连接性提取和终端分组。

B（若接受手稿，仅限附加有界团次式数假设时的上界）。未给自动图一般分类。以同一颜色表得 M≤⌈log₂(C h(G))⌉。该参数在二分图也可大，不给反向。此条件推论未作本文任何证明前提。

### F158 · [The Euclidean plane is not five-colorable](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/paper.pdf)

[目录 L3784](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L3784) · 定向抽核 · p.2，Thm 1.1、1.3–1.4 与 Def 1.2

从任意单位距离着色转到允许零测违例的弱可测着色，再用几何接口排除五色。

C。连续无限图、测度例外和单位距离均非保长同步历史接口。全局无错和几乎处处成功不能混用，未调用其平面主张。

### F184 · [Correspondence coloring graphs with a forbidden clique](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Correspondence-Coloring-Graphs-with-a-Forbidden-Clique-October-5-2026/correspondence-coloring-forbidden-clique.pdf)

[目录 L4277](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L4277) · 定向抽核 · pp.2,6,9–10，Thm 1.1，Lem 2.1–2.3

固定 r≥4、Kᵣ 禁止且最大度 Δ 足够大时，给对应着色 Oᵣ(Δ/log Δ) 上界。局部权重调整与稀疏乘子控制交叉项。

B（若接受手稿，仅对符合图假设的子类）。普通着色是对应着色的特例。此时档案位上界 log₂Δ−log₂log Δ+Oᵣ(1)。一般历史图可含指数团，不凭接口断定无团。

### F184 · [A logarithmic independence bound for clique-free graphs](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-Logarithmic-Independence-Bound-for-Clique-Free-Graphs-September-25-2026/paper.pdf)

[目录 L4286](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L4286) · 定向抽核 · pp.2,5–6，Thm 1.1，Lem 2.1–2.3

固定禁团大小 r≥4、平均度 d≥2，给独立集 Ωᵣ(n log d/d)，从权重极值约束边的局部总权。

B（若接受手稿，仅限相应假设下单个大消息类的存在）。一个独立集可以同码。要全部覆盖还须对剩余图迭代或另用着色界，不能把一次存在直接写成完整编码。

### F283 · [Polynomial-Time Unitary Synthesis from a Boolean Oracle](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Polynomial-Time-Unitary-Synthesis-from-a-Boolean-Oracle-October-5-2026/paper.pdf)

[目录 L7084](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L7084) · 定向抽核 · pp.2,6–8，Thm 1.1，Lem 3.1、3.3，Prop 3.2

用依赖目标酉算子的布尔预言机及统一量子电路进行合成，利用小范数块和降维。

C。免费外部函数选择可藏入输入，本题不能把目标专用表当作固定公共算法。审查非一致码本与随每个历史变化的义务。

### F284 · [A Nearly Quartic Separation Between Randomized and Quantum Query Complexity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-Nearly-Quartic-Separation-Between-Randomized-and-Quantum-Query-Complexity-October-5-2026/quartic-query-separation.pdf)

[目录 L7100](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L7100) · 定向抽核 · pp.1,4,8–11，Thm 1.1，Prop 3.2–3.3，Lem 4.1

总布尔函数的随机和量子查询近四次分离。对独立实例逐个限制查询时，用决策树叶处的乘积结构控制同时成功率。

C。每实例查询上限与整条历史的共享 b 位不同，相关历史、共同约束和逐问容错不得照搬直接积。J 下界固定消息后用独立变量块。若某个叶还看见额外跨块状态，须先重证独立性或直接按叶计数。

## 代数复杂度与边缘排查

### F379 · [Paths, trees and grids separate Valiant’s hierarchy](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf)

[目录 L9186](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L9186) · 指定重点，定理与证明支点 · pp.2,6–8,10,12,16–17，Thm 1.1、3.1、4.1、5.1、6.1、7.1

以图边共享取值构造状态和多项式，分别用路径、二叉树、网格分离代数公式、代数分支程序、电路和 VNP。比较张量在不同位置分割的欧氏价格，按槽位抽取系数。Thm 7.1 还将相应算术模型的多项式规模与图参数有界联系起来。

C（切割思路）。该文的代数分支程序和本题按位通信、DFA 或图着色是不同资源。未用其重大分离断言作为任何前提。先说明跨切口传递的对象和允许局部运算。E4 只须位数与秩，J 只须同触区间。不能以图长得像路径或树直接引用代数下界。

### F379 · [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)

[目录 L9177](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L9177) · 定向抽核 · pp.2–3,9，Thm 1.1–1.2，Lem 2.1–2.2

为张量指标的 Hilbert 空间放置定义相容价格，考察局部运算、共享标签与谱比较。

C。没有将可能历史与局部张量运算对应。图的几何布置不是档案信息量，另列跨切口可见量。

### F379 · [Circuit lower bounds for Hamiltonian cycle and the permanent](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf)

[目录 L9195](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L9195) · 定向抽核 · pp.1,7，Thm 1.1，Lem 2.1

在给定域特征下对哈密顿回路与相应积和式多项式主张分次边界电路规模下界。后者排除特征 2。

C。算术运算模型、退化极限与布尔输出摘要不同。E4 用二元域，不能忽略定理中的域特征例外。

### F379 · [The logarithmic exponent of finite Fourier transforms](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf)

[目录 L9204](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L9204) · 定向抽核 · pp.1–2,6,8，Thm 1.1–1.2、2.1–2.2

满足可逆性与单位根条件的有限交换群 Fourier 变换直和的算术复杂度，含矩形价格约束。

C。这里并不计算该变换。核查把多份实验并列时，是分开计费还是共享计算。

### F379 · [The logarithmic exponent of integer multiplication on tapes](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf)

[目录 L9213](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L9213) · 定向抽核 · pp.1,6–7，Thm 1.1–1.2、2.1

多带机整数乘法的算法和另以变量数弱 ETH 为条件的时间下界。

C。与固定消息长度、自动关系和查证次数无直接归约。算法上界与带额外假设的下界分开记录。

### F379 · [The matrix multiplication exponent is nine fourths](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf)

[目录 L9222](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L9222) · 定向抽核 · pp.1–2,7，Thm 1.1、2.1–2.2

声称方阵乘法指数为 9/4。先导论证把更低指数转为网络张量幂压缩，另计外部位。

C。外部张量腿与本题的编码者旁信息不可等同。不使用该指数。转移矩阵连乘只是本题的一种求值实现。

### F379 · [An exponential bound for sunflowers](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf)

[目录 L9231](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L9231) · 定向抽核 · pp.1,6–7，Thm 1.1、2.2，Prop 2.1

向日葵自由族的指数规模主张，比较多组独立与共享标签，并为每条局部规则提供兼容测试和成本。

C。C1 的空白隔段来自有限幺半群树，未假设向日葵自由族。若尝试用局部约束代替全域兼容，须证明测试合起来足以强制目标。

### F238 · [From partial permutation information to Fourier bounds](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/From-partial-permutation-information-to-Fourier-bounds-September-26-2026/main.pdf)

[目录 L5872](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L5872) · 边缘，核对定理适用范围 · pp.1–2，Thm 1.1

前提是有限群上非负测度的若干陪集质量界，结论控制 Fourier 矩阵。

C（边缘排查）。本题没有群作用下的该测度前提。不使用。

### F238 · [Conditional information under deterministic coordinate sweeps](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Conditional-information-under-deterministic-coordinate-sweeps-September-26-2026/main.pdf)

[目录 L5881](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L5881) · 边缘，核对定理适用范围 · p.4，Thm 1.1

从确定初始排列出发，估计预先指定的不同标签列表在随机过程后的像分布。

C（边缘排查）。固定标签集合与看完数据再指定查询是不同量词。只作范围核查。

### F238 · [Conditional permutations in a revealed switching environment](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Conditional-permutations-in-a-revealed-switching-environment-September-26-2026/paper.pdf)

[目录 L5890](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L5890) · 边缘，核对定理适用范围 · pp.1–2，Thm 1.1

随机排列演化在另给环境信息后的条件分布。

C（边缘排查）。该环境信息与本题可写档案的条件不符。不采用其混合结论。

### F238 · [Compatibility entropy and the spectrum of a Thorp sweep](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Compatibility-entropy-and-the-spectrum-of-a-Thorp-sweep-September-26-2026/paper.pdf)

[目录 L5926](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#L5926) · 边缘，核对定理适用范围 · p.4，Thm 1.1–1.2

关于随机排列中行列相容的加权期望，以及相应算子矩。

C（边缘排查）。此处相容没有零错误消息的共同合法性定义。只作范围核查。


## 实际采用的方法与反向检查

以下均为本轮自写的有限测试和论证。见 [transfer.py](../../src/transfer.py) 与 [机器表](../../data/transfer.json)。分类标签 C 只表示存在可检验的技术联系。

### 左右挑选并不免费

给定关系乘积 R，令 eᵢ={(i,i)}。eᵢReⱼ 非空恰当且仅当 R(i,j)=1。于是**有权选任意一对**端点执行业务测试时，可由非空判定恢复整个关系。两点上取每一对原关系与每个端点组合，验证 16²×4=1,024 项。若只允许 i=j，则 16 个矩阵只有 4 种答案。C1 确保同一个前后文、相同的公开条件和共同合法的标记。缺了这些，商中的区分器未必能落到可执行历史上。与 F129 使用相似的首尾挑选技巧，未使用其指数常数。

### 正则表达式短层级与回答表大小可以脱钩

在历史与标记的同步字母表上，取所有不带标记的词组成 N。它等于“含某个带标记字母”的补。全集本身是空集的补。于是 N、恰一个标记的合法域 N·(带标记字母)·N，以及真值语言 N·(带标记的 1)·N 都能用并、补与连接写出，广义星高为 0。第 i 位唯一标记就能读出第 i 位，长度 n 仍需 n 位。改成所有合法标记只读恒值便需零位。两者的星高完全相同。这直接阻断了用 F134 的表达复杂度结果推出历史位数的路线。

再看 F134 的仿射技巧。两张仿射变换复合成 T(x)=Ax+c，在二元域上 T(x)+T(0)=Ax。枚举二维二元域上两张变换与全部输入共 16,384 项。换成 [0,16] 上同一线性部分的限幅平移，输入 15 与 0 的输出差，在偏移 0、3 时分别为 15、13。想从端点看出复合的变化还须知道哪些位置触界。[02](../01-04-history/02_profile.md) 保存的有效高度正为处理这件事。

### 有限后验副本的替代量

给定已有观察 a，对同一条件分布独立抽两个世界，令目标答案分布为 (pᵢ)。答案分歧率 D(a)=1−Σpᵢ²。最优单猜误差 e(a)=1−max pᵢ。由 (max pᵢ)²≤Σpᵢ²≤max pᵢ 得 D/2≤e≤D。平均以后仍成立。先验赋每个合法世界正质量时，平均 D 为零当且仅当目标在每个观察纤维内恒定。去掉满支撑条件只能推出几乎处处。对部分查询须再条件于共同合法，或直接对图边加权。D 本身就是条件 Gini 不纯度，这个不等式不需要高斯回归定理，也不继承 F140 的副本数分母。

在[五人离线回放](12_core.md)的 32 种同权潜在回应上，用可见记录 z 分组。表中报的是对 z 平均的 D。这个例子可见部分确定、其余位独立均匀，两个目标下恰有 e=D。

| 额外开放 | 恢复整段 | 只答第五人 |
|---|---:|---:|
| 无 | 31/32 | 1/2 |
| 只开放第 1 人 | 23/32 | 13/32 |
| 只开放第 5 人 | 15/16 | 0 |
| 全部 | 0 | 0 |

由此能做一个可证伪的设计选择。在这套回放与先验下，整段恢复优先从头开，指定末位的零误差目标优先直接开末位。换先验、改准入逻辑、换目标都须重算。表内数值不代表真实人群。

### 灵敏度和答案函数的冲突方向不同

八位上所有查询都求全局奇偶性，每问灵敏度 8，只有两张答表。每问只读指定单点，灵敏度 1，却有 256 张答表。程序逐词逐位核对。由此也能看出 F132 等用一项布尔函数的局部变化约束决策树时，需要另证这些查询能同时区分多少条历史。F379 度量给定图族多项式的算术计算资源。固定协议前后切开可用通信下界，但没有给出它的代数归约所需多项式族或投影。本轮没有把它的层级分离移作证据。

### 删除后公开什么

若公开完整保留子序列，不同等长词的分布 TV 至少 pⁿ。取事件“看到长度 n 的第一条词”，在两词下概率分别是 pⁿ 与零。若只看最后分数，此事件常常不可测。F122 的输入并不包含本题的精确末值分布。把这一步重新作为识别问题，才有 [L1–L3](../15-19-recovery/17_erasure.md) 的逆算、后缀收缩与整条概率曲线覆盖。迁移的是独立删除实验的设计及“小差异限制检验”的思路。本文既不依赖三篇手稿的新上界，也没有改进它们研究的标准轨迹重建问题。
