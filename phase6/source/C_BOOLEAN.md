# 独立档案 C　布尔语义只读一次非确定性分支程序

辅助记录 · Companion　[C · 布尔语义只读一次的覆盖下界](../units/C.md) · [版本与勘误 · Edition notes](../EDITION.md)

C1 版，2026-12-22。原始问题 A，有限定理 H，算法复杂性和更强重读结论 C，计算 F。证据字母与档案字母分开。未经人类同行评议，未认定首创。

**给非专业读者。** 一个程序可以猜答案，猜错的路线可以很长、反复读取甚至自相矛盾。只要真答案有一条能通过全部检查的路线就算接受。对某些布尔问题，哪怕每个真输入只要求有一条成功路线不回头读同一位，程序仍必须拥有指数多种状态。这个问题本身可以用很少的工作记忆计算，前提是允许回头读取。研究结果精确指出了这项读取限制的代价。程序是否可以用足够多次重读来避免这个代价，是一般空间下界还要解释的事情。

## 1　原问题与本地答案的对应

[Jukna，Boolean Function Complexity 第 464 页](https://web.vu.lt/mif/s.jukna/boolean/probl16-12.pdf#page=1) 在推论 16.11 与命题 16.13 之间提出 Research Problem 16.12，要求对弱只读一次的非确定性分支程序给出指数下界。[作者补记](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html) 明确所问为二值域，沿每条相容的源汇路径至多读每个变量一次，允许不相容路径任意，计结点。原题未要求使用匹配函数。相邻的命题给了精确匹配的低代价例子。

- 本地 [显式移位版定理 C](BOOLEAN_EXPLICIT.md) 对**每个充分大的总位数 N** 给出一个显式布尔全函数，指数常数可明确写成 $1/M>0$。有向图可含环、自由边、任意读取顺序。只要拒绝所有反例，节点数 $\le 2^{\lfloor N/M\rfloor}$ 的程序，对均匀正例，存在一条成功路线不重读数据子串 x 的概率至多 $2^{-\lfloor N/M\rfloor}$。系数、封口、填充位均是输入，可任意重读。书中程序若正确，每个正例至少有一条满足条件的路径，故须大于该状态数。把 N 个命名位置依给定次序标成 $1,\ldots,N$ 即到通常模型。
- 该族在 L 及对数空间一致 AC⁰[2]。模型身份与这项上界为纸证。比例常数极小，首个形式化长度约 $10^{149}$，不含任何小规模性能承诺。无需高效枚举全部正例来计算函数。
- [主稿](BOOLEAN_ONCE_PAPER.md) §1–5 为八段和私有证书计数，§6 为另一显式有限域函数。 [对抗复核](ONCE_REVIEW.md) 的三角矩版本给独立证法。移位版通过给每个二进制下标分配移位算子，补齐了从有限构造到显式长度换算的机械检查。两种构造均能容许小常数比例的数据位任意重读，纸证见各自末节。 [跨段](CROSSINGS.md) 及 [单调加强](MONOTONE_ONCE.md) 另属纸笔结果。没有证明允许任意重读的一般分离。

## 2　查新与反例

[CEMP，ICALP 2016，36:6–12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.36/LIPIcs.ICALP.2016.36.pdf#page=6) 的引理 3–7 给拼接与有限域多项式构造先例，适用于三元，§5 指出一个布尔瓶颈。[EMP，CCC 2018，15:4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol102-ccc2018/LIPIcs.CCC.2018.15/LIPIcs.CCC.2018.15.pdf#page=4) 与上述作者补记另列二值问题。 [Jukna–Razborov，1998，定义 10 与 16](https://citeseerx.ist.psu.edu/document?doi=1e3234f27e81dd855b9e723fa6bebaf2a3ae4017&repid=rep1&type=pdf#page=12) 涉及不同的越额回答量词或源起前缀条件，不能只凭 semantic 一词认同定理。[Jukna 多值码稿](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf#page=2) 的字母表与免费矩阵位也须区分。检索至 2026-12-22，按 weakly read-once、semantic 1-NBP、1-s.r.n.、Boolean nondeterministic branching program、Research Problem 16.12 和 unrestricted null path 等关键词，尚未确认同范围先例。作者补记可能未同步新工作。仍需查学位论文、预印本与近期会议集。

一个平衡切口不足以完成此题。 [多切口反例](CUT_CAPACITY.md) 说明只检查任意两个词的矛盾也受限。请重点审查多段的共同端点记录、私有证书判别、重数估计和密度递推。容易误读的地方是把全称真路径限制加在图论路径上，或者假设换段后仍属于事先选好的代表集合。本地只需换段后在某个输入上真实可执行，从而调用可靠性。

## 3　机械覆盖与重放

- [主定理](lean/Ports.lean) 为 Phase6B.Ports.all_lengths，主模型在 [Eight](lean/Eight.lean) 和 [Segments](lean/Segments.lean)，输入目标在 [Explicit](lean/Explicit.lean)。[编译依赖](audit/ports_dependencies.json) 的 named_theorem_coverage 和 local_transitive 分别给具名定理与全部本地常量，旧口径在 17 模块中检查 266 条具名定理，其中 230 条进入总定理。纳入带属性的定理后，当前总定理的具名闭包为 238 条，见[完整索引](../LEAN_INDEX.md)。含明确定义的全坐标、灵敏性、正例不空、插值、分割、概率换算和所有充分大输入长度。未机械化标准机到 L 的资源计算、英文术语对应、主稿有限域版、线性少数重读及树宽。只调用标准 Lean 逻辑，非依赖 Mathlib。
- 使用 Lean 4.19.0 和 Python 3.12，在仓库根目录运行 `python -I -B -X utf8 phase6/source/scripts/checklean.py lean Ports`。若可执行文件不在搜索路径，将 checklean.py 后的 lean 替换为完整路径。查看依赖可运行 `python -I -B -X utf8 phase6/tools/check_graph.py`。该命令回读记录，完整重编请用 `python -I -B -X utf8 phase6/check.py --lean lean`。
- 有限实验用同样的 Python 选项运行 [移位实验](scripts/audit_shift.py) 与 [八段实验](scripts/audit_once.py)，结果分别对应 [移位记录](audit/shift_results.json) 与 [八段记录](audit/once_results.json)。移位实验种子 202612221700，核对 44,370 组插值秩、30,992 个种子与点表组合和 400 次三种求值方法交叉验证。八段种子 6221500，具体范围见复核稿 §4。只以逐字节输入与逻辑结论为验证对象，有限成功没有提升纸笔证据等级。

## 4　审稿缺口

需要独立审读实际定义对应、两份纸证及其与 Lean 的对照，外部检索和首创性仍未封口。程序重读限制消失时，该显式函数能用多项式状态计算。任何从本档案直接外推一般 P 与 NL 分离的论证均有反例。
