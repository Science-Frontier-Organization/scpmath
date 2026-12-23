# 独立档案 D　Ulam–Kac 随机递推的对数极限

辅助记录 · Companion　[D · 随机历史加法的对数极限](../units/D.md) · [版本与勘误 · Edition notes](../EDITION.md)

D1 版，2026-12-22。原始问题与先例 A，本地论文、审查和首次通过推论 C，有限实验 F。没有概率论 Lean 覆盖，未认定首创，未经人类同行评议。

**给非专业读者。** 从 1 开始，每一步把当前数与随机挑出的一个历史数相加。做很多遍后，少数极大的结果会把平均值拉高。我们的证明给出更常见结果的增长速度，说明取对数后，扣掉增长趋势再按适当比例缩放，会出现钟形分布。普通样本往往远低于原始数值的平均值。它还给出第一次超过一个很大门槛大概要走多少步，以及这一步数如何波动。

## 1　原题及版本差异

[Bonner，Journal of Applied Probability，2026，DOI 10.1017/jpr.2026.10136，PDF 第 1–3 页](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7966B8510069EBDCC2A55A22AC10C3E9/S0021900226101363a.pdf/on_the_moments_of_the_ulamkac_adder.pdf#page=2)，式 (1.1) 取 $X_0=1$，$X_{n+1}=X_n+X_{U(n)}$，各 $U(n)$ 相互独立，在 $\{0,\ldots,n\}$ 等概率。期刊版 Conjecture 1.2 要求有两个正数 $\mu,\sigma$ 使
$$
  (\ln X_n-\mu\sqrt n)/(\sigma n^{1/4})\Rightarrow\mathcal N(0,1).
$$
[较早的 arXiv v2，2023-03-30，PDF 第 2 页式 (1.6)](https://arxiv.org/pdf/2303.03606v2#page=2) 把相同左侧的目标写作 $\mathcal N(\mu,\sigma^2)$。两者字面不同，不能笼统称为同一个版本。本稿给出期刊所问结论。若坚持预印本字面形式，则由本稿的正漂移与中心极限，它对正 $\mu$ 不成立，见 [版本核对](CHAIN_REVIEW.md) §1。

## 2　定理和证明位置

[完整论文](CHAINS.md) Theorem 1 取固定整数 $b\ge1$，每步除前一项外，再独立抽 b 个历史项相加，允许抽到同一项。存在同一对绝对常数 $0<\lambda<1$、$0<v<\infty$，令 $\mu_b=2\lambda\sqrt b$、$\sigma_b^2=2v\sqrt b$。把下标改为 $\lfloor nt\rfloor$、中心改为 $\mu_b\sqrt{nt}$、分母改为 $\sigma_b n^{1/4}$，极限过程为标准布朗运动 $B(\sqrt t)$。取 $b=t=1$ 即为原题。另有对数强大数律、对数方差渐近和标准化对数的任意固定正阶绝对矩收敛。

纸证 §2 把历史指针转换为可共存的不交区间。§3 对齐次泊松点过程证明切割误差所有固定阶矩有界，由此得到均值、方差、中心矩的尺度；通过增添短点和改变强度证明两个常数的严格界。§4 以独立窗口作中心极限并证明紧性。§5 在平方根时间格子里耦合全体前缀，特别处理共端点次序和长区间。§6 做时间变换、矩与强律的回传。[复核和首次越界](CHAIN_REVIEW.md) 逐条核验依赖并证明 $L_n=\ln X_n$ 第一次超过 y 的时刻以 $(y/\mu_b)^2$ 为主项，波动尺度为 $2\sigma_b\mu_b^{-5/2}y^{3/2}$，有相应的函数极限。该推论回应期刊第 19 页的一条开放方向，未涵盖命中某一确定整数的概率。

## 3　既有工作、边界和审稿重点

[Ben-Naim 和 Krapivsky，2002，第 2 页 Eq. (6) 与 Fig. 2](https://arxiv.org/pdf/cond-mat/0208072#page=2) 有数值观察。Bonner 的 Conjecture 1.1 和 Theorem 1.1 讨论原数列的正整数矩指数，不同于对数的高斯极限。早期 Kac 一、二阶矩与 Clifford–Stirzaker 的其他泊松化过程见 Bonner 期刊版页 1、2、20。不能将泊松化思想、原数列矩指数或数值高斯猜想当成新发现。已查 Ulam–Kac adder、history-dependent random sequence、random Fibonacci、first passage、log-normal、central limit 等英文组合，尚未检得相同函数极限的早期原文。仍需独立复查学位论文、预印本与异名同一性。

[Wallner 2026，Theorem 3.1 和 §8.1 第一项](https://link.springer.com/article/10.1007/s00026-026-00816-y) 的均匀 k 叉链有 $b=k-1$。展开叶数为 $X_n$、内部点数为 $(X_n-1)/b$。严格 $\lambda<1$ 加上已知均值公式说明均值不是典型量级。不得由对数的中心极限推断原变量在指数加权下的各阶矩。两项都从历史随机挑选、改为不均匀抽样、令 b 随 n 增长或直接抽取无限制压缩树时，原证明均不自动适用。无限制树见独立档案 E。

独立审查优先复算均方切割误差、方差严格正性与倾斜期望的换序、同一泊松点的两个端点、颜色分割后的独立性以及同时对所有前缀成立的误差。常数尚无封闭形式。未声称对数正态的局部概率近似或大偏差公式。

## 4　复现

从仓库根目录运行以下命令。标准库 Python 3.12 即可。

~~~text
python -I -B -X utf8 phase6/source/scripts/audit_chains.py
python -I -B -X utf8 phase6/source/scripts/audit_coupling.py
~~~

[首轮结果](audit/chains_results.json) 穷举 1,024 个区间族、5,120 次切割、重复区间及多组离散历史；模拟种子 202612221233 加 b。[耦合实验](audit/coupling_results.json) 种子 202612221734，核对 324 对样本的 11,124 个前缀。首次测试预期会出现泊松删减，实际为零。复算证明每一个不同格矩形的目标质量严格较大，因而只需补点，见复核稿 §4。保留该失败缘由。有限实验没有给渐近证明升级。
