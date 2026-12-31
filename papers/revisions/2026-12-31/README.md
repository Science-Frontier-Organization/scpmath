# 第一批论文小修 · Papers I–VI · 2026-12-31

[逐项对照表 · Results and Lean declarations](PROOFS.md) · [形式化说明 · Formalization](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/lean/first_batch/README.md) · [此前公开稿 · Archived versions](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/papers/README.md#first)

在 PDF 中点击定理、引理、命题或推论的编号，可直接打开对应的 Lean 源码行。六篇共 117 页，77 项结论的编号和起始页与各自底本一致。第四篇沿用 2026 年 12 月 29 日修订稿。

Click the number of a theorem, lemma, proposition or corollary in a PDF to open its Lean declaration. Across 117 pages, all 77 results retain their numbers and starting pages. Paper IV follows the revision of 29 December 2026.

| 论文 · Paper | 题名 · Title | 页数 · Pages | 结论 · Results | 修订稿 · Revision | 底本 · Previous |
|---|---|---:|---:|---|---|
| I | 布尔语义只读一次非确定性分支程序的指数下界<br>An Explicit Exponential Lower Bound for Boolean Semantic Read-Once Nondeterministic Branching Programs | 14 | [14](PROOFS.md#i) | [PDF](paper-I.pdf) · [TeX](paper-I.tex) | [PDF](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/papers/pdf/2612.38952v1.pdf) |
| II | 部分正则接口的有理幂空间谱<br>Rational Powers in Partial Regular Relations | 7 | [5](PROOFS.md#ii) | [PDF](paper-II.pdf) · [TeX](paper-II.tex) | [PDF](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/papers/pdf/rational-powers-in-partial-regular-relations.pdf) |
| III | 二元传导链与超立方体支配数<br>Binary Mediation Chains and Hypercube Domination | 10 | [7](PROOFS.md#iii) | [PDF](paper-III.pdf) · [TeX](paper-III.tex) | [PDF](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/papers/pdf/binary-mediation-chains-and-hypercube-domination.pdf) |
| IV | Ulam–Kac 加法过程的对数不变原理<br>A Logarithmic Invariance Principle for the Ulam–Kac Adder | 39 | [17](PROOFS.md#iv) | [PDF](paper-IV.pdf) · [TeX](paper-IV.tex) | [PDF](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/papers/pdf/ulam-kac-2026-12-29.pdf) |
| V | 观测成本未知且与结果相关时的极小极大均值估计<br>Minimax Mean Estimation under Unknown and Informative Observation Costs | 21 | [12](PROOFS.md#v) | [PDF](paper-V.pdf) · [TeX](paper-V.tex) | [PDF](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/papers/pdf/minimax-mean-estimation.pdf) |
| VI | 非确定性对数空间中重读预算的严格常数因子层次<br>Strict Constant-Factor Hierarchies for Reread Budgets in Nondeterministic Logspace | 26 | [22](PROOFS.md#vi) | [PDF](paper-VI.pdf) · [TeX](paper-VI.tex) | [PDF](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/papers/pdf/2612.42041v1.pdf) |

## 修订说明 · Changes

- **I**　补引 [Abhinav Reddy Pothula 署期 2026 年 12 月 15 日的工作](https://github.com/abhinavrdy4/semantic-readonce-nbp-lower-bound/tree/e3fa65990f98b188499cf9ff82b5f898f859a976)，并致谢 Stasys Jukna 教授。两项工作都研究布尔语义只读一次下界。正文比较了 Pothula 的有限域抛物线与熵论证和本文的移位插值与八段计数，明确不主张优先权。推论 17 写明重读坐标数的取整约定。<br>
  Paper I credits Abhinav Reddy Pothula and thanks Stasys Jukna. It compares Pothula’s finite-field parabola and entropy argument with the shift interpolation and eight-segment count used here, without claiming priority. Corollary 17 specifies the integer reread allowance.
- **II、III**　补充形式化范围，分别说明固定机器与逐长度最优值的关系，以及同一最小支配集如何实现两种路径代价的最优值。<br>
  Papers II and III explain how the formal statements capture the fixed machine and lengthwise optima, and how one minimum dominating set attains both path costs.
- **IV**　说明正向过程和首次越界过程各自的极限定律，校正附录 A 的可积性条件、估计常数和矩阶范围。<br>
  Paper IV separates the forward and first-passage limits and corrects the integrability assumptions, an estimate and the moment range in Appendix A.
- **V**　区分固定等待上限下的单位权重与随机等待方案中的逆概率权重，补充几何重试的已知信息和端点约定。<br>
  Paper V distinguishes unit weights under a fixed waiting limit from inverse-probability weights under randomized waiting. It clarifies the information and endpoint conventions for geometric retries.
- **VI**　更新下界的相关工作和形式化范围，区分确定性层次结论与尚未解决的确定性常数开销消除问题。<br>
  Paper VI updates the history of the lower bound and the scope of the formalization. It separates the deterministic hierarchy from the open problem of eliminating constant overhead for deterministic machines.

## 版本与编译 · Version and compilation

本次沿用 [Lean 4.19.0 形式化记录](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/lean/first_batch/README.md#verify)，核对论文陈述与已有声明的对应关系。链接固定在提交 `6f9c2f05a169`。原公开稿、Lean 源码与复验入口均保留。本次未重新运行完整的内核复验。

This revision matches the manuscripts to the existing Lean 4.19.0 development at `6f9c2f05a169`. It relies on the recorded checks. The archived PDFs, Lean files and replay procedure remain unchanged. No new full kernel replay was performed.

每份 TeX 文件均可独立编译。以第一篇为例，连续运行两次以下命令。<br>
Each TeX source is self-contained. For Paper I, run the following command twice.

```sh
pdflatex -no-shell-escape -halt-on-error paper-I.tex
```
