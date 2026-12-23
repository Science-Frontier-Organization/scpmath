# E　均匀压缩树的解压规模

**Uniform compacted trees and decompression**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F / G

## 研究问题 · Question

先等概率选一个压缩后有指定大小的结构，再把每一次引用都展开。通常，展开规模的对数与压缩点数的立方根同阶。若按所有可行编号等概率抽取，就会让有多种编号的结构出现得过多。枚举已能在三个点时看到这种偏差。

## 待核命题 · Claim for review

固定有序元数 $k\ge2$。在有 $n$ 个内部点的松弛或压缩有根同构类上均匀取样。除概率 $\exp(-\Omega_k(n^{1/3}))$ 的例外，展开叶数的对数与寄存器阶均为 $\Theta_k(n^{1/3})$，高度为 $\Theta_k(n^{2/3})$。每个固定正阶叶数矩的对数为 $n^{1/3}$ 阶，固定正整数矩另有三次算术递推。

For fixed ordered arity $k\ge2$, under the uniform relaxed or compacted rooted isomorphism class with $n$ internal vertices, log expanded leaf count and register order are $\Theta_k(n^{1/3})$ and height is $\Theta_k(n^{2/3})$ outside probability $\exp(-\Omega_k(n^{1/3}))$. Each fixed positive leaf moment has log of order $n^{1/3}$. Fixed integer moments have a cubic arithmetic recurrence.

## 证明与材料 · Proofs and supporting text

- [Size, register order and height of uniformly random compacted trees](../source/DECOMPRESSION.md)
- [Exact moments of the leaf profile of an expanded ordered DAG](../papers/E_MOMENTS.md)

### 补充材料 · Companion notes

- [独立档案 E　均匀无限制压缩树的解压规模](../source/E_TREES.md)
- [极小生成关系的均匀分布、抽样与常数](../source/UNIFORM.md)
- [有共享的证明树在压缩前后的精确矩](../source/MOMENTS.md)

## 反驳入口与适用边界 · Where to challenge the proof

从后序生成重建测度。按拓扑编号均匀抽取在二叉三内部点时已会偏置。检查条件化代价、共享指针计数和递推中扣除禁用子元组的位置。未给精确首项或完整极限律。

Derive the distribution from postorder, checking that the normalization penalty is paid once. In the upper bound expose only disjoint proper suffixes, charge a shared pointer once, and recompute the final conditioning probability. In the recurrence locate the unique place where forbidden child tuples must be subtracted.

Topological numberings bias the measure, already at binary size three. Uniform large trees subsequently compressed and uniformly generated chains also have different laws. Leading constants and a limit law in the unrestricted model are not supplied.

## 形式化范围 · Formal scope

纸证与有限计数。无 Lean 证明。

No Lean proof. Exact enumeration, dynamics and the independent topology comparison test the recurrence and small cases only.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit E
~~~

- [decompression](../source/scripts/audit_decompression.py) · [结果 · Reference](../source/audit/decompression_results.json)
- [moments](../source/scripts/audit_moments.py) · [结果 · Reference](../source/audit/moments_results.json)
- [topology](../source/scripts/audit_topology.py) · [结果 · Reference](../source/audit/topology_results.json)
- [uniform](../source/scripts/audit_uniform.py) · [结果 · Reference](../source/audit/uniform_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Wallner §8.1, third item](https://link.springer.com/article/10.1007/s00026-026-00816-y) concerns unrestricted compacted trees. [Elvey Price, Fang and Wallner](https://arxiv.org/pdf/1908.11181v3#page=4) give prior counting and definitions. The new claim under review concerns growth orders of expansion.
