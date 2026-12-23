# 独立审查提要 · Independent audit brief

[成果编号 · Claim IDs](REGISTRY.md) · [证明 · Proofs](PROOFS.md) · [模型 · Models](MACHINES.md) · [先例 · Sources](LITERATURE.md)

状态为项目内部核验。尚无独立人类审稿结论。下列问题对应已归档的论证，供外部审查者定位可能影响结论的错误。<br>
This is an internal audit record. Independent human review remains outstanding. The following checks locate where an error would affect a claim.

| 核对项 · Check | 最容易发生的错误和核查依据 · Risk and evidence |
|---|---|
| 7B-A1　优先权 · Attribution | 仅阅读 1998 年论文定义 16 会漏掉随后的 strong 放宽。应连读印刷页 236–237，并与定义 10 的超额回答博弈区分。未确认统一类有固定名称。<br>Read past Definition 16 on pp. 236–237 to the strong variant. Definition 10 uses a different game. No standard uniform name was established. [原文](https://web.vu.lt/mif/s.jukna/ftp/few.pdf#page=14) |
| 7B-M1　接受 · Acceptance | 先对所有输入要求机器语言等于目标，再对每个正例要求有一个预算内见证。超额路径若误收负例，程序整体错误。反复查询一个位置只贡献一。<br>Require exact recognition first. One cheap witness per positive suffices. Any false positive, even over budget, breaks soundness. Repeated use of one bit counts once. [定义](DEFINITIONS.md) |
| 7B-A2　移位 · Shift construction | 核查旧定理的全长参数、无重复正例表、仅数据只读一次与全坐标只读一次的包含方向。不得用有限域结论替代移位结论。本阶段短输入全拒。<br>Check length arithmetic, duplicate-free positives and the direction of the data-only relaxation. This uses the shift proof. Short inputs are rejected here. [原引理](../../phase6/source/lean/Ports.lean) |
| 7B-M2　缓存 · Caching | 固定记录图第一步验证真值。漏掉验证时，一条仅要求首位为一的边可被错误消成自由边。对每个记录使用同一正例表，不得更换分布。<br>A record verifies its bit first. Erasing a lone positive literal without checking it admits zero. The positive list must be shared by all records. [证明](TRANSFER.md) |
| 7B-M5　资源 · Resources | 轨迹不参与转移。越界读、静默步及循环要能反向还原。公式生成的操作序列不得充当免费存储。检查正规形、位数界和确定性分支数。<br>Traces cannot guide transitions. Audit silent steps, bounds, cycles, arithmetic sizes and deterministic choices. A generated schedule cannot supply free memory. [范围](FORMAL.md) |
| 7B-M3　缩放 · Scaling | 对模拟长度之外的地址不得意外读取物理位。检查向下取整、回填取整、短长度例外。缓存只消去固定加法常数。<br>Keep virtual and physical addresses separate. Check both rounding directions and short lengths. Caching removes only a fixed additive constant. [正文](RATES.md) |
| 7B-M4　编码 · Encoding | 复制投影通过多份物理地址改变预算。对不相同副本也必须定义语言。该非封闭反例不排除其他保地址归约。<br>Copies change physical addresses. Inconsistent copies must still have defined semantics. The counterexample concerns the stated projection. [正文](ORDER.md) |

## 出版准备边界 · Publication limits

- 可用于引用的是冻结提交、明确的定理编号和假设、复现环境以及先例修正。图与机器的对应、先例范围、论文级正确性须分别接受人类审查。<br>
  Cite a revision, exact statement, assumptions and verification environment. Machine correspondence, priority and mathematical correctness require separate human review.
- Phase 6 C 已有全长移位下界和线性数据重读讨论。Phase 7B 的归档应描述具体转移、统一化及边界。不能把所有旧材料再次计作发现，也不能用 AI 复核或编译成功替代同行评审。<br>
  Phase 6 C already contains the all-length shift bound and discusses linear data rereads. Specify which transfer and uniform results are used. AI checks and compilation provide no peer-review verdict.
- 这些结果涉及带额外重读限制的类和一类具体投影。在一般 L、NL、P 的比较中，反向包含判据是等价关系，给不出等式两侧的真值。<br>
  The separations concern restricted classes. The equivalence concerning reverse containment does not decide either side.

发现错误时请记录冻结提交、成果编号、原量词、最早失败步骤、反例和依赖范围。旧记录保留，改判需另留修订记录。<br>
An error report should identify the revision, claim, quantifiers, first failing step, counterexample and affected dependencies. Corrections should preserve the historical record.
