# Proof dependencies and independent reading paths

[首页 · Home](README.md) · [中文导读与目录 · Index](INDEX.md)

箭头表示推导方向或建议审查顺序。对照论文与证明前提需分别核查。

Arrows in the explanations below describe implications or the order of a check. A reading link is sometimes a comparison, not a premise. In particular, comparing one lower bound with another does not permit importing the other's hypotheses. The [formal boundary](FORMAL.md) covers only the precise types checked by Lean.

## The six priority questions

| Unit | Sufficient proof path | Check independently |
|---|---|---|
| [A](units/A.md) | Single-valued total tables and GKM compatible arrivals → fixed matrices and private binary trees → local pebbling with discounted names → first need on a trial suffix → reconstruction with a fixed mask → assembly and integer scale | Check every outgoing edge before testing its answer. A failed trial matters. The [assembly](papers/A_ASSEMBLY.md) closes the graph parameters. The external black-marking upper bound and the two-sign relational simulation are separate |
| [B](units/B.md) | Fixed expansion data → interval in an actual successful walk → recorded endpoints and forced predecessor values → Boolean gadgets → restriction from full tables → trimming, proper graph and budget | Confirm soundness and thriftiness on the relevant input in each splice. Separate the ordinary one-bit solution **on the promise** from the restricted lower bound and the full-table theorem. The [layer upper bound](source/LAYER_UPPER.md) tests sharpness only |
| [C](units/C.md) | Sensitivity → complete data coverage → eight pieces, private supports and multiplicity → forbidden rectangle from a feasible hybrid → shift interpolation, seed counts and all-length conversion | The [shift version](source/BOOLEAN_EXPLICIT.md) has the formal integer statement. The field construction, small fraction of rereads and uniform resource translations have distinct paper arguments. No assumption that selected paths remain selected under a splice |
| [D](units/D.md) | Historical indices with replacement → square-root grid and Poisson intervals → decay, stationary approximation and nonzero variance → process limit → prefix coupling back to discrete time | Establish marginals and error uniformly in time. Inversion also requires overshoot and tail estimates. Check the [version and first-passage note](source/CHAIN_REVIEW.md) before comparing with Bonner. Integer moments alone are insufficient |
| [E](units/E.md) | Ordered postorder encoding → weighted skeleton → low points and pointer hits → disjoint suffixes and merged marks → conditioning on no duplicates | Condition once. Recompute the three-vertex bias. [Moment recursion](papers/E_MOMENTS.md) is a separate finite algorithm. The extreme uniform laws in O need an additional counting and transfer argument. No dependence on D's chain limit |
| [F](units/F.md) | External sunflower input → single-error coupling and ordinary-graph version → gain and loss per coordinate → total output count → equality collisions and refinement of the error bound | Check simultaneous agreement under the positive law and the one-sided negative guarantee separately. The four-vertex exception tests the threshold. No use of the local negative-query theorem for Odd as a premise |

The [source comparison](LITERATURE_AUDIT.md) records which question is being compared, its version and its model. For A and B especially, a checked lower bound can survive even if a reviewer rejects the proposed identification with a prior question.

## Generation, monotonicity and addresses

| Unit | Dependencies or direct proof | Where an attempted generalization breaks |
|---|---|---|
| [G](units/G.md) | Three independent restrictions and producer/activation bookkeeping, using the local price ingredients from A | Syntactic arrivals may be inconsistent. The late-certificate example depends on independent choices of its free cells |
| [H](units/H.md) | Interval exchange on stacks, a coloring bound, actual input hybrids and an ambiguity cap for single-walk cost. [Restored exchange test](history/1256/audit/intervals_results.json) | Trial unions, final-domain names and wrong gate addresses are different payments. The cap must hold on the tested hybrids |
| [I](units/I.md) | Stack cuts + bounded length + multiplicative weights, normalized inside each input before averaging | One honest success can have negligible mass. Cutting simple paths in a cyclic graph can create repeated vertices |
| [X](units/X.md) | Binary-field degree witness and one-bit XOR → odd cover inequality → agreement search and coordinated path/cut bounds | Ordinary overlapping covers lack the parity identity. The merged-rank chain is an independent negative control |
| [J](units/J.md) | X's linear-algebra ingredients, ternary sparse residuals, graph existence, time displacement and Boolean compilation | The low-degree character test needs coordinated completions. A translated negative cell need not identify a violated equation |
| [K](units/K.md) | Realize J in designated diagonal names. Cost variants have separate distributions and hypotheses | Arbitrary off-diagonal tests are already allowed. Removing every diagonal condition would change the premise |
| [L](units/L.md) | Sparse support, hidden zero-block positions conditional on the actual input, controlled zeroing and greedy finite cover → circuit simulation | A monotone extension or explicit local soundness is needed after zeroing. Abstract hard distributions need not be samplable |
| [N](units/N.md) | Weighted shattering → sparse host with private paths → Odd restriction and matching law. [Te](source/ODD_EXPANDER.md) supplies the larger program range | Graph existence and sampling a matching are distinct. Bipartite and ordinary encodings have separate parities |
| [P](units/P.md) | Weighted shattering and sparse host → cut problem → small monotone program contradiction and transfer to the chosen coordinates | This gives the low-space shallow example. The deeper result Q needs a different construction |
| [M](units/M.md) | Routing after random retention, one-sided depth hardness, sparse projections, physical rule layout, conditional filling and permutation symmetry → one saturated orbit. The [variants](papers/M_VARIANTS.md) change the sampler or cost measure | Test the conditional law at every unused slot. A uniformly relabeled representative does not sample all minimal positives. See the original independent weaker approaches in the working record |
| [O](units/O.md) | Ambiguity double count and labeled enumeration give a size-free tradeoff. Matching and forest expectations use different laws | No implication from uniform matchings to uniform forests without the change of measure |
| [Q](units/Q.md) | Ternary width ideas from J, order-eight convolution and degree methods related to X, then independent padding, projection and sampling | The field change and uniform L translation are separate from the circuit proof. The other product promise S supplies no such extension theorem |
| [R](units/R.md) | Direct walk criterion → restriction to closures, local and global hitting. Quantitative estimates use the corresponding generation and projection lower bounds. N and P supply checks on extrapolation | Coordinate, occurrence and copied-state hypergraphs have different domains. Their sizes alone do not control state reuse |
| [S](units/S.md) | Product promise with separate ordinary and monotone solvers. A simultaneous extension would decide the embedded complete instances under the stated uniform reductions | The equivalence is for the specified promise. It cannot be transferred to an arbitrary total function |
| [Y](units/Y.md) | Affine predicates, catalogue count, partial completions and independent-set rank bounds. Compare with X and J. The easy high-conflict examples use specified restrictions | An upper bound on a minimum completion rank limits only the proposed comparison |

## Other components

| Unit | Mathematical path and boundary |
|---|---|
| [T](units/T.md) | Sf2–3 balance restricted proofs. Sf4–6 use the topology of a supplied ribbon map. The orientation cover, fixed-genus search and polarity-layer applications are separate. The punctured planar test uses additional connectivity assumptions |
| [U](units/U.md) | Necessity of a tested bit at fixed endpoints, local and dense address arguments, then a separate coding obstruction. A probe count is not a memory bound |
| [V](units/V.md) | Slice witnesses by state records and internal supports, apply the high-moment estimate. Unique global acceptance does not supply its hypothesis |
| [W](units/W.md) | Count a bounded number of centers per record, then incorporate a reading-profile bound and first moments. Its all-input expectation differs from V's positive-input moment |
| [Z](units/Z.md) | Segment certificates give bounded-degree common zeros. Global uniqueness improves a factor. Total degree and separate block degrees cannot be exchanged |
| [MO](units/MO.md) | Minimum-weight encoding and coloring of exceptional words adapt the Boolean exchange method in C. Sign-specific rescan controls mark the limit |
| [CR](units/CR.md) | Apply the reading obstruction to a separating set of an occurrence graph. The version with one vertex per variable pays for multiplicity |
| [RU](units/RU.md) | Recursive covering word gives a universal upper bound on this particular boundary measure. The stack lower bound is used to compare orders. The word does not implement a graph evaluator |
| [AD](units/AD.md) | Support weights, selection entropy and a coding rate proof under fixed types. Compare with V and U. Tests with three bits invalidate the naive product without its correction |
| [CY](units/CY.md) | Static cycle-rank elimination counts terms before cancellation. A directed one-bit triangular minor gives the factorial lower bound. Cs adds rootedness tests on actual negative inputs |
| [FL](units/FL.md) | Two signed forest expansions → integer bounded circulations and parity → two capacities on the actual region → local communication rank → Cy5 for each sign. Fl3 has two proofs |
| [DG](units/DG.md) | Set middle deletion bits to zero, identify a vertex cover polynomial, compute finite differences. The GapP argument adds a value-preserving reduction beyond the two finite Lean examples |
| [PJ](units/PJ.md) | Rational function resolvent, specialization and normalized affine constraints. One finite-field consequence uses Cy5. The feature identity and the OR calculation have separate linear algebra proofs |
| [FR](units/FR.md) | External order-reversing image theorem → comparable switch → relation compiler → common background → inserted zero-displacement walk. Fr8–11 give a second count and a finite alternative to the ideal argument, retaining the external theorem |
| [UF](units/UF.md) | Fr2 and Fr8 plus bracket tests, selector lengths and truncated work tapes. The three tests for ambiguity, complementation and productive loops need their own length and acceptance quantifiers |
| [TW](units/TW.md) | Deterministic permutation-block antecedent, then integral unambiguous factorization. Fixed-alphabet proof uses induced through matching, a unique transcript, signed exclusions, first-arrival bounds and a binary deterministic witness. This argument is independent of FR, UF and their external order theorem |
| [HI](units/HI.md) | Earlier single-valued constructions and correctly priced oracle simulations. The historical class statements require their own reductions and uniformity proofs. A successful predecessor build does not verify them in full |

**中文读法。** 每行给出从假设到结论必须走通的环节。先反驳最弱的环节，再判断会影响哪些结论。单元之间有时只是用于对照。独立的反例、外部引用、代码测试或编译通过都不能替代缺少的数学前提。
