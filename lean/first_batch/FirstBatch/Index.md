# 第一批论文的编号结论

[复验说明](../README.md) · [I](I.md) · [II](II.md) · [III](III.md) · [IV](IV.md) · [V](V.md) · [VI](VI.md)

下表列出 77 个编号定理、引理、命题和推论。页码按各篇 PDF 的起始页排列，第四篇以 [12 月 29 日修订版](IV/Revised.md) 为准。每个链接指向定义相应定理的文件。把全名放在 `#check` 或 `#print axioms` 后即可查看类型或依赖。一个综合定理可以同时涵盖多条结论，一条结论也可以分成多个定理。

`verify.py` 在每次重放时核对所选论文中每项编号和起始页是否匹配预录的原文清单，再核对每个链接的定理名、声明种类和模块归属。清单和数学含义由人工对照。定义、注释、例子和附录的其余内容见各篇说明。

## 编号结论

| 论文 | 页 | 位置 | Lean 定理及源码 |
|---|---:|---|---|
| I | 4 | 定理 3 | [`FirstBatch.I.Flat.theorem3`](I/FlatBounds.lean)<br>[`FirstBatch.I.Flat.weakly_read_once_lower`](I/FlatBounds.lean) |
| I | 4 | 命题 4 | [`FirstBatch.I.proposition4`](I/Upper.lean)<br>[`FirstBatch.Circuits.proposition4_direct`](I/Generator.lean)<br>[`FirstBatch.I.proposition4_tables`](I/Physical.lean) |
| I | 4 | 引理 5 | [`Phase6B.Shift.act_comm`](../../../phase6/source/lean/Shift.lean)<br>[`Phase6B.Shift.distinct_onto`](../../../phase6/source/lean/Shift.lean) |
| I | 4 | 引理 6 | [`FirstBatch.I.lemma6`](I/Fiber.lean)<br>[`FirstBatch.I.lemma6_indexed`](I/Private.lean) |
| I | 5 | 引理 7 | [`Phase6B.Windows.grid_union`](../../../phase6/source/lean/Windows.lean)<br>[`Phase6B.Boolean.union_bound`](../../../phase6/source/lean/Boolean.lean)<br>[`Phase6B.Boolean.rate_count`](../../../phase6/source/lean/Boolean.lean) |
| I | 5 | 引理 8 | [`FirstBatch.I.lemma8`](I/Combinatorics.lean)<br>[`FirstBatch.I.lemma8_sets`](I/Private.lean) |
| I | 6 | 推论 9 | [`FirstBatch.I.corollary9`](I/Combinatorics.lean)<br>[`FirstBatch.I.corollary9_set`](I/Private.lean) |
| I | 6 | 引理 10 | [`Phase6B.Mix.tag_unique`](../../../phase6/source/lean/Mix.lean)<br>[`Phase6B.Mix.private_tag`](../../../phase6/source/lean/Mix.lean) |
| I | 7 | 引理 11 | [`Phase6B.Mix.small_values`](../../../phase6/source/lean/Mix.lean) |
| I | 7 | 引理 12 | [`Phase6B.Mix.half_images`](../../../phase6/source/lean/Mix.lean)<br>[`Phase6B.Mix.halves_cap`](../../../phase6/source/lean/Mix.lean) |
| I | 7 | 引理 13 | [`Phase6B.Wring.density_bound`](../../../phase6/source/lean/Wring.lean) |
| I | 8 | 引理 14 | [`FirstBatch.I.lemma14`](I/Combinatorics.lean) |
| I | 9 | 引理 15 | [`FirstBatch.I.lemma15`](I/Combinatorics.lean) |
| I | 11 | 推论 17 | [`FirstBatch.I.Flat.corollary17`](I/FlatBounds.lean)<br>[`FirstBatch.I.Freeze.by_restriction`](I/FreezeFinal.lean) |
| II | 2 | 定理 1 | [`FirstBatch.II.rational_powers_networks`](II.lean)<br>[`FirstBatch.II.TheoremOne.randomized_tapes`](II.lean) |
| II | 3 | 引理 2 | [`FirstBatch.II.Network.path_queries`](II/PathQueries.lean)<br>[`FirstBatch.II.Network.firstCut_spec`](II/Picking.lean)<br>[`FirstBatch.II.Network.path_queries_first`](II/Picking.lean) |
| II | 4 | 引理 3 | [`FirstBatch.II.Pattern.synchronous`](II/Pattern.lean)<br>[`FirstBatch.II.Pattern.maximum`](II/Pattern.lean)<br>[`FirstBatch.II.Pattern.local_index`](II/Pattern.lean)<br>[`FirstBatch.II.Expr.alphabet`](II/Finite.lean) |
| II | 6 | 推论 4 | [`FirstBatch.II.conflict_graph`](II.lean) |
| II | 6 | 命题 5 | [`FirstBatch.II.promise_gap`](II.lean)<br>[`FirstBatch.II.promise_gap_tapes`](II.lean)<br>[`FirstBatch.II.Hybrid.firstQuery_some`](II/Picking.lean)<br>[`FirstBatch.II.Hybrid.one_lex`](II/Picking.lean)<br>[`FirstBatch.II.Expr.disclosed_first`](II/Picking.lean) |
| III | 3 | 定理 1 | [`FirstBatch.III.theorem1`](III/Main.lean) |
| III | 4 | 命题 2 | [`FirstBatch.III.proposition2`](III.lean) |
| III | 5 | 引理 3 | [`FirstBatch.III.lemma3`](III.lean) |
| III | 7 | 推论 4 | [`FirstBatch.III.corollary4`](III/Main.lean) |
| III | 8 | 命题 5 | [`FirstBatch.III.proposition5`](III/Partial.lean) |
| III | 8 | 命题 6 | [`FirstBatch.III.proposition6`](III/Counts.lean) |
| III | 9 | 定理 7 | [`FirstBatch.III.theorem7`](III/Minimax.lean)<br>[`FirstBatch.III.theorem7_raw_square`](III/Minimax.lean)<br>[`FirstBatch.III.Prior.theorem7_raw_square`](III/PriorMinimax.lean)<br>[`FirstBatch.III.Public.theorem7_borel`](III/PublicBorel.lean)<br>[`FirstBatch.III.Public.theorem7_borel_square`](III/PublicBorel.lean) |
| IV | 2 | 定理 1.1 | [`FirstBatch.IV.logarithmic_invariance_and_first_passage`](IV/BorelLimit.lean)<br>[`FirstBatch.IV.marked_logarithmic_invariance_and_first_passage`](IV/DirectLaw.lean)<br>[`FirstBatch.IV.Realization.universal`](IV/RealizationLaw.lean) |
| IV | 3 | 定理 1.2 | [`FirstBatch.IV.theorem_1_2`](IV/FirstPassage.lean)<br>[`FirstBatch.IV.logarithmic_invariance_and_first_passage`](IV/BorelLimit.lean)<br>[`FirstBatch.IV.Realization.universal`](IV/RealizationLaw.lean) |
| IV | 5 | 命题 2.1 | [`FirstBatch.IV.interval_representation`](IV/Adder.lean) |
| IV | 5 | 引理 2.2 | [`FirstBatch.IV.deletion_count`](IV/Collections.lean)<br>[`FirstBatch.IV.deletion_log`](IV/Collections.lean) |
| IV | 6 | 引理 2.3 | [`FirstBatch.IV.interior_alternatives`](IV/Intervals.lean) |
| IV | 6 | 引理 2.4 | [`FirstBatch.IV.Revised.eq29`](IV/RevisedCut.lean)<br>[`FirstBatch.IV.Revised.emptyWindow`](IV/RevisedCut.lean)<br>[`FirstBatch.IV.Revised.Example.twelve`](IV/RevisedCut.lean) |
| IV | 8 | 引理 3.1 | [`FirstBatch.IV.Poisson.Process.lemma31`](IV/PPPCut.lean)<br>[`FirstBatch.IV.Poisson.Cut.direct_lemma31`](IV/PPPCutExact.lean) |
| IV | 9 | 引理 3.2 | [`FirstBatch.IV.Poisson.Process.continuous_lemma32`](IV/ContinuousGrowth.lean) |
| IV | 11 | 引理 3.3 | [`FirstBatch.IV.Poisson.AddOne.strict`](IV/PPPTiltRates.lean)<br>[`FirstBatch.IV.Poisson.Process.lemma33`](IV/ContinuousRates.lean) |
| IV | 13 | 命题 4.1 | [`FirstBatch.IV.Poisson.proposition41`](IV/CLTPoisson.lean)<br>[`FirstBatch.IV.Poisson.proposition41_exists`](IV/CLTPoisson.lean) |
| IV | 17 | 命题 5.1 | [`FirstBatch.IV.Poisson.Marked.proposition51`](IV/BoxJoint.lean)<br>[`FirstBatch.IV.proposition_5_1`](IV/AllPrefixes.lean) |
| IV | 17 | 引理 5.2 | [`FirstBatch.IV.Windows.lemma52`](IV/WindowRemoval.lean)<br>[`FirstBatch.IV.Windows.Wide.lemma52`](IV/AppendixWindowRemoval.lean)<br>[`FirstBatch.IV.Windows.Wide.removal`](IV/AppendixWindowRemoval.lean) |
| IV | 19 | 引理 5.3 | [`FirstBatch.IV.Poisson.Discrepancy.lemma53_int`](IV/PPPDiscrepancy.lean)<br>[`FirstBatch.IV.Poisson.Discrepancy.lemma53`](IV/PPPDiscrepancy.lean) |
| IV | 20 | 引理 5.4 | [`FirstBatch.IV.match_direction`](IV/Clock.lean) |
| IV | 21 | 引理 5.5 | [`FirstBatch.IV.Poisson.Marked.lemma55`](IV/PPPMatchCost.lean) |
| IV | 22 | 引理 5.6 | [`FirstBatch.IV.Poisson.Collision.lemma56`](IV/CLTCollision.lean)<br>[`FirstBatch.IV.Poisson.ItemColor.lemma56`](IV/AppendixColorCost.lean) |
| IV | 27 | 引理 7.1 | [`FirstBatch.IV.overshoot`](IV/Adder.lean) |
| V | 3 | 定理 2.1 | [`FirstBatch.V.minimax`](V.lean)<br>[`FirstBatch.V.theorem21`](V/Minimax.lean) |
| V | 3 | 定理 2.2 | [`FirstBatch.V.confidence`](V.lean)<br>[`FirstBatch.V.theorem22_path`](V/BandPath.lean) |
| V | 4 | 引理 3.1 | [`FirstBatch.V.lemma31`](V/Bernoulli.lean) |
| V | 4 | 引理 3.2 | [`FirstBatch.V.Purchase.lemma32`](V/Information.lean)<br>[`FirstBatch.V.Purchase.eq36`](V/Transcript.lean) |
| V | 5 | 命题 3.1 | [`FirstBatch.V.Purchase.proposition31`](V/Information.lean) |
| V | 5 | 推论 3.1 | [`FirstBatch.V.Purchase.corollary31`](V/Information.lean) |
| V | 6 | 命题 3.2 | [`FirstBatch.V.Purchase.proposition32`](V/CapLower.lean)<br>[`FirstBatch.V.identification_visible`](V/VisibleLaw.lean) |
| V | 7 | 引理 4.1 | [`FirstBatch.V.lemma41`](V/RoundMoments.lean) |
| V | 9 | 引理 5.1 | [`FirstBatch.V.lemma51`](V/Stopped.lean)<br>[`FirstBatch.V.lemma51_realized`](V/RealStopped.lean)<br>[`FirstBatch.V.unbiased_realized`](V/RealThresholds.lean)<br>[`FirstBatch.V.stopped_var_realized`](V/RealThresholds.lean) |
| V | 12 | 引理 6.1 | [`FirstBatch.V.lemma61`](V/Counts.lean)<br>[`FirstBatch.V.lemma61_realized`](V/RealCounts.lean) |
| V | 12 | 引理 6.2 | [`FirstBatch.V.lemma62`](V/Good.lean) |
| V | 16 | 定理 8.1 | [`FirstBatch.V.geometric_retries`](V.lean)<br>[`FirstBatch.V.Retry.theorem81`](V/RetryMinimax.lean)<br>[`FirstBatch.V.Retry.After.theorem81`](V/AfterMinimax.lean)<br>[`FirstBatch.V.Retry.After.interval81`](V/AfterMinimax.lean) |
| VI | 7 | 命题 3.5 | [`FirstBatch.VI.Footprint.proposition35`](VI/Footprint.lean)<br>[`Phase7B.TapeMachine.Machine.compile`](../../../research/phase7b/lean/TapeMachine.lean)<br>[`Phase7B.Family.compile`](../../../research/phase7b/lean/Configurations.lean) |
| VI | 8 | 引理 4.1 | [`FirstBatch.VI.Sweep.lemma41`](VI/SweepPhysical.lean) |
| VI | 8 | 定理 4.2 | [`FirstBatch.VI.Sweep.theorem42`](VI/SweepPhysical.lean)<br>[`FirstBatch.VI.Sweep.constant_budget`](VI/SerialUnion.lean)<br>[`FirstBatch.VI.Sweep.constant_budget_union`](VI/SerialUnion.lean) |
| VI | 9 | 推论 4.4 | [`FirstBatch.VI.Sweep.corollary44`](VI/SweepPatching.lean) |
| VI | 9 | 定理 4.5 | [`FirstBatch.VI.Sweep.theorem45`](VI/SweepNetwork.lean)<br>[`FirstBatch.VI.Sweep.exact_simulation`](VI/SweepPhysical.lean)<br>[`FirstBatch.VI.Serial.serial_prefix`](VI/Serial.lean)<br>[`FirstBatch.VI.Serial.theorem45_serial`](VI/Serial.lean) |
| VI | 10 | 引理 4.6 | [`FirstBatch.VI.Sweep.lemma46`](VI/SweepPatching.lean) |
| VI | 10 | 引理 4.7 | [`FirstBatch.VI.Sweep.lemma47`](VI/SweepPatching.lean)<br>[`FirstBatch.VI.Sweep.finite_patch`](VI/SweepPatching.lean) |
| VI | 11 | 定理 5.2 | [`FirstBatch.VI.Sweep.theorem52`](VI/SweepSaturation.lean)<br>[`FirstBatch.VI.Admissible.candidates`](VI/Candidates.lean) |
| VI | 12 | 推论 5.3 | [`FirstBatch.VI.Sweep.corollary53`](VI/SweepRational.lean) |
| VI | 13 | 命题 5.4 | [`FirstBatch.VI.Sweep.proposition54`](VI/SweepRational.lean) |
| VI | 14 | 定理 6.1 | [`FirstBatch.VI.Sweep.theorem61`](VI/SweepHierarchy.lean) |
| VI | 14 | 定理 6.2 | [`FirstBatch.VI.Sweep.theorem62`](VI/SweepHierarchy.lean) |
| VI | 15 | 定理 6.5 | [`FirstBatch.VI.Sweep.theorem65`](VI/SweepHierarchy.lean) |
| VI | 16 | 推论 6.7 | [`FirstBatch.VI.Sweep.corollary67`](VI/SweepHierarchy.lean) |
| VI | 17 | 推论 6.8 | [`FirstBatch.VI.Sweep.corollary68`](VI/SweepHierarchy.lean) |
| VI | 18 | 定理 7.2 | [`FirstBatch.VI.OneTape.theorem72`](VI/DetOneTape.lean) |
| VI | 19 | 定理 7.3 | [`FirstBatch.VI.OneTape.theorem73`](VI/DetOneTape.lean) |
| VI | 19 | 推论 7.4 | [`FirstBatch.VI.OneTape.corollary74`](VI/DetOneTape.lean) |
| VI | 20 | 推论 7.5 | [`FirstBatch.VI.OneTape.corollary75`](VI/DetOneTape.lean) |
| VI | 22 | 定理 A.1 | [`FirstBatch.VI.theoremA1`](VI/Transfer.lean) |
| VI | 23 | 命题 A.2 | [`FirstBatch.VI.propositionA2`](VI/Transfer.lean) |
| VI | 25 | 引理 C.1 | [`FirstBatch.VI.Bisection.lemmaC1_tape`](VI/BisectionRoots.lean) |

## 其他核对点

| 论文 | 页 | 位置 | Lean 定理及源码 |
|---|---:|---|---|
| I | 3 | 参数 | [`FirstBatch.I.log_lengths`](I/Decimal.lean)<br>[`FirstBatch.I.log_block`](I/Decimal.lean) |
| I | 11 | 推论 17 的两条路线 | [`FirstBatch.I.Freeze.paper_threshold`](I/FreezeFinal.lean)<br>[`FirstBatch.I.corollary17_display`](I/Entropy.lean) |
| II | 1 | §1.1 | [`FirstBatch.II.Illustration.one_mark_cost`](II/IllustrationOptimal.lean)<br>[`FirstBatch.II.Illustration.optimal_partition`](II/IllustrationOptimal.lean)<br>[`FirstBatch.II.Illustration.padded_summary`](II/IllustrationOptimal.lean) |
| II | 2 | §2 全定义情形 | [`FirstBatch.II.Total.no_intermediate_any`](II/Total.lean) |
| II | 3 | 图 1 | [`FirstBatch.II.Illustration.figure_one`](II/IllustrationFigure.lean) |
| II | 5 | 条件熵与随机带 | [`FirstBatch.II.Information.original_information`](II/InformationTapes.lean)<br>[`FirstBatch.II.Information.three_tape_information`](II/InformationReceiver.lean)<br>[`FirstBatch.II.Expr.entropy_lower`](II/Information.lean) |
| II | 6 | §5.2 | [`FirstBatch.II.rational_powers_binary`](II/IllustrationBinary.lean) |
| III | 3 | (5) | [`FirstBatch.III.matching`](III/Matching.lean)<br>[`FirstBatch.III.Network.maxflow_mincut`](III/FlowWitness.lean)<br>[`FirstBatch.III.Network.matching`](III/FlowWitness.lean) |
| III | 4 | §3.2 的极点 | [`FirstBatch.III.Perturb.degree_one_impossible`](III/Perturb.lean)<br>[`FirstBatch.III.Perturb.degree_two`](III/Perturb.lean)<br>[`FirstBatch.III.Perturb.degree_three`](III/Perturb.lean)<br>[`FirstBatch.III.Perturb.one_equation`](III/Perturb.lean)<br>[`FirstBatch.III.Perturb.more_edges`](III/Perturb.lean)<br>[`FirstBatch.III.Perturb.single_cycle`](III/Perturb.lean)<br>[`FirstBatch.III.Perturb.even_complementations`](III/Perturb.lean)<br>[`FirstBatch.III.Perturb.fractional_matrix`](III/Perturb.lean)<br>[`FirstBatch.III.Perturb.extreme_iff`](III/Perturb.lean) |
| III | 6 | §4.4 | [`FirstBatch.III.covering_density`](III/Asymptotic.lean)<br>[`FirstBatch.III.lambda_equivalent`](III/Asymptotic.lean)<br>[`FirstBatch.III.loss_equivalent`](III/Asymptotic.lean)<br>[`FirstBatch.III.Hamming.prefix_code`](III/PrefixCode.lean) |
| III | 7 | §5.1 | [`FirstBatch.III.reported_translated`](III/Translated.lean)<br>[`FirstBatch.III.F_translated`](III/Translated.lean) |
| III | 7 | 图 1 | [`FirstBatch.III.Examples.figure_one_paths`](III/FigureOne.lean)<br>[`FirstBatch.III.Examples.figure_one_dimensions`](III/FigureOne.lean) |
| III | 7 | §5.1 的基底 | [`FirstBatch.III.prefixBasis_apply`](III/PrefixBasis.lean)<br>[`FirstBatch.III.prefixBasis_repr`](III/PrefixBasis.lean)<br>[`FirstBatch.III.prefixes_form_basis`](III/PrefixBasis.lean)<br>[`FirstBatch.III.prefix_parity_blocks`](III/PrefixBasis.lean) |
| III | 8 | §5.2 的见证 | [`FirstBatch.III.Withheld.Even.witness`](III/TranslatedWithheld.lean) |
| III | 9 | §6.2 | [`FirstBatch.III.Tree.parity_requires_all`](III/TranslatedParity.lean)<br>[`FirstBatch.III.Tree.uniform_parity_guess`](III/TranslatedParity.lean)<br>[`FirstBatch.III.Prior.posterior_optimal`](III/Prior.lean)<br>[`FirstBatch.III.confidence_order`](III/Confidence.lean)<br>[`FirstBatch.III.confidence_order_raw`](III/ConfidenceRaw.lean)<br>[`FirstBatch.III.raw_reduction`](III/ConfidenceRaw.lean) |
| III | 9 | 定理 7 的先验推导 | [`FirstBatch.III.Prior.bayes_identity`](III/PriorMinimax.lean)<br>[`FirstBatch.III.Prior.bayes_optimal`](III/PriorRisk.lean)<br>[`FirstBatch.III.Prior.bayes_equalizer`](III/PriorMinimax.lean)<br>[`FirstBatch.III.theorem7_zero`](III/ZeroLoss.lean)<br>[`FirstBatch.III.theorem7_one`](III/ZeroLoss.lean) |
| III | 9 | 公开输入的可测性 | [`FirstBatch.III.Public.measurable_F`](III/PublicBorel.lean)<br>[`FirstBatch.III.Public.project_measurable`](III/PublicBorel.lean)<br>[`FirstBatch.III.Public.fromBern_kernel`](III/PublicBorel.lean)<br>[`FirstBatch.III.Public.simulate`](III/PublicBorel.lean) |
| IV | 2 | (1.2) | [`FirstBatch.IV.Realization.Pointers.preserves`](IV/RealizationInput.lean)<br>[`FirstBatch.IV.Realization.adder_unique`](IV/RealizationInput.lean) |
| IV | 2 | (1.7) | [`FirstBatch.IV.bonner_conjecture`](IV/Main.lean)<br>[`FirstBatch.IV.Grid.Absolute.bonner_unique`](IV/BonnerUnique.lean) |
| IV | 6 | 旧稿 (2.9) 反例 | [`FirstBatch.IV.printed_cut_counterexample`](IV/Erratum.lean) |
| IV | 7 | §2.4–2.5 | [`FirstBatch.IV.Chain.weak_tree_limit`](IV/ChainLimit.lean)<br>[`FirstBatch.IV.Revised.counts`](IV/RevisedScale.lean)<br>[`FirstBatch.IV.Revised.sd_scale`](IV/RevisedScale.lean)<br>[`FirstBatch.IV.Revised.time_change`](IV/RevisedScale.lean) |
| IV | 8 | §3.1 的窗口矩 | [`FirstBatch.IV.Poisson.Process.logZ_memLp`](IV/PPPWindow.lean)<br>[`FirstBatch.IV.Poisson.Process.window_scales`](IV/WindowScale.lean) |
| IV | 13 | (4.5)–(4.7) | [`FirstBatch.IV.Poisson.Splits.equation47`](IV/WindowTelescoping.lean) |
| IV | 16 | §5.1 | [`FirstBatch.IV.Revised.match_iff`](IV/RevisedMeans.lean) |
| IV | 25 | §6.4–6.7 | [`FirstBatch.IV.section_six_exists`](IV/SectionSix.lean)<br>[`FirstBatch.IV.Checks.eq627`](IV/HistoryBound.lean)<br>[`FirstBatch.IV.Checks.eq628`](IV/HistoryGap.lean)<br>[`FirstBatch.IV.Poisson.Process.equation629`](IV/SectionSixMarginal.lean) |
| IV | 31 | §8.1 | [`FirstBatch.IV.Realization.descriptive_values`](IV/RealizationDiscussion.lean)<br>[`FirstBatch.IV.Realization.raw_moment_concentration`](IV/RealizationRare.lean)<br>[`FirstBatch.IV.Realization.rare_events`](IV/RealizationRare.lean) |
| IV | 32 | §8.2 | [`FirstBatch.IV.Realization.predecessor_required`](IV/RealizationDiscussion.lean) |
| IV | 33 | 附录 A.1–A.2 | [`FirstBatch.IV.Poisson.PPP.appendixA1`](IV/PPPDiscrepancyShift.lean)<br>[`FirstBatch.IV.Rosenthal.appendixA2`](IV/CLTRosenthal.lean)<br>[`FirstBatch.IV.Poisson.PPP.pow_stirlingSecond`](IV/Stirling.lean)<br>[`FirstBatch.IV.Poisson.PPP.factorial_moment`](IV/Stirling.lean)<br>[`FirstBatch.IV.Poisson.PPP.poisson_stirling_moment`](IV/Stirling.lean)<br>[`FirstBatch.IV.Poisson.PPP.appendixA1_stirling_sum`](IV/Stirling.lean) |
| IV | 33 | 附录 A.3 的条件和反例 | [`FirstBatch.IV.Poisson.AddOne.General.Counts.covariance`](IV/PPPAddGeneral.lean)<br>[`FirstBatch.IV.Poisson.Integrability.counterexample`](IV/IntegrabilityWindow.lean) |
| IV | 33 | 附录 A.4 的系数 | [`FirstBatch.IV.Poisson.PPP.coefficient_three_fails`](IV/PPPAddProducts.lean)<br>[`FirstBatch.IV.Poisson.PPP.coefficient_four_uniform`](IV/PPPAddProducts.lean) |
| IV | 34 | 附录 A.5 的阶数 | [`FirstBatch.IV.equationA7`](IV/LayerCake.lean)<br>[`FirstBatch.IV.negative_order_counterexample`](IV/TailOrder.lean)<br>[`FirstBatch.IV.zeroth_order_formula_fails`](IV/TailOrder.lean) |
| IV | 34 | 附录 A.7 | [`FirstBatch.IV.Grid.Absolute.equationA10`](IV/UniformLogarithms.lean)<br>[`FirstBatch.IV.Grid.Absolute.both_uniform`](IV/UniformLogarithms.lean) |
| IV | 35 | 附录 B.1 | [`FirstBatch.IV.Checks.five_positions`](IV/HistoryCut.lean)<br>[`FirstBatch.IV.Checks.endpoint_count`](IV/HistoryNine.lean)<br>[`FirstBatch.IV.Checks.Sample.printed1`](IV/SampleRounded.lean)<br>[`FirstBatch.IV.Checks.Sample.printed2`](IV/SampleRounded.lean) |
| IV | 36 | 附录 B.2 | [`FirstBatch.IV.Poisson.Bench.all_comparisons`](IV/PPPBench.lean)<br>[`FirstBatch.IV.Poisson.Bench.packs_all_prefixes`](IV/PPPBench.lean) |
| IV | 36 | 附录 C.1 | [`FirstBatch.IV.Windows.Halves.empty_probability`](IV/AppendixWindow.lean)<br>[`FirstBatch.IV.Windows.Halves.equationC6`](IV/AppendixWindow.lean)<br>[`FirstBatch.IV.Windows.Wide.equationC7`](IV/AppendixWindowEvent.lean) |
| V | 2 | §2.1–2.2 | [`FirstBatch.V.Online.policy_iff`](V/ObservableRun.lean)<br>[`FirstBatch.V.Online.estimate_tape`](V/ObservableOutput.lean)<br>[`FirstBatch.V.Online.confidence_tape`](V/ObservableOutput.lean) |
| V | 3 | (2.5)–(2.8) | [`FirstBatch.V.eq25`](V/Comparison.lean)<br>[`FirstBatch.V.identification`](V/Identification.lean)<br>[`FirstBatch.V.eq27`](V/Criterion.lean)<br>[`FirstBatch.V.eq28`](V/Tails.lean) |
| V | 7 | §4.2 与 §7.2 | [`FirstBatch.V.FixedPatience.correct`](V/FixedPatience.lean)<br>[`FirstBatch.V.FixedPatience.wrong_weight`](V/FixedPatience.lean) |
| V | 10 | §5.2 | [`FirstBatch.V.rms_upper`](V/RMS.lean)<br>[`FirstBatch.V.Naive.variance_failure`](V/ReviewNaive.lean) |
| V | 13 | (6.25) | [`FirstBatch.V.eq625_path`](V/ReviewGroups.lean)<br>[`FirstBatch.V.eq625_raw`](V/DetailsBand.lean)<br>[`FirstBatch.V.eq625_original`](V/DetailsBand.lean) |
| V | 15 | §7.2–7.3 | [`FirstBatch.V.eq74`](V/Truncation.lean)<br>[`FirstBatch.V.overflow_isStoppingTime`](V/ReviewFiltration.lean)<br>[`FirstBatch.V.completed_not_isStoppingTime`](V/ReviewFiltration.lean) |
| V | 16 | §8.1 | [`FirstBatch.V.Retry.After.packet_law`](V/AfterSignals.lean)<br>[`FirstBatch.V.Retry.After.Oracle.hp_lower`](V/AfterOracle.lean) |
| V | 17 | §8.3–8.5 | [`FirstBatch.V.Retry.Policy.chain`](V/RetryCharge.lean)<br>[`FirstBatch.V.Retry.Policy.eq812`](V/RetryLower.lean)<br>[`FirstBatch.V.Retry.eq813`](V/RetryMinimax.lean)<br>[`FirstBatch.V.PowerLaw.table_strict_comparison`](V/ReviewRetry.lean)<br>[`FirstBatch.V.Retry.After.table81`](V/AfterOrders.lean) |
| V | 18 | §8.4 的信息边界 | [`FirstBatch.V.Retry.After.attempt_endpoints`](V/DetailsTrials.lean)<br>[`FirstBatch.V.Retry.After.attempt_after_prefix`](V/DetailsTrials.lean)<br>[`FirstBatch.V.Retry.After.attempt_uncertain`](V/DetailsTrials.lean)<br>[`FirstBatch.V.Retry.After.peek_success`](V/DetailsPeek.lean)<br>[`FirstBatch.V.Retry.After.no_success_example`](V/DetailsPeek.lean) |
| V | 19 | 附录 A.1 | [`FirstBatch.V.Adaptive.eqA1`](V/Transcript.lean)<br>[`FirstBatch.V.Selection.exact_chain`](V/ExactKL.lean)<br>[`FirstBatch.V.Selection.entropy_limit`](V/KLLimit.lean) |
| V | 20 | 附录 A.2 | [`FirstBatch.V.eqA3`](V/AppendixA.lean)<br>[`FirstBatch.V.eqA4`](V/AppendixA.lean)<br>[`FirstBatch.V.halfKL_nine`](V/AppendixA.lean) |
| V | 20 | 附录 B | [`FirstBatch.V.Audit.enumerate325`](V/ReviewBranch.lean)<br>[`FirstBatch.V.Audit.moments325`](V/AuditSynthetic.lean)<br>[`FirstBatch.V.Audit.renewal540`](V/AuditSynthetic.lean)<br>[`FirstBatch.V.Audit.Renewal.exact_run`](V/ReviewRenewalMoments.lean)<br>[`FirstBatch.V.Audit.reported_range`](V/AuditRange.lean) |
| VI | 5 | §3.1 的机器模型 | [`FirstBatch.VI.Sweep.reverse_compiler`](VI/SweepCompile.lean) |
| VI | 6 | (1)–(2) | [`FirstBatch.VI.Footprint.configuration_space`](VI/FootprintSpace.lean)<br>[`FirstBatch.VI.Footprint.rereads_card`](VI/FootprintSupport.lean)<br>[`FirstBatch.VI.Footprint.class_iff`](VI/FootprintRuns.lean)<br>[`FirstBatch.VI.Footprint.budget_witness`](VI/Footprint.lean) |
| VI | 7 | 注 3.3 的停机变体 | [`FirstBatch.VI.Sweep.halting_class`](VI/SweepTimed.lean)<br>[`FirstBatch.VI.Sweep.halting_det`](VI/SweepTimed.lean)<br>[`FirstBatch.VI.Sweep.totalize`](VI/SweepTimed.lean)<br>[`FirstBatch.VI.ClockTrace.remark33`](VI/ClockTrace.lean)<br>[`FirstBatch.VI.ClockTrace.remark33_checked`](VI/ClockTrace.lean)<br>[`FirstBatch.VI.ClockTrace.all_prefixes`](VI/ClockTrace.lean)<br>[`FirstBatch.VI.ClockTrace.rejecting_prefixes`](VI/ClockTrace.lean)<br>[`FirstBatch.VI.ClockTrace.checked_iff`](VI/ClockTrace.lean) |
| VI | 8 | 引理 4.1 的缓存寄存器 | [`FirstBatch.VI.CacheBits.dedicated_registers`](VI/CacheBits.lean)<br>[`FirstBatch.VI.CacheBits.load_step`](VI/CacheBits.lean)<br>[`FirstBatch.VI.CacheBits.cache_step`](VI/CacheBits.lean)<br>[`FirstBatch.VI.CacheBits.cache_run`](VI/CacheBits.lean)<br>[`FirstBatch.VI.CacheBits.lemma41_registers`](VI/CacheBits.lean) |
| VI | 9 | §4.2 的长度计算与顺序输出 | [`FirstBatch.VI.Sweep.length_iff`](VI/SweepLength.lean)<br>[`FirstBatch.VI.Serial.tapeAC_presentation`](VI/SerialForward.lean)<br>[`FirstBatch.VI.Serial.tapeAC_iff_serialAC`](VI/SerialReverse.lean)<br>[`FirstBatch.VI.Serial.reindex`](VI/Serial.lean)<br>[`FirstBatch.VI.Textbook.TM.compile_output`](VI/UnaryCompile.lean)<br>[`FirstBatch.VI.Textbook.unary_iff`](VI/TwoWayUnary.lean)<br>[`FirstBatch.VI.Textbook.length_iff`](VI/TwoWayUnary.lean) |
| VI | 13 | 注 5.5 | [`FirstBatch.VI.Admissible.candidates`](VI/Candidates.lean) |
| VI | 13 | §6.1 | [`FirstBatch.VI.constants`](VI/Constants.lean)<br>[`Phase7B.Results.constant_value`](../../../research/phase7b/lean/Phase7B.lean) |
| VI | 14 | 注 6.3 | [`FirstBatch.VI.Sweep.remark63`](VI/SweepRational.lean) |
| VI | 14 | 注 6.4 | [`FirstBatch.VI.Sweep.remark64`](VI/SweepHierarchy.lean) |
| VI | 14 | 定理 6.1 的坐标双射 | [`FirstBatch.VI.Sweep.proposition4`](VI/SweepFirst.lean)<br>[`FirstBatch.VI.Coordinate.provenance`](VI/Coordinate.lean)<br>[`FirstBatch.VI.Coordinate.inverse_iff`](VI/Coordinate.lean)<br>[`FirstBatch.VI.Coordinate.query_bits`](VI/Coordinate.lean) |
| VI | 15 | 缩放条件的反例 | [`FirstBatch.VI.Dyadic.no_pair`](VI/Dyadic.lean) |
| VI | 16 | 注 6.6 | [`FirstBatch.VI.no_log_padding`](VI/InverseBarrier.lean) |
| VI | 17 | 注 6.9 | [`FirstBatch.VI.D.theorem52`](VI/DetSaturation.lean)<br>[`FirstBatch.VI.D.theorem65`](VI/DetHierarchy.lean)<br>[`FirstBatch.VI.D.corollary67`](VI/DetHierarchy.lean)<br>[`FirstBatch.VI.D.corollary68`](VI/DetHierarchy.lean) |
| VI | 18 | §6.5 | [`FirstBatch.VI.logarithmic_prefix`](VI/DetLog.lean) |
| VI | 20 | §8.2 双向输入头 | [`FirstBatch.VI.Textbook.TM.space`](VI/TwoWaySpace.lean)<br>[`FirstBatch.VI.Textbook.Shuttle.deliver`](VI/TwoWayRead.lean)<br>[`FirstBatch.VI.Textbook.Shuttle.simulate`](VI/TwoWaySimulation.lean)<br>[`FirstBatch.VI.Textbook.TM.compile_single`](VI/HeadCompile.lean)<br>[`FirstBatch.VI.Textbook.equivalence`](VI/TwoWayEquivalence.lean)<br>[`FirstBatch.VI.Textbook.corollary75`](VI/TwoWayEquivalence.lean)<br>[`FirstBatch.VI.Textbook.two_way`](VI/TwoWayEquivalence.lean)<br>[`FirstBatch.VI.Textbook.plain_corollary75`](VI/TwoWayEquivalence.lean)<br>[`FirstBatch.VI.Textbook.Shuttle.blind`](VI/TwoWayControl.lean) |
| VI | 22 | §9 | [`FirstBatch.VI.bounds_threshold`](VI/Threshold.lean)<br>[`FirstBatch.VI.before_threshold`](VI/Threshold.lean)<br>[`FirstBatch.VI.after_threshold`](VI/Threshold.lean) |
| VI | 24 | 附录 B | [`FirstBatch.VI.cor17_budget`](VI/Overlap.lean)<br>[`FirstBatch.VI.wide_finite`](VI/Overlap.lean)<br>[`FirstBatch.VI.entropy_value`](VI/Entropy.lean)<br>[`FirstBatch.VI.cutoff_size`](VI/Constants.lean)<br>[`FirstBatch.VI.cutoff_input`](VI/Constants.lean)<br>[`FirstBatch.VI.budget_ratio`](VI/Constants.lean) |
