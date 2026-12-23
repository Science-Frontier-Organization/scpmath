# 实验与种子 · Experiments and seeds

[目录 · Index](INDEX.md) · [操作说明 · Instructions](REVIEW.md) · [脚本映射 · Plan](checks.json)

共 41 项末版实验、一项恢复的区间交换实验及一项双向自动机检验。破折号表示结果没有报告随机种子，这些项目为固定检验或枚举。范围请核对源码。表中仅列部分输出字段。独立实验数量不能按引用次数累加。

The table lists 41 current tests, the recovered interval-exchange test and the two-way automata check. A dash indicates a fixed check or enumeration with no recorded seed. Consult the code for the tested range. Only selected fields are shown. Reuse of a test by several units does not multiply the evidence.

| 脚本 · Script | 记录 · Output | 种子 · Seed | 选列 · Fields | 单元 · Units |
| --- | --- | --- | --- | --- |
| [audit.py](source/scripts/audit.py) | [JSON](source/audit/results.json) | 612222026 | avoid, clone, cuts, gp | [6C-L](units/L.md) · [6C-N](units/N.md) · [6C-HI](units/HI.md) |
| [audit_adaptive.py](source/scripts/audit_adaptive.py) | [JSON](source/audit/adaptive_results.json) | 202612222138 | identity_tests, plane, search, small | [6C-AD](units/AD.md) |
| [audit_affine.py](source/scripts/audit_affine.py) | [JSON](source/audit/affine_results.json) | 202612221926 | trit_pairs, rank, all_input_checks | [6C-Q](units/Q.md) |
| [audit_assembly.py](source/scripts/audit_assembly.py) | [JSON](source/audit/assembly_results.json) | 202612222026 | J, C, full_width, tiny | [6C-A](units/A.md) · [6C-G](units/G.md) |
| [audit_average.py](source/scripts/audit_average.py) | [JSON](source/audit/average_results.json) | — | forests, sample, toeplitz_differences | [6C-O](units/O.md) |
| [audit_catalogues.py](source/scripts/audit_catalogues.py) | [JSON](source/audit/catalogues_results.json) | — | orbits, circuits, elementary_hyperedges | [6C-Y](units/Y.md) |
| [audit_chains.py](source/scripts/audit_chains.py) | [JSON](source/audit/chains_results.json) | 202612221234, 202612221235 | coloring, cuts, discrete, samples | [6C-D](units/D.md) |
| [audit_circulations.py](source/scripts/audit_circulations.py) | [JSON](source/audit/circulations_results.json) | — | coefficients, flow, structure | [6C-FL](units/FL.md) |
| [audit_conflict.py](source/scripts/audit_conflict.py) | [JSON](source/audit/conflict_results.json) | 202612221152 | dual, global_and_local, marked, splices | [6C-R](units/R.md) |
| [audit_coupling.py](source/scripts/audit_coupling.py) | [JSON](source/audit/coupling_results.json) | 202612221734 | statistics | [6C-D](units/D.md) |
| [audit_cut_capacity.py](source/scripts/audit_cut_capacity.py) | [JSON](source/audit/cut_capacity_results.json) | — | cut, join, multi | [6C-U](units/U.md) |
| [audit_cycles.py](source/scripts/audit_cycles.py) | [JSON](source/audit/cycles_results.json) | 202612222213 | minors, mobius_entries, semantic, skeletons | [6C-CY](units/CY.md) · [6C-PJ](units/PJ.md) |
| [audit_decompression.py](source/scripts/audit_decompression.py) | [JSON](source/audit/decompression_results.json) | — | cases, cyclic, records | [6C-E](units/E.md) |
| [audit_diagonal.py](source/scripts/audit_diagonal.py) | [JSON](source/audit/diagonal_results.json) | 202612222029 | late, projections, hidden | [6C-G](units/G.md) · [6C-K](units/K.md) |
| [audit_dual_dag.py](source/scripts/audit_dual_dag.py) | [JSON](source/audit/dual_dag_results.json) | 202612222219 | examples, signed_cnf | [6C-DG](units/DG.md) |
| [audit_finite_runs.py](source/scripts/audit_finite_runs.py) | [JSON](source/audit/finite_runs_results.json) | — | bracket_tests, codes, compiler, tapes | [6C-FR](units/FR.md) · [6C-UF](units/UF.md) |
| [audit_forcing.py](source/scripts/audit_forcing.py) | [JSON](source/audit/forcing_results.json) | 621422 | addresses, retained, walks | [6C-U](units/U.md) |
| [audit_interpolation.py](source/scripts/audit_interpolation.py) | [JSON](source/audit/interpolation_results.json) | — | core, lists, products | [6C-S](units/S.md) |
| [audit_intervals.py](source/scripts/audit_intervals.py) | [JSON](source/audit/intervals_results.json) | 202612221831 | Sf3, Sf10, long_strips | [6C-T](units/T.md) |
| [audit_linear.py](source/scripts/audit_linear.py) | [JSON](source/audit/linear_results.json) | 1222202609 | cut, hidden, subdivision, translation | [6C-L](units/L.md) · [6C-N](units/N.md) · [6C-P](units/P.md) |
| [audit_masks.py](source/scripts/audit_masks.py) | [JSON](source/audit/masks_results.json) | — | common_actual, one_side | [6C-Y](units/Y.md) |
| [audit_moments.py](source/scripts/audit_moments.py) | [JSON](source/audit/moments_results.json) | — | compare, large_compacted, large_relaxed | [6C-E](units/E.md) |
| [audit_monotone_once.py](source/scripts/audit_monotone_once.py) | [JSON](source/audit/monotone_once_results.json) | 6221536 | cyclic, omissions, product, rates | [6C-MO](units/MO.md) |
| [audit_once.py](source/scripts/audit_once.py) | [JSON](source/audit/once_results.json) | 6221500 | counting, extension, polynomial, splice | [6C-C](units/C.md) · [6C-CR](units/CR.md) |
| [audit_oneside.py](source/scripts/audit_oneside.py) | [JSON](source/audit/oneside_results.json) | 202612221932 | min_width, local, repair | [6C-J](units/J.md) |
| [audit_orbit.py](source/scripts/audit_orbit.py) | [JSON](source/audit/orbit_results.json) | — | escape, extremes, orbit, second | [6C-M](units/M.md) |
| [audit_private.py](source/scripts/audit_private.py) | [JSON](source/audit/private_results.json) | 202612221729 | arithmetic, masks, instances | [6C-A](units/A.md) |
| [audit_profiles.py](source/scripts/audit_profiles.py) | [JSON](source/audit/profiles_results.json) | 202612222149 | incidence_inequalities, recovered, unreduced_polynomials | [6C-W](units/W.md) |
| [audit_reuse.py](source/scripts/audit_reuse.py) | [JSON](source/audit/reuse_results.json) | 202612221633 | chain_flips, mass, parity, ruler | [6C-B](units/B.md) · [6C-H](units/H.md) · [6C-I](units/I.md) · [6C-RU](units/RU.md) |
| [audit_sampler.py](source/scripts/audit_sampler.py) | [JSON](source/audit/sampler_results.json) | 202612221307 | dags, deletions, insufficient_rejected, invalid_order_rejected | [6C-M](units/M.md) · [6C-P](units/P.md) |
| [audit_saturated.py](source/scripts/audit_saturated.py) | [JSON](source/audit/saturated_results.json) | — | layout, moments, posterior | [6C-M](units/M.md) |
| [audit_semantic.py](source/scripts/audit_semantic.py) | [JSON](source/audit/semantic_results.json) | 202612221108 | experiments, marking, restrictions | [6C-A](units/A.md) · [6C-G](units/G.md) · [6C-R](units/R.md) |
| [audit_shift.py](source/scripts/audit_shift.py) | [JSON](source/audit/shift_results.json) | 202612221700 | ranks, rates, three_ways, tiny | [6C-C](units/C.md) |
| [audit_stack.py](source/scripts/audit_stack.py) | [JSON](source/audit/stack_results.json) | 202612221331 | binary_evaluations, binary_transitions, coexisting_answers, deep_words | [6C-B](units/B.md) · [6C-H](units/H.md) · [6C-I](units/I.md) |
| [audit_stems.py](source/scripts/audit_stems.py) | [JSON](source/audit/stems_results.json) | 202612221758 | common_state, exception_cases, histograms, outer | [6C-V](units/V.md) |
| [audit_surface.py](source/scripts/audit_surface.py) | [JSON](source/audit/surface_results.json) | 202612221832 | Sf4_Sf5_Sf7_Sf8 | [6C-T](units/T.md) |
| [audit_topology.py](source/scripts/audit_topology.py) | [JSON](source/audit/topology_results.json) | — | enumerated list | [6C-E](units/E.md) |
| [audit_uniform.py](source/scripts/audit_uniform.py) | [JSON](source/audit/uniform_results.json) | 202612221204 | bip, counts, gen, larger | [6C-E](units/E.md) · [6C-O](units/O.md) |
| [audit_varieties.py](source/scripts/audit_varieties.py) | [JSON](source/audit/varieties_results.json) | — | histograms, matrices, projections | [6C-Z](units/Z.md) |
| [audit_wires.py](source/scripts/audit_wires.py) | [JSON](source/audit/wires_results.json) | — | extras, models, reverse, triangles | [6C-F](units/F.md) |
| [audit_xor.py](source/scripts/audit_xor.py) | [JSON](source/audit/xor_results.json) | 202612221852 | Xr, two_bit_covers, coordinated_pairs, Xc | [6C-J](units/J.md) · [6C-Q](units/Q.md) · [6C-X](units/X.md) |
| [1256/audit_intervals.py](history/1256/scripts/audit_intervals.py) | [JSON](history/1256/audit/intervals_results.json) | 202612221254 | binary_counterexample, dag, pebble, tables | [6C-A](units/A.md) · [6C-B](units/B.md) · [6C-H](units/H.md) |
| [check_tw.py](tools/check_tw.py) | [JSON](evidence/tw.json) | 202612222341 | full, binary, marks, transcripts | [6C-TW](units/TW.md) |


## 另八个示例 · Eight additional examples

完整运行时，核验器还会复算以下命令的输出并与 checks.json 中的字符数和摘要核对。手工执行时请从仓库根目录运行，按命令行环境给数组加引号。

The full runner also checks the output lengths and digests for these examples against checks.json. Run from the repository root. The array argument is quoted here for common shells.

~~~sh
python -I -B -X utf8 phase6/source/scripts/bkr_search.py 3 3
python -I -B -X utf8 phase6/source/scripts/chain_terms.py
python -I -B -X utf8 phase6/source/scripts/moment_tree.py 16 --compact --moment 2
python -I -B -X utf8 phase6/source/scripts/orbit_sampler.py "[[],[0],[0],[1,2]]" --seed 202612221307
python -I -B -X utf8 phase6/source/scripts/orbit_sampler.py "[[],[0],[0],[1,2]]" --unsaturated --sizes
python -I -B -X utf8 phase6/source/scripts/uniform.py bip 6 --count 2 --seed 202612221203
python -I -B -X utf8 phase6/source/scripts/uniform.py gen 12 --count 2 --seed 202612221203
python -I -B -X utf8 phase6/source/scripts/uniform.py odd 6 --count 2 --seed 202612221203
~~~
