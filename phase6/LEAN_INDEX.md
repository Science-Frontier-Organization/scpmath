# Index of written Lean theorems

[首页 · Home](README.md) · [目录 · Index](INDEX.md) · [版本与勘误 · Edition notes](EDITION.md)

This is a source index. See the [status report](FORMAL_SCOPE_EN.md) and the [complete graph](evidence/lean_graph.json) for the exact axiom and dependency conventions. P means propext, Q means Quot.sound and C means Classical.choice. A dash means the dependency query returned no axioms. These abbreviations apply only to the axiom column.

Line numbers start at 1. The named closure contains the theorem itself and all local written theorem statements reached via its type and proof, including paths through generated terms and definitions. A small closure need not be a short proof. Module imports and proof dependencies are different. Names of private lemmas are displayed in source notation. Compiler spellings are in the graph.

行号对应本版的原始文件。闭包数字包含自身，不能相加当成独立成果。表中私有引理以源码简名显示。

| File | Imports | Written | In-file queries |
|---|---|---:|---:|
| [Assembly](source/lean/Assembly.lean) | Optimum | 32 | 13 |
| [AssemblyRate](source/lean/AssemblyRate.lean) | Assembly | 20 | 5 |
| [Band](source/lean/Band.lean) | Std | 11 | 4 |
| [Binary](source/lean/Binary.lean) | Guard, Thrifty | 5 | 4 |
| [BlankSlot](source/lean/BlankSlot.lean) | Std | 4 | 3 |
| [Boolean](source/lean/Boolean.lean) | Explicit | 5 | 2 |
| [Bridge](source/lean/Bridge.lean) | EndToEnd | 9 | 5 |
| [Charges](source/lean/Charges.lean) | Packing | 9 | 5 |
| [Conflict](source/lean/Conflict.lean) | Std | 6 | 6 |
| [Cover](source/lean/Cover.lean) | Std | 6 | 2 |
| [Dag](source/lean/Dag.lean) | Rooted | 2 | 2 |
| [Disperser](source/lean/Disperser.lean) | Semantic, Stack, Guard | 15 | 3 |
| [Displace](source/lean/Displace.lean) | Std | 13 | 7 |
| [DualDag](source/lean/DualDag.lean) | Std | 13 | 8 |
| [Eight](source/lean/Eight.lean) | Signature | 17 | 5 |
| [EndToEnd](source/lean/EndToEnd.lean) | Family, Honest | 2 | 2 |
| [Explicit](source/lean/Explicit.lean) | Segments | 13 | 7 |
| [Family](source/lean/Family.lean) | Binary, Disperser | 19 | 5 |
| [FiniteRuns](source/lean/FiniteRuns.lean) | Std | 22 | 15 |
| [Frequency](source/lean/Frequency.lean) | Margin | 13 | 2 |
| [FullDag](source/lean/FullDag.lean) | Guess | 5 | 4 |
| [Guard](source/lean/Guard.lean) | Std | 13 | 10 |
| [Guess](source/lean/Guess.lean) | Dag | 9 | 3 |
| [History](source/lean/History.lean) | Charges | 6 | 4 |
| [Honest](source/lean/Honest.lean) | Binary | 11 | 3 |
| [LocalCount](source/lean/LocalCount.lean) | Semantic | 3 | 3 |
| [LocalPrice](source/lean/LocalPrice.lean) | Visits | 7 | 4 |
| [Margin](source/lean/Margin.lean) | Triangle, Wring | 19 | 5 |
| [Mix](source/lean/Mix.lean) | Frequency | 12 | 5 |
| [Nonvacuity](source/lean/Nonvacuity.lean) | Semantic | 11 | 4 |
| [Odd](source/lean/Odd.lean) | Std | 7 | 4 |
| [Optimum](source/lean/Optimum.lean) | History | 2 | 2 |
| [Packing](source/lean/Packing.lean) | LocalPrice | 7 | 4 |
| [Ports](source/lean/Ports.lean) | Boolean | 18 | 5 |
| [Projection](source/lean/Projection.lean) | Std | 14 | 11 |
| [Rates](source/lean/Rates.lean) | Signature, Volume | 10 | 5 |
| [Reach](source/lean/Reach.lean) | Std | 7 | 3 |
| [Rooted](source/lean/Rooted.lean) | Bridge | 7 | 4 |
| [Sandwich](source/lean/Sandwich.lean) | Std | 8 | 3 |
| [Seeds](source/lean/Seeds.lean) | Shift, Semantic | 15 | 2 |
| [Segments](source/lean/Segments.lean) | Windows, Rates | 11 | 5 |
| [Semantic](source/lean/Semantic.lean) | Std | 52 | 9 |
| [Shatter](source/lean/Shatter.lean) | Std | 15 | 4 |
| [Shift](source/lean/Shift.lean) | Std | 25 | 3 |
| [Signature](source/lean/Signature.lean) | Mix | 5 | 2 |
| [Stack](source/lean/Stack.lean) | Std | 13 | 3 |
| [TWWindow](formal/TWWindow.lean) | Semantic | 2 | 2 |
| [Thrifty](source/lean/Thrifty.lean) | Semantic, Stack | 26 | 10 |
| [Triangle](source/lean/Triangle.lean) | Semantic | 22 | 7 |
| [Visits](source/lean/Visits.lean) | Band, LocalCount, Disperser | 12 | 6 |
| [Volume](source/lean/Volume.lean) | Triangle | 17 | 6 |
| [Windows](source/lean/Windows.lean) | Seeds, Eight | 16 | 4 |
| [Wring](source/lean/Wring.lean) | Semantic | 9 | 3 |

## [Assembly](source/lean/Assembly.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 15 | Phase6B.Assembly.slot_count | public | — | 1 |
| 26 | Phase6B.Assembly.room | public | QP | 1 |
| 29 | Phase6B.Assembly.out_bounds | public | CQP | 2 |
| 35 | Phase6B.Assembly.allocation | public | QP | 1 |
| 64 | Phase6B.Assembly.ready_patch | public | CQP | 28 |
| 134 | Phase6B.Assembly.ready | public | CQP | 29 |
| 145 | Phase6B.Assembly.val | public | QP | 1 |
| 148 | Phase6B.Assembly.lo | public | QP | 2 |
| 149 | Phase6B.Assembly.hi | public | QP | 2 |
| 150 | Phase6B.Assembly.flag | public | QP | 4 |
| 162 | Phase6B.Assembly.table_step | public | QP | 2 |
| 168 | Phase6B.Assembly.generated | public | QP | 3 |
| 183 | Phase6B.Assembly.required | public | QP | 3 |
| 204 | Phase6B.Assembly.beneath | public | QP | 4 |
| 227 | Phase6B.Assembly.chunk_size | public | QP | 1 |
| 230 | Phase6B.Assembly.chunk_mem | public | CQP | 2 |
| 243 | Phase6B.Assembly.chunk_nd | public | CQP | 2 |
| 267 | Phase6B.Assembly.dimensions | public | QP | 2 |
| 272 | Phase6B.Assembly.chunk_left | public | QP | 1 |
| 275 | Phase6B.Assembly.chunk_right | public | QP | 1 |
| 278 | Phase6B.Assembly.tagged | public | QP | 2 |
| 283 | Phase6B.Assembly.owns | public | CQP | 4 |
| 303 | Phase6B.Assembly.legal | public | CQP | 9 |
| 308 | Phase6B.Assembly.cells_nd | public | CQP | 6 |
| 320 | Phase6B.Assembly.within | public | CQP | 5 |
| 329 | Phase6B.Assembly.lane | public | CQP | 6 |
| 376 | Phase6B.Assembly.link_patch | public | CQP | 33 |
| 407 | Phase6B.Assembly.network | public | CQP | 40 |
| 460 | Phase6B.Assembly.covers | public | CQP | 10 |
| 529 | Phase6B.Assembly.names | public | CQP | 3 |
| 533 | Phase6B.Assembly.nonzero | public | CQP | 6 |
| 540 | Phase6B.Assembly.assembly | public | CQP | 51 |

## [AssemblyRate](source/lean/AssemblyRate.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 14 | Phase6B.AssemblyRate.funding | public | CQP | 1 |
| 21 | Phase6B.AssemblyRate.cost_len | public | QP | 3 |
| 26 | Phase6B.AssemblyRate.step_min | public | — | 1 |
| 29 | Phase6B.AssemblyRate.factor_pos | public | QP | 1 |
| 35 | Phase6B.AssemblyRate.finite_bound | public | CQP | 151 |
| 67 | Phase6B.AssemblyRate.step_mono | public | CQP | 1 |
| 71 | Phase6B.AssemblyRate.first_crossing | public | CQP | 2 |
| 87 | Phase6B.AssemblyRate.select | public | CQP | 4 |
| 93 | Phase6B.AssemblyRate.height_bounds | public | CQP | 2 |
| 110 | Phase6B.AssemblyRate.log_ratio | public | QP | 1 |
| 122 | Phase6B.AssemblyRate.state_log | public | P | 1 |
| 130 | Phase6B.AssemblyRate.envelope | public | CQP | 5 |
| 150 | Phase6B.AssemblyRate.all_lengths | public | CQP | 160 |
| 170 | Phase6B.AssemblyRate.nd | public | QP | 1 |
| 176 | Phase6B.AssemblyRate.mem | public | P | 1 |
| 181 | Phase6B.AssemblyRate.log_mono | public | QP | 1 |
| 185 | Phase6B.AssemblyRate.log_double | public | QP | 1 |
| 193 | Phase6B.AssemblyRate.restore | public | QP | 3 |
| 209 | Phase6B.AssemblyRate.finite_universe | public | CQP | 166 |
| 226 | Phase6B.AssemblyRate.gen_lower | public | CQP | 167 |

## [Band](source/lean/Band.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 19 | Phase6B.Band.nest | public | — | 1 |
| 24 | Phase6B.Band.restrict | public | — | 1 |
| 30 | Phase6B.Band.lift | public | — | 2 |
| 38 | Phase6B.Band.earliest | public | CQP | 1 |
| 51 | Phase6B.Band.latest | public | CQP | 1 |
| 72 | Phase6B.Band.enlarge | public | CQP | 3 |
| 98 | Phase6B.Band.crop | public | QP | 1 |
| 110 | Phase6B.Band.high_case | public | CQP | 5 |
| 125 | Phase6B.Band.middle | public | CQP | 4 |
| 162 | Phase6B.Band.double | public | CQP | 9 |
| 202 | Phase6B.Band.leaf | public | CQP | 5 |

## [Binary](source/lean/Binary.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 45 | Phase6B.Binary.cells | public | CQP | 2 |
| 50 | Phase6B.Binary.paths | public | CQP | 3 |
| 68 | Phase6B.Binary.accepted_iff | public | CQP | 4 |
| 75 | Phase6B.Binary.lift_thrifty | public | CQP | 7 |
| 89 | Phase6B.Binary.exponential | public | CQP | 56 |

## [BlankSlot](source/lean/BlankSlot.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 12 | Phase6B.BlankSlot.plateau | public | CQP | 1 |
| 49 | Phase6B.BlankSlot.cap_tally | public | CQP | 1 |
| 56 | Phase6B.BlankSlot.ordered | public | CQP | 1 |
| 74 | Phase6B.BlankSlot.blank_slot | public | CQP | 4 |

## [Boolean](source/lean/Boolean.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 10 | Phase6B.Boolean.union_bound | public | CQP | 57 |
| 19 | Phase6B.Boolean.budget | public | QP | 1 |
| 55 | Phase6B.Boolean.rate_side | public | QP | 1 |
| 59 | Phase6B.Boolean.rate_count | public | QP | 1 |
| 68 | Phase6B.Boolean.exponential | public | CQP | 217 |

## [Bridge](source/lean/Bridge.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 22 | Phase6B.Bridge.empty_pattern | public | P | 1 |
| 32 | Phase6B.Bridge.moves | public | CQP | 2 |
| 52 | Phase6B.Bridge.transfer | public | CQP | 3 |
| 72 | Phase6B.Bridge.pos_cap | public | — | 1 |
| 75 | Phase6B.Bridge.positive | public | — | 2 |
| 77 | Phase6B.Bridge.locate | public | QP | 1 |
| 95 | Phase6B.Bridge.size_bound | public | QP | 1 |
| 102 | Phase6B.Bridge.rate | public | QP | 1 |
| 111 | Phase6B.Bridge.all_sizes | public | CQP | 127 |

## [Charges](source/lean/Charges.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 11 | Phase6B.Charges.decreasing | public | QP | 3 |
| 23 | Phase6B.Charges.smaller | public | QP | 4 |
| 29 | Phase6B.Charges.scale | public | QP | 3 |
| 41 | Phase6B.Charges.saving | public | QP | 4 |
| 53 | Phase6B.Charges.rate | public | QP | 6 |
| 66 | Phase6B.Charges.binomial | public | QP | 1 |
| 82 | Phase6B.Charges.constant | public | P | 1 |
| 90 | Phase6B.Charges.block_cost | public | CQP | 11 |
| 116 | Phase6B.Charges.budget | public | CQP | 32 |

## [Conflict](source/lean/Conflict.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 28 | Phase6B.Conflict.hit_iff | public | CQP | 1 |
| 48 | Phase6B.Conflict.global_iff | public | CQP | 2 |
| 60 | Phase6B.Conflict.private_guard | public | CQP | 2 |
| 106 | Phase6B.Conflict.Horn.productive | public | — | 1 |
| 117 | Phase6B.Conflict.Horn.eq_escape | public | CQP | 2 |
| 134 | Phase6B.Conflict.Horn.eq_exterior | public | QP | 1 |

## [Cover](source/lean/Cover.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 7 | Phase6B.Cover.upper | public | QP | 1 |
| 23 | Phase6B.Cover.lower | public | QP | 1 |
| 36 | Phase6B.Cover.decay | public | QP | 3 |
| 61 | Phase6B.Cover.heavy_step | public | QP | 1 |
| 68 | Phase6B.Cover.iterate | public | QP | 2 |
| 104 | Phase6B.Cover.common_hard_set | public | CQP | 6 |

## [Dag](source/lean/Dag.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 35 | Phase6B.Dag.evaluate | public | QP | 2 |
| 62 | Phase6B.Dag.unique | public | QP | 3 |

## [Disperser](source/lean/Disperser.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 19 | Phase6B.Disperser.vlen | public | P | 2 |
| 28 | Phase6B.Disperser.vmem | public | CQP | 1 |
| 43 | Phase6B.Disperser.fits_upd | public | QP | 1 |
| 57 | Phase6B.Disperser.select_map | public | CQP | 2 |
| 65 | Phase6B.Disperser.restrict_vectors | public | CQP | 4 |
| 90 | Phase6B.Disperser.filter_power | public | CQP | 5 |
| 99 | Phase6B.Disperser.shrink | public | CQP | 5 |
| 116 | Phase6B.Disperser.card_len | public | CQP | 2 |
| 127 | Phase6B.Disperser.mask | public | CQP | 2 |
| 137 | Phase6B.Disperser.card_eq | public | CQP | 1 |
| 144 | Phase6B.Disperser.escape_factor | public | P | 1 |
| 156 | Phase6B.Disperser.few | public | CQP | 11 |
| 170 | Phase6B.Disperser.bad_bound | public | CQP | 13 |
| 193 | Phase6B.Disperser.uncovered | public | CQP | 5 |
| 216 | Phase6B.Disperser.disperser | public | CQP | 23 |

## [Displace](source/lean/Displace.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 20 | Phase6B.Displace.Short.sub | public | — | 1 |
| 24 | Phase6B.Displace.first | public | CQP | 1 |
| 34 | Phase6B.Displace.lastAt | public | CQP | 1 |
| 54 | Phase6B.Displace.afterAt | public | CQP | 2 |
| 59 | Phase6B.Displace.beforeAt | public | CQP | 2 |
| 64 | Phase6B.Displace.trim | public | CQP | 5 |
| 102 | Phase6B.Displace.threshold | public | CQP | 4 |
| 163 | Phase6B.Displace.reserveDone | public | — | 1 |
| 168 | Phase6B.Displace.reduce | public | CQP | 7 |
| 214 | Phase6B.Displace.leafDone | public | CQP | 9 |
| 228 | Phase6B.Displace.forkDone | public | CQP | 9 |
| 277 | Phase6B.Displace.displacement | public | CQP | 12 |
| 283 | Phase6B.Displace.rootCharge | public | CQP | 13 |

## [DualDag](source/lean/DualDag.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 23 | Phase6B.DualDag.diff_mono | public | CQP | 1 |
| 59 | Phase6B.DualDag.diff_add | public | QP | 1 |
| 75 | Phase6B.DualDag.extract | public | CQP | 3 |
| 109 | Phase6B.DualDag.magnitude_two | public | — | 1 |
| 119 | Phase6B.DualDag.values | public | — | 1 |
| 131 | Phase6B.DualDag.no_join | public | QP | 2 |
| 174 | Phase6B.DualDag.nonunit | public | CQP | 5 |
| 178 | Phase6B.DualDag.no_join_poly | public | CQP | 6 |
| 200 | Phase6B.DualDag.concat | public | P | 1 |
| 208 | Phase6B.DualDag.signed_eq | public | QP | 1 |
| 217 | Phase6B.DualDag.missVar_eq | public | QP | 3 |
| 227 | Phase6B.DualDag.realizes | public | CQP | 4 |
| 238 | Phase6B.DualDag.certificates | public | CQP | 13 |

## [Eight](source/lean/Eight.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 29 | Phase6B.Eight.exchange | public | CQP | 1 |
| 39 | Phase6B.Eight.link | public | CQP | 1 |
| 76 | Phase6B.Eight.all_steps | public | CQP | 2 |
| 93 | Phase6B.Eight.all_mix | public | CQP | 4 |
| 117 | Phase6B.Eight.piece | public | CQP | 5 |
| 125 | Phase6B.Eight.trim | public | CQP | 1 |
| 143 | Phase6B.Eight.zones_apart | public | — | 1 |
| 151 | Phase6B.Eight.val3 | private | P | 1 |
| 152 | Phase6B.Eight.val4 | private | P | 1 |
| 153 | Phase6B.Eight.val5 | private | P | 1 |
| 154 | Phase6B.Eight.val6 | private | P | 1 |
| 155 | Phase6B.Eight.val7 | private | P | 1 |
| 180 | Phase6B.Eight.logs_len | public | P | 2 |
| 187 | Phase6B.Eight.logs_mem | public | QP | 1 |
| 198 | Phase6B.Eight.record_eq | public | QP | 1 |
| 208 | Phase6B.Eight.one_record | public | CQP | 105 |
| 235 | Phase6B.Eight.scheduled_bound | public | CQP | 108 |

## [EndToEnd](source/lean/EndToEnd.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 11 | Phase6B.EndToEnd.one_bit | public | CQP | 3 |
| 17 | Phase6B.EndToEnd.separation | public | CQP | 118 |

## [Explicit](source/lean/Explicit.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 37 | Phase6B.Explicit.seal_eq | public | P | 1 |
| 42 | Phase6B.Explicit.target_eq | public | P | 2 |
| 45 | Phase6B.Explicit.reconstruct | public | QP | 1 |
| 63 | Phase6B.Explicit.lift | public | CQP | 1 |
| 77 | Phase6B.Explicit.restrict_sound | public | CQP | 4 |
| 87 | Phase6B.Explicit.project | public | — | 1 |
| 103 | Phase6B.Explicit.from_full | public | QP | 1 |
| 123 | Phase6B.Explicit.restrict_good | public | — | 2 |
| 142 | Phase6B.Explicit.positive_iff | public | CQP | 8 |
| 156 | Phase6B.Explicit.positive_nd | public | CQP | 7 |
| 176 | Phase6B.Explicit.positive_count | public | CQP | 29 |
| 191 | Phase6B.Explicit.class_len | public | CQP | 15 |
| 223 | Phase6B.Explicit.finite_bound | public | CQP | 171 |

## [Family](source/lean/Family.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 35 | Phase6B.Family.point_of | public | QP | 1 |
| 42 | Phase6B.Family.fst | public | QP | 1 |
| 43 | Phase6B.Family.snd | public | QP | 1 |
| 45 | Phase6B.Family.dist | public | QP | 2 |
| 50 | Phase6B.Family.not_root | public | QP | 2 |
| 57 | Phase6B.Family.par_step | public | QP | 3 |
| 63 | Phase6B.Family.collect | public | QP | 3 |
| 69 | Phase6B.Family.bound | public | QP | 1 |
| 78 | Phase6B.Family.low | public | QP | 2 |
| 81 | Phase6B.Family.high | public | QP | 3 |
| 84 | Phase6B.Family.ordered | public | QP | 8 |
| 121 | Phase6B.Family.ancestors | public | QP | 6 |
| 164 | Phase6B.Family.expansion | public | CQP | 5 |
| 185 | Phase6B.Family.node_count | public | P | 2 |
| 192 | Phase6B.Family.node_mem | public | QP | 1 |
| 200 | Phase6B.Family.cap_mono | public | QP | 1 |
| 206 | Phase6B.Family.gate_count | public | QP | 7 |
| 217 | Phase6B.Family.all_gates | public | QP | 3 |
| 220 | Phase6B.Family.finite_binary | public | CQP | 102 |

## [FiniteRuns](source/lean/FiniteRuns.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 11 | Phase6B.FiniteRuns.pigeon | public | CQP | 1 |
| 41 | Phase6B.FiniteRuns.first_up | public | CQP | 1 |
| 63 | Phase6B.FiniteRuns.pos_piece | public | CQP | 3 |
| 98 | Phase6B.FiniteRuns.separate_up | public | CQP | 2 |
| 120 | Phase6B.FiniteRuns.flip_step | public | CQP | 1 |
| 127 | Phase6B.FiniteRuns.separate_down | public | CQP | 4 |
| 155 | Phase6B.FiniteRuns.copies | public | CQP | 1 |
| 165 | Phase6B.FiniteRuns.cancel | public | CQP | 2 |
| 174 | Phase6B.FiniteRuns.stretch | public | CQP | 2 |
| 196 | Phase6B.FiniteRuns.signed_to_zero | public | CQP | 4 |
| 229 | Phase6B.FiniteRuns.not_back | public | CQP | 5 |
| 245 | Phase6B.FiniteRuns.turning | public | CQP | 12 |
| 267 | Phase6B.FiniteRuns.pack_lt | public | QP | 1 |
| 272 | Phase6B.FiniteRuns.unpack | public | QP | 2 |
| 297 | Phase6B.FiniteRuns.route_cat | public | — | 1 |
| 303 | Phase6B.FiniteRuns.route_of_interval | public | QP | 1 |
| 326 | Phase6B.FiniteRuns.splice | public | CQP | 2 |
| 340 | Phase6B.FiniteRuns.record_bound | public | CQP | 6 |
| 382 | Phase6B.FiniteRuns.touched | public | CQP | 2 |
| 406 | Phase6B.FiniteRuns.visit_record | public | QP | 2 |
| 460 | Phase6B.FiniteRuns.sample_record | public | CQP | 18 |
| 485 | Phase6B.FiniteRuns.periodic_bound | public | CQP | 22 |

## [Frequency](source/lean/Frequency.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 15 | Phase6B.Frequency.images_mem | public | CQP | 3 |
| 20 | Phase6B.Frequency.images_nd | public | CQP | 3 |
| 23 | Phase6B.Frequency.occurrence | public | CQP | 4 |
| 29 | Phase6B.Frequency.prod_len | public | P | 2 |
| 32 | Phase6B.Frequency.prod_mem | public | QP | 1 |
| 36 | Phase6B.Frequency.count_by_tags | public | CQP | 7 |
| 49 | Phase6B.Frequency.cube_size | public | CQP | 10 |
| 61 | Phase6B.Frequency.bucket_mem | public | CQP | 2 |
| 70 | Phase6B.Frequency.large_covers | public | CQP | 6 |
| 74 | Phase6B.Frequency.lower_flat | public | P | 1 |
| 84 | Phase6B.Frequency.large_count | public | CQP | 10 |
| 106 | Phase6B.Frequency.arith_tail | public | QP | 1 |
| 125 | Phase6B.Frequency.small_count | public | CQP | 42 |

## [FullDag](source/lean/FullDag.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 16 | Phase6B.FullDag.proper | public | QP | 11 |
| 26 | Phase6B.FullDag.runs | public | CQP | 1 |
| 45 | Phase6B.FullDag.reduce | public | CQP | 10 |
| 73 | Phase6B.FullDag.fixed | public | CQP | 120 |
| 84 | Phase6B.FullDag.all_sizes | public | CQP | 136 |

## [Guard](source/lean/Guard.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 16 | Phase6B.Guard.pattern_count | public | QP | 1 |
| 26 | Phase6B.Guard.pattern_exists | public | CQP | 1 |
| 101 | Phase6B.Guard.out | public | CQP | 2 |
| 104 | Phase6B.Guard.indegree | public | P | 1 |
| 110 | Phase6B.Guard.step_take | public | CQP | 1 |
| 115 | Phase6B.Guard.evaluates | public | CQP | 4 |
| 159 | Phase6B.Guard.depends | public | CQP | 1 |
| 188 | Phase6B.Guard.existing | public | P | 1 |
| 191 | Phase6B.Guard.earlier | public | QP | 2 |
| 225 | Phase6B.Guard.block_size | public | QP | 2 |
| 239 | Phase6B.Guard.in_block | public | QP | 1 |
| 264 | Phase6B.Guard.cell | public | CQP | 1 |
| 273 | Phase6B.Guard.guard_true | public | CQP | 1 |

## [Guess](source/lean/Guess.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 14 | Phase6B.Guess.first | public | — | 1 |
| 27 | Phase6B.Guess.finite | public | QP | 1 |
| 36 | Phase6B.Guess.join | public | CQP | 1 |
| 42 | Phase6B.Guess.invariant | public | CQP | 1 |
| 66 | Phase6B.Guess.solve_path | public | CQP | 2 |
| 71 | Phase6B.Guess.finish | public | CQP | 2 |
| 89 | Phase6B.Guess.correct | public | CQP | 9 |
| 107 | Phase6B.Guess.honest | public | CQP | 7 |
| 116 | Phase6B.Guess.nonempty | public | CQP | 13 |

## [History](source/lean/History.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 23 | Phase6B.History.back | public | CQP | 2 |
| 31 | Phase6B.History.seen | public | CQP | 3 |
| 37 | Phase6B.History.terminal | public | CQP | 2 |
| 65 | Phase6B.History.prepend | public | QP | 1 |
| 84 | Phase6B.History.run_aux | public | CQP | 9 |
| 127 | Phase6B.History.account | public | CQP | 55 |

## [Honest](source/lean/Honest.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 25 | Phase6B.Honest.step | public | CQP | 1 |
| 30 | Phase6B.Honest.fixed | public | CQP | 2 |
| 35 | Phase6B.Honest.preserve | public | CQP | 2 |
| 50 | Phase6B.Honest.correct_guess | public | CQP | 3 |
| 56 | Phase6B.Honest.sound | public | CQP | 5 |
| 61 | Phase6B.Honest.append | public | CQP | 1 |
| 67 | Phase6B.Honest.all_honest | public | CQP | 6 |
| 78 | Phase6B.Honest.finish | public | CQP | 2 |
| 101 | Phase6B.Honest.complete | public | CQP | 9 |
| 110 | Phase6B.Honest.cube_all | public | CQP | 2 |
| 136 | Phase6B.Honest.nonempty | public | CQP | 14 |

## [LocalCount](source/lean/LocalCount.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 14 | Phase6B.LocalCount.weighted_cover | public | CQP | 4 |
| 51 | Phase6B.LocalCount.local_occupancy | public | CQP | 19 |
| 91 | Phase6B.LocalCount.dense_side | public | CQP | 1 |

## [LocalPrice](source/lean/LocalPrice.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 31 | Phase6B.LocalPrice.facts | public | CQP | 1 |
| 40 | Phase6B.LocalPrice.inactive | public | CQP | 1 |
| 49 | Phase6B.LocalPrice.original | public | CQP | 19 |
| 94 | Phase6B.LocalPrice.source | public | CQP | 13 |
| 103 | Phase6B.LocalPrice.bridge | public | CQP | 13 |
| 112 | Phase6B.LocalPrice.interval | public | CQP | 30 |
| 140 | Phase6B.LocalPrice.peak | public | CQP | 31 |

## [Margin](source/lean/Margin.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 14 | Phase6B.Margin.cnt_cons | public | CQP | 2 |
| 20 | Phase6B.Margin.cnt_mono | public | CQP | 3 |
| 31 | Phase6B.Margin.cnt_or | public | CQP | 3 |
| 43 | Phase6B.Margin.tot_cons | public | P | 1 |
| 46 | Phase6B.Margin.tot_linear | public | QP | 2 |
| 52 | Phase6B.Margin.tot_ind | public | CQP | 4 |
| 58 | Phase6B.Margin.double_count | public | CQP | 6 |
| 76 | Phase6B.Margin.tot_le | public | P | 2 |
| 86 | Phase6B.Margin.mark | public | CQP | 4 |
| 104 | Phase6B.Margin.many_near | public | CQP | 9 |
| 138 | Phase6B.Margin.tagged_bound | public | CQP | 7 |
| 158 | Phase6B.Margin.near_cap | public | CQP | 21 |
| 211 | Phase6B.Margin.few_bad | public | CQP | 30 |
| 247 | Phase6B.Margin.cover3 | public | CQP | 3 |
| 263 | Phase6B.Margin.union_count | public | CQP | 4 |
| 269 | Phase6B.Margin.rich | public | CQP | 34 |
| 296 | Phase6B.Margin.cap_sub | public | CQP | 1 |
| 302 | Phase6B.Margin.apart_sub | public | — | 1 |
| 306 | Phase6B.Margin.partition_count | public | CQP | 46 |

## [Mix](source/lean/Mix.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 26 | Phase6B.Mix.miss_impossible | public | CQP | 1 |
| 47 | Phase6B.Mix.tag_unique | public | CQP | 2 |
| 62 | Phase6B.Mix.private_tag | public | CQP | 7 |
| 105 | Phase6B.Mix.values_mem | public | CQP | 7 |
| 109 | Phase6B.Mix.projection | public | QP | 1 |
| 113 | Phase6B.Mix.complement_inj | public | CQP | 13 |
| 136 | Phase6B.Mix.small_values | public | CQP | 18 |
| 179 | Phase6B.Mix.shrink_tag | public | CQP | 10 |
| 197 | Phase6B.Mix.budget_short | public | QP | 2 |
| 203 | Phase6B.Mix.bits_recover | public | CQP | 1 |
| 212 | Phase6B.Mix.half_images | public | CQP | 34 |
| 259 | Phase6B.Mix.halves_cap | public | CQP | 35 |

## [Nonvacuity](source/lean/Nonvacuity.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 17 | Phase6B.Nonvacuity.invariant | public | — | 1 |
| 35 | Phase6B.Nonvacuity.sound | public | — | 2 |
| 39 | Phase6B.Nonvacuity.incremental | public | CQP | 6 |
| 44 | Phase6B.Nonvacuity.progress | public | CQP | 1 |
| 70 | Phase6B.Nonvacuity.complete | public | CQP | 2 |
| 79 | Phase6B.Nonvacuity.enum_len | public | QP | 1 |
| 86 | Phase6B.Nonvacuity.enum_all | public | CQP | 1 |
| 110 | Phase6B.Nonvacuity.finite_program | public | CQP | 12 |
| 126 | Phase6B.Nonvacuity.small_gen | public | — | 1 |
| 129 | Phase6B.Nonvacuity.small_hard | public | QP | 1 |
| 146 | Phase6B.Nonvacuity.example_bound | public | CQP | 55 |

## [Odd](source/lean/Odd.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 12 | Phase6B.Odd.trans | public | — | 1 |
| 17 | Phase6B.Odd.project | public | — | 1 |
| 27 | Phase6B.Odd.lift | public | — | 2 |
| 38 | Phase6B.Odd.compressed | public | — | 4 |
| 44 | Phase6B.Odd.odd_sizes | public | QP | 1 |
| 54 | Phase6B.Odd.even_padding | public | QP | 1 |
| 58 | Phase6B.Odd.survives | public | — | 1 |

## [Optimum](source/lean/Optimum.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 15 | Phase6B.Optimum.compatible_iff | public | CQP | 5 |
| 41 | Phase6B.Optimum.optimal | public | CQP | 97 |

## [Packing](source/lean/Packing.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 27 | Phase6B.Packing.masks_length | public | CQP | 2 |
| 32 | Phase6B.Packing.chosen | public | CQP | 2 |
| 41 | Phase6B.Packing.thin | public | CQP | 2 |
| 52 | Phase6B.Packing.selection | public | CQP | 1 |
| 55 | Phase6B.Packing.incidence | public | CQP | 3 |
| 87 | Phase6B.Packing.space | public | QP | 1 |
| 101 | Phase6B.Packing.extract | public | CQP | 8 |

## [Ports](source/lean/Ports.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 19 | Phase6B.Ports.len_rows | public | P | 2 |
| 23 | Phase6B.Ports.total_bits | public | QP | 3 |
| 29 | Phase6B.Ports.rows_mem | public | QP | 2 |
| 39 | Phase6B.Ports.full | public | QP | 3 |
| 42 | Phase6B.Ports.rows_nd | public | QP | 3 |
| 52 | Phase6B.Ports.distinct | public | QP | 6 |
| 72 | Phase6B.Ports.parity_append | public | P | 1 |
| 80 | Phase6B.Ports.parity_map | public | — | 1 |
| 88 | Phase6B.Ports.parity_flat | public | P | 2 |
| 96 | Phase6B.Ports.total_parity | public | QP | 4 |
| 112 | Phase6B.Ports.sensitive | public | QP | 14 |
| 121 | Phase6B.Ports.progression | public | P | 1 |
| 126 | Phase6B.Ports.step_pos | public | — | 1 |
| 130 | Phase6B.Ports.choose_size | public | QP | 3 |
| 147 | Phase6B.Ports.inhabited | public | CQP | 31 |
| 154 | Phase6B.Ports.unscheduled | public | CQP | 218 |
| 162 | Phase6B.Ports.semantic_lower | public | CQP | 224 |
| 184 | Phase6B.Ports.all_lengths | public | CQP | 238 |

## [Projection](source/lean/Projection.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 24 | Phase6B.Project.reveal | public | — | 1 |
| 33 | Phase6B.Project.live_sound | public | — | 1 |
| 42 | Phase6B.Project.selected_neg_zero | public | — | 1 |
| 46 | Phase6B.Project.repair | public | — | 2 |
| 58 | Phase6B.Project.monotone_projected | public | — | 1 |
| 66 | Phase6B.Project.local_sound | public | — | 2 |
| 73 | Phase6B.Project.sound | public | — | 2 |
| 91 | Phase6B.Project.shift | public | QP | 1 |
| 98 | Phase6B.Project.sum_app | public | P | 1 |
| 103 | Phase6B.Project.count_row | public | CQP | 3 |
| 116 | Phase6B.Project.totals | public | CQP | 4 |
| 131 | Phase6B.Project.markov | public | QP | 1 |
| 140 | Phase6B.Project.half_survive | public | CQP | 6 |
| 154 | Phase6B.Project.basic | public | CQP | 6 |

## [Rates](source/lean/Rates.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 24 | Phase6B.Rates.reduce_exp | public | P | 1 |
| 28 | Phase6B.Rates.reduce_tail | public | QP | 2 |
| 46 | Phase6B.Rates.ready | public | QP | 17 |
| 54 | Phase6B.Rates.boundB | public | QP | 11 |
| 65 | Phase6B.Rates.threshold_aux | public | QP | 16 |
| 83 | Phase6B.Rates.u_est | public | P | 1 |
| 94 | Phase6B.Rates.recover | public | QP | 1 |
| 98 | Phase6B.Rates.gain | public | QP | 5 |
| 113 | Phase6B.Rates.valid | public | QP | 26 |
| 135 | Phase6B.Rates.final_rate | public | QP | 2 |

## [Reach](source/lean/Reach.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 35 | Phase6B.Clone.lift_gen | public | — | 1 |
| 45 | Phase6B.Clone.lower_gen | public | — | 1 |
| 54 | Phase6B.Clone.self_embedding | public | — | 3 |
| 58 | Phase6B.Clone.pad_impossible | public | — | 2 |
| 96 | Phase6B.Pack.lower | public | — | 1 |
| 110 | Phase6B.Pack.upper | public | — | 1 |
| 119 | Phase6B.Pack.pack_correct | public | — | 3 |

## [Rooted](source/lean/Rooted.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 14 | Phase6B.Rooted.no_duplicates | public | P | 1 |
| 20 | Phase6B.Rooted.backward | public | — | 1 |
| 26 | Phase6B.Rooted.at_index | public | P | 1 |
| 31 | Phase6B.Rooted.all_connected | public | P | 4 |
| 64 | Phase6B.Rooted.trim | public | CQP | 8 |
| 84 | Phase6B.Rooted.finite_max | public | QP | 1 |
| 97 | Phase6B.Rooted.levels | public | QP | 4 |

## [Sandwich](source/lean/Sandwich.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 10 | Phase6B.Sandwich.minimal | public | CQP | 1 |
| 49 | Phase6B.Sandwich.div_refl | public | — | 1 |
| 51 | Phase6B.Sandwich.div_trans | public | — | 1 |
| 58 | Phase6B.Sandwich.sand_div | public | — | 1 |
| 61 | Phase6B.Sandwich.small | public | CQP | 5 |
| 71 | Phase6B.Sandwich.stable | public | CQP | 2 |
| 84 | Phase6B.Sandwich.comparable | public | CQP | 3 |
| 103 | Phase6B.Sandwich.equalize | public | CQP | 8 |

## [Seeds](source/lean/Seeds.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 14 | Phase6B.Seeds.prepend_inj | public | QP | 1 |
| 25 | Phase6B.Seeds.tuples_length | public | P | 2 |
| 32 | Phase6B.Seeds.tuples_mem | public | QP | 1 |
| 46 | Phase6B.Seeds.tuples_nd | public | QP | 3 |
| 61 | Phase6B.Seeds.bit_len | public | P | 3 |
| 62 | Phase6B.Seeds.bit_mem | public | QP | 2 |
| 64 | Phase6B.Seeds.bit_nd | public | QP | 4 |
| 68 | Phase6B.Seeds.seed_len | public | P | 4 |
| 71 | Phase6B.Seeds.seed_mem | public | QP | 3 |
| 72 | Phase6B.Seeds.seed_nd | public | QP | 5 |
| 75 | Phase6B.Seeds.assign_get | public | CQP | 1 |
| 95 | Phase6B.Seeds.count_fibers | public | CQP | 6 |
| 126 | Phase6B.Seeds.log_eq | public | Q | 1 |
| 139 | Phase6B.Seeds.translate | public | CQP | 18 |
| 171 | Phase6B.Seeds.all_zero_count | public | CQP | 44 |

## [Segments](source/lean/Segments.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 25 | Phase6B.Segments.to_walk | public | CQP | 1 |
| 38 | Phase6B.Segments.covers | public | CQP | 3 |
| 54 | Phase6B.Segments.chop | public | P | 1 |
| 75 | Phase6B.Segments.divide | public | QP | 2 |
| 109 | Phase6B.Segments.disjoint_pieces | public | QP | 1 |
| 118 | Phase6B.Segments.unique_piece | public | QP | 2 |
| 128 | Phase6B.Segments.cap_total | public | QP | 1 |
| 137 | Phase6B.Segments.used | public | QP | 1 |
| 147 | Phase6B.Segments.schedule | public | CQP | 13 |
| 184 | Phase6B.Segments.no_repeat_bound | public | CQP | 145 |
| 201 | Phase6B.Segments.explicit_slice | public | CQP | 158 |

## [Semantic](source/lean/Semantic.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 43 | Phase6B.Semantic.image_closed | public | — | 1 |
| 59 | Phase6B.Semantic.snoc | public | — | 1 |
| 66 | Phase6B.Semantic.pull | public | — | 3 |
| 77 | Phase6B.Semantic.reach_next | public | — | 1 |
| 85 | Phase6B.Semantic.put_mem | public | P | 1 |
| 91 | Phase6B.Semantic.put_nd | public | P | 1 |
| 101 | Phase6B.Semantic.need_nd | public | P | 2 |
| 108 | Phase6B.Semantic.need_step | public | CQP | 4 |
| 119 | Phase6B.Semantic.ban_closed | public | CQP | 1 |
| 127 | Phase6B.Semantic.ban_step | public | CQP | 1 |
| 133 | Phase6B.Semantic.ban_not_needed | public | CQP | 7 |
| 158 | Phase6B.Semantic.list_bound | public | CQP | 1 |
| 183 | Phase6B.Semantic.enough_headroom | public | CQP | 1 |
| 189 | Phase6B.Semantic.cut_high_aux | public | CQP | 11 |
| 228 | Phase6B.Semantic.cut_high | public | CQP | 15 |
| 253 | Phase6B.Semantic.common_name | public | CQP | 7 |
| 301 | Phase6B.Semantic.sel_mem | public | CQP | 1 |
| 304 | Phase6B.Semantic.sel_nd | public | CQP | 1 |
| 307 | Phase6B.Semantic.sel_cons | public | CQP | 1 |
| 311 | Phase6B.Semantic.split_len | public | CQP | 2 |
| 321 | Phase6B.Semantic.cover_len | public | CQP | 4 |
| 356 | Phase6B.Semantic.at_most_one | public | CQP | 1 |
| 373 | Phase6B.Semantic.factorial_bound | public | CQP | 14 |
| 428 | Phase6B.Semantic.picks_len | public | P | 1 |
| 437 | Phase6B.Semantic.picks_good | public | QP | 1 |
| 461 | Phase6B.Semantic.picks_find | public | CQP | 1 |
| 497 | Phase6B.Semantic.count_outside | public | CQP | 15 |
| 532 | Phase6B.Semantic.rest_len | public | CQP | 6 |
| 544 | Phase6B.Semantic.finite_occupancy | public | CQP | 29 |
| 614 | Phase6B.Semantic.block_nd | public | QP | 1 |
| 633 | Phase6B.Semantic.block_len | public | P | 1 |
| 649 | Phase6B.Semantic.assign_len | public | CQP | 2 |
| 659 | Phase6B.Semantic.off_assign | public | CQP | 1 |
| 668 | Phase6B.Semantic.assign_nd | public | CQP | 3 |
| 683 | Phase6B.Semantic.assign_range | public | CQP | 2 |
| 697 | Phase6B.Semantic.assign_inj_on | public | CQP | 3 |
| 717 | Phase6B.Semantic.all_inj | public | CQP | 4 |
| 740 | Phase6B.Semantic.some_lift | public | CQP | 1 |
| 761 | Phase6B.Semantic.fall_add | public | P | 1 |
| 769 | Phase6B.Semantic.fall_last | public | P | 2 |
| 772 | Phase6B.Semantic.fall_pos | public | QP | 3 |
| 779 | Phase6B.Semantic.choose_mul_fac | public | QP | 3 |
| 811 | Phase6B.Semantic.fall_twice | public | QP | 1 |
| 821 | Phase6B.Semantic.state_arithmetic | public | QP | 6 |
| 838 | Phase6B.Semantic.states_exponential | public | CQP | 45 |
| 893 | Phase6B.Semantic.record | public | — | 2 |
| 901 | Phase6B.Semantic.replay | public | — | 1 |
| 912 | Phase6B.Semantic.prefix_equivalence | public | CQP | 4 |
| 943 | Phase6B.Semantic.distinct_mem | public | P | 2 |
| 948 | Phase6B.Semantic.distinct_nd | public | P | 2 |
| 953 | Phase6B.Semantic.strip_mark | public | CQP | 6 |
| 974 | Phase6B.Semantic.gkm_bound | public | CQP | 52 |

## [Shatter](source/lean/Shatter.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 32 | Phase6B.Shatter.ignore_head | public | P | 1 |
| 39 | Phase6B.Shatter.keep_head | public | P | 1 |
| 48 | Phase6B.Shatter.bit_mono | public | CQP | 1 |
| 60 | Phase6B.Shatter.sum_mono | public | P | 1 |
| 66 | Phase6B.Shatter.total_mono | public | P | 2 |
| 76 | Phase6B.Shatter.sum_linear | public | QP | 1 |
| 84 | Phase6B.Shatter.total_linear | public | QP | 2 |
| 96 | Phase6B.Shatter.support_count | public | CQP | 1 |
| 117 | Phase6B.Shatter.one_fibre | public | CQP | 2 |
| 144 | Phase6B.Shatter.split_card | public | CQP | 7 |
| 158 | Phase6B.Shatter.mass_mono | public | CQP | 2 |
| 167 | Phase6B.Shatter.all_mass | public | CQP | 1 |
| 173 | Phase6B.Shatter.weighted | public | CQP | 12 |
| 188 | Phase6B.Shatter.one_sided | public | CQP | 13 |
| 193 | Phase6B.Shatter.recover | public | — | 1 |

## [Shift](source/lean/Shift.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 18 | Phase6B.Shift.zero_add | public | QP | 1 |
| 19 | Phase6B.Shift.add_zero | public | QP | 1 |
| 20 | Phase6B.Shift.cancel | public | QP | 1 |
| 21 | Phase6B.Shift.cancel' | public | QP | 1 |
| 25 | Phase6B.Shift.swap4 | public | Q | 1 |
| 36 | Phase6B.Shift.act_nil | public | QP | 2 |
| 41 | Phase6B.Shift.act_plus | public | QP | 3 |
| 54 | Phase6B.Shift.act_xor | public | QP | 3 |
| 66 | Phase6B.Shift.act_move | public | Q | 1 |
| 76 | Phase6B.Shift.act_times | public | QP | 3 |
| 84 | Phase6B.Shift.act_comm | public | QP | 8 |
| 90 | Phase6B.Shift.uses | public | QP | 1 |
| 105 | Phase6B.Shift.back_solves | public | QP | 2 |
| 117 | Phase6B.Shift.onto | public | QP | 4 |
| 132 | Phase6B.Shift.distinct_onto | public | CQP | 8 |
| 158 | Phase6B.Shift.degree | public | P | 1 |
| 164 | Phase6B.Shift.reorder | public | Q | 1 |
| 177 | Phase6B.Shift.eval_join | public | QP | 11 |
| 188 | Phase6B.Shift.interpolate | public | CQP | 19 |
| 213 | Phase6B.Shift.cut_pad | public | QP | 1 |
| 217 | Phase6B.Shift.finite_part | public | QP | 2 |
| 240 | Phase6B.Shift.finite_interpolation | public | CQP | 22 |
| 262 | Phase6B.Shift.horner_add | public | CQP | 4 |
| 290 | Phase6B.Shift.sample_add | public | CQP | 5 |
| 301 | Phase6B.Shift.combine_cancel | public | QP | 1 |

## [Signature](source/lean/Signature.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 66 | Phase6B.Signature.all_pass | public | CQP | 5 |
| 93 | Phase6B.Signature.retain | public | CQP | 47 |
| 123 | Phase6B.Signature.left_len | public | CQP | 19 |
| 130 | Phase6B.Signature.left_mem | public | CQP | 7 |
| 134 | Phase6B.Signature.eight_bound | public | CQP | 96 |

## [Stack](source/lean/Stack.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 13 | Phase6B.Stack.empty_count | public | CQP | 1 |
| 21 | Phase6B.Stack.single_count | public | CQP | 2 |
| 35 | Phase6B.Stack.subadd | public | CQP | 1 |
| 54 | Phase6B.Stack.complement | public | CQP | 1 |
| 69 | Phase6B.Stack.count_nil | public | CQP | 2 |
| 75 | Phase6B.Stack.cut | public | CQP | 2 |
| 87 | Phase6B.Stack.increment | public | CQP | 5 |
| 99 | Phase6B.Stack.reach | public | CQP | 7 |
| 120 | Phase6B.Stack.long_word | public | CQP | 8 |
| 144 | Phase6B.Stack.thin_segment | public | CQP | 9 |
| 169 | Phase6B.Stack.dense_boundary | public | CQP | 10 |
| 198 | Phase6B.Stack.crossing | public | CQP | 1 |
| 216 | Phase6B.Stack.stack_boundary | public | CQP | 12 |

## [TWWindow](formal/TWWindow.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 33 | Phase6C.Window.no_two | public | QP | 1 |
| 51 | Phase6C.Window.shared_bound | public | CQP | 8 |

## [Thrifty](source/lean/Thrifty.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 30 | Phase6B.Thrifty.glue | public | — | 1 |
| 55 | Phase6B.Thrifty.shorten | public | P | 1 |
| 65 | Phase6B.Thrifty.simple | public | CQP | 2 |
| 77 | Phase6B.Thrifty.trace | public | QP | 1 |
| 96 | Phase6B.Thrifty.follows | public | QP | 2 |
| 108 | Phase6B.Thrifty.part | public | QP | 1 |
| 111 | Phase6B.Thrifty.replay | public | — | 1 |
| 126 | Phase6B.Thrifty.local_address | public | QP | 4 |
| 137 | Phase6B.Thrifty.touches | public | CQP | 6 |
| 185 | Phase6B.Thrifty.splice | public | CQP | 6 |
| 222 | Phase6B.Thrifty.bits_bound | public | CQP | 13 |
| 256 | Phase6B.Thrifty.layer_len | public | P | 1 |
| 261 | Phase6B.Thrifty.layer_mem | public | QP | 1 |
| 272 | Phase6B.Thrifty.layer_nd | public | QP | 2 |
| 283 | Phase6B.Thrifty.matchesCount | public | CQP | 2 |
| 293 | Phase6B.Thrifty.card_full | public | CQP | 1 |
| 303 | Phase6B.Thrifty.record_exists | public | CQP | 29 |
| 342 | Phase6B.Thrifty.finite_cover | public | CQP | 39 |
| 410 | Phase6B.Thrifty.cube_size | public | CQP | 1 |
| 417 | Phase6B.Thrifty.outside | public | CQP | 1 |
| 432 | Phase6B.Thrifty.twice | public | CQP | 1 |
| 436 | Phase6B.Thrifty.cube_nd | public | CQP | 3 |
| 456 | Phase6B.Thrifty.choose_weight | public | QP | 1 |
| 475 | Phase6B.Thrifty.choose_small | public | QP | 2 |
| 482 | Phase6B.Thrifty.height_exp | public | QP | 1 |
| 498 | Phase6B.Thrifty.exponential | public | CQP | 47 |

## [Triangle](source/lean/Triangle.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 16 | Phase6B.Triangle.vectors_len | public | P | 1 |
| 21 | Phase6B.Triangle.vectors_mem | public | CQP | 1 |
| 29 | Phase6B.Triangle.vectors_nd | public | QP | 1 |
| 48 | Phase6B.Triangle.budget_len | public | P | 2 |
| 57 | Phase6B.Triangle.masks_complete | public | CQP | 8 |
| 80 | Phase6B.Triangle.xor_mix | public | P | 1 |
| 102 | Phase6B.Triangle.profile_congr | public | CQP | 9 |
| 115 | Phase6B.Triangle.signed_congr | public | QP | 2 |
| 148 | Phase6B.Triangle.moment_zero | public | P | 1 |
| 166 | Phase6B.Triangle.moment_distinguishes | public | CQP | 4 |
| 198 | Phase6B.Triangle.triangular_bound | public | CQP | 25 |
| 228 | Phase6B.Triangle.branch_arithmetic | public | QP | 1 |
| 264 | Phase6B.Triangle.weight_stamp | public | QP | 1 |
| 273 | Phase6B.Triangle.weight_plus | public | P | 1 |
| 279 | Phase6B.Triangle.stamp_lit | public | P | 1 |
| 283 | Phase6B.Triangle.join_rows | public | QP | 2 |
| 306 | Phase6B.Triangle.tree_join | public | QP | 6 |
| 335 | Phase6B.Triangle.make_tree | public | CQP | 12 |
| 390 | Phase6B.Triangle.tree_cost_small | public | CQP | 1 |
| 396 | Phase6B.Triangle.blocks_tree | public | CQP | 14 |
| 433 | Phase6B.Triangle.cost_filter | public | CQP | 2 |
| 451 | Phase6B.Triangle.private_tail | public | CQP | 36 |

## [Visits](source/lean/Visits.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 18 | Phase6B.Visits.card_mono | public | CQP | 3 |
| 57 | Phase6B.Visits.cost_add | public | P | 1 |
| 63 | Phase6B.Visits.paid | public | QP | 1 |
| 74 | Phase6B.Visits.count_images | public | CQP | 4 |
| 93 | Phase6B.Visits.busy_bound | public | CQP | 6 |
| 101 | Phase6B.Visits.one | public | CQP | 9 |
| 119 | Phase6B.Visits.available | public | CQP | 8 |
| 143 | Phase6B.Visits.go | public | CQP | 2 |
| 159 | Phase6B.Visits.propagate | public | CQP | 12 |
| 175 | Phase6B.Visits.extend_card | public | CQP | 2 |
| 186 | Phase6B.Visits.link_exists | public | CQP | 25 |
| 205 | Phase6B.Visits.universal_links | public | CQP | 25 |

## [Volume](source/lean/Volume.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 9 | Phase6B.Volume.accum | public | P | 1 |
| 17 | Phase6B.Volume.vol_zero | public | P | 1 |
| 20 | Phase6B.Volume.pascal | public | QP | 3 |
| 28 | Phase6B.Volume.weighted | public | QP | 4 |
| 52 | Phase6B.Volume.increase | public | QP | 1 |
| 64 | Phase6B.Volume.decrease | public | QP | 1 |
| 82 | Phase6B.Volume.ratio_down | public | QP | 1 |
| 94 | Phase6B.Volume.ratio_up | public | P | 1 |
| 99 | Phase6B.Volume.gain_two | public | QP | 2 |
| 106 | Phase6B.Volume.gain_many | public | QP | 3 |
| 115 | Phase6B.Volume.small_block | public | QP | 2 |
| 131 | Phase6B.Volume.weighted_end | public | QP | 5 |
| 148 | Phase6B.Volume.bias | public | QP | 13 |
| 176 | Phase6B.Volume.near | public | QP | 14 |
| 182 | Phase6B.Volume.margin | public | QP | 14 |
| 187 | Phase6B.Volume.sparse | public | QP | 9 |
| 206 | Phase6B.Volume.far | public | QP | 10 |

## [Windows](source/lean/Windows.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 14 | Phase6B.Windows.cross_length | public | P | 2 |
| 18 | Phase6B.Windows.cross_mem | public | QP | 1 |
| 30 | Phase6B.Windows.grid_count | public | P | 6 |
| 33 | Phase6B.Windows.point_inj | public | QP | 1 |
| 47 | Phase6B.Windows.points_nd | public | QP | 3 |
| 68 | Phase6B.Windows.catch_grid | public | CQP | 9 |
| 100 | Phase6B.Windows.grid_union | public | CQP | 56 |
| 133 | Phase6B.Windows.blank_horner | public | QP | 3 |
| 140 | Phase6B.Windows.const_seed | public | CQP | 5 |
| 160 | Phase6B.Windows.single_count | public | CQP | 28 |
| 177 | Phase6B.Windows.parity_agree | public | — | 1 |
| 185 | Phase6B.Windows.parity_sensitive | public | P | 2 |
| 203 | Phase6B.Windows.coord_nd | public | QP | 1 |
| 210 | Phase6B.Windows.coord_mem | public | P | 1 |
| 220 | Phase6B.Windows.sense | public | QP | 5 |
| 224 | Phase6B.Windows.free | public | CQP | 5 |

## [Wring](source/lean/Wring.lean)

| Line | Declaration | Visibility | Axioms | Named closure |
|---:|---|---|---|---:|
| 12 | Phase6B.Wring.thin | public | QP | 1 |
| 22 | Phase6B.Wring.no_good_cell | public | QP | 1 |
| 32 | Phase6B.Wring.three_cells | public | CQP | 2 |
| 46 | Phase6B.Wring.product_miss | public | QP | 1 |
| 68 | Phase6B.Wring.both_miss | public | CQP | 2 |
| 82 | Phase6B.Wring.shrink_one | public | CQP | 9 |
| 138 | Phase6B.Wring.climb | public | P | 1 |
| 151 | Phase6B.Wring.under_cap | public | CQP | 6 |
| 164 | Phase6B.Wring.density_bound | public | CQP | 14 |
