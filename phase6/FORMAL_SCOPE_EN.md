# Scope of the formal evidence

[首页 · Home](README.md) · [目录 · Index](INDEX.md) · [版本与勘误 · Edition notes](EDITION.md)

**The supplied types determine what was checked.** [Source index](LEAN_INDEX.md) · [fresh module graph](evidence/lean_graph.json) · [second traversal](evidence/graph_crosscheck.json). The overview below applies even if a dated manuscript mentions a smaller coverage count. The modules are shared across review units. Inclusion of a file is not a claim that the selected paper is formalized.

## Three lower-bound endpoints and two finite obstructions

- [AssemblyRate.gen_lower](source/lean/AssemblyRate.lean), line 226, quantifies over all sufficiently large finite universes, every state budget, two different terminals in the universe and programs satisfying PrefixSI, Sound and Complete. The integer logarithm inequality is complete inside this model. Upper bounds, the relationship to the literature, and the signed relational simulation are external.
- [FullDag.all_sizes](source/lean/FullDag.lean), line 84, gives graphs for all sufficiently large vertex budgets. The formal result contains properness, the budget relation, existence and uniqueness of local evaluation, existence of a compliant program and Hard. The connection to ordinary asymptotic notation, other resource measures and any other meaning of thriftiness requires a separate argument.
- [Ports.all_lengths](source/lean/Ports.lean), line 184, includes a coordinate enumeration, a sensitive Boolean target, the exact finite positive domain, an integer one-pass coverage inequality, and the state lower bound under the indicated semantic premise. Repeated auxiliary tests are allowed. Uniform logspace, constant-fraction reread extensions and treewidth are separate.
- [DualDag.certificates](source/lean/DualDag.lean), line 238, checks the two displayed path-list problems with their finite polynomial obstructions. Verify the graph-to-list translations by hand. The general counting-complexity reduction is outside this formalization.

## Additional components

The early [Semantic](source/lean/Semantic.lean) state bound, [Optimum](source/lean/Optimum.lean) conditional statement, [Stack](source/lean/Stack.lean) interval boundary and [Displace](source/lean/Displace.lean) marked-time inference have their own hypotheses. [Projection](source/lean/Projection.lean), [Reach](source/lean/Reach.lean), [Odd](source/lean/Odd.lean), [Cover](source/lean/Cover.lean), [Shatter](source/lean/Shatter.lean) and [Conflict](source/lean/Conflict.lean) establish finite interfaces. No asymptotic projection or state conversion follows by compilation alone.

For the productive-loop result, [FiniteRuns](source/lean/FiniteRuns.lean), [Sandwich](source/lean/Sandwich.lean) and [BlankSlot](source/lean/BlankSlot.lean) check three abstract components. For Hankel rank [TWWindow](formal/TWWindow.lean) proves only the two claims about first marks and a cardinality bound under their explicit assumptions. The machine realization, imported external theorems, rank identities and asymptotics remain paper obligations. None of the six priority drafts is certified as a complete publication-level argument by these checks.

## Reproduction and the index correction

The fresh graph covers 53 files, 652 written theorems including 5 private ones and 647 public queries. The original inventory recognized 637 unadorned theorem lines in 52 files. It missed 8 public simplification theorems and 5 private simplification lemmas. TW contributes two more. The legacy Displace dependency report counted the predicate Short in place of Short.sub, which a single-component source parser truncated. The named closures for Ports.all_lengths, Explicit.finite_bound and Windows.grid_union now contain 238, 171 and 56 entries respectively, counting the endpoint. The original dependency JSON files are retained as historical outputs.

The separate inspection step also inventories compiler-generated constants. All written proofs use only the allowed standard dependencies propext, Quot.sound and Classical.choice or a subset. The graph contains flagged implementation constants, including compiler code citing the unsafe proof-erasure aid [lcProof](https://github.com/leanprover/lean4/blob/v4.19.0/src/Init/Prelude.lean#L127-L148). Some references have module indices but no local declaration row. The traversal rejects any path from a written theorem to a flagged or missing name. It found none. The second traversal uses a reverse search and a separate fixed-point computation for the named closures.

From the repository root, run the first command to check the saved graph independently and the second to rebuild it using Lean 4.19.0. The latter prints a large JSON object. Save it **outside** the phase6 directory. Replace the final lean argument with the executable path if needed. CPython 3.12 uses no extra packages.

~~~text
python -I -B -X utf8 phase6/tools/check_graph.py
python -I -B -X utf8 phase6/tools/lean_graph.py lean
~~~

From the repository root, `python -I -B -X utf8 phase6/check.py --lean lean` rebuilds all modules. Without --lean it reads the saved graph and reruns selected experiments. No external paper's machine proofs are replayed. A successful compiler run does not verify that the formalized model matches a named open question.
