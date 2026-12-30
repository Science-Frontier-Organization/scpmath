import Lake
open Lake DSL

package scpmath_first_batch where
  version := v!"1.0.0"

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @
  "c44e0c8ee63ca166450922a373c7409c5d26b00b"

-- Lean resolves a whole top-level module prefix to one search directory.
-- The archived module Cache collides with mathlib's cache utility Cache.*.
-- Give it a Lake-only alias and rewrite the one import of that module.
-- verify.py independently rebuilds all the originals with their exact names.
private def mirror (dest : System.FilePath) (contents : String) : IO Unit := do
  if ← dest.pathExists then
    if (← IO.FS.readFile dest) == contents then return
  IO.FS.writeFile dest contents

target archiveImports pkg : Unit := do
  let src := pkg.dir / "../../research/phase7b/lean"
  let dir := pkg.dir / ".lake" / "archive"
  IO.FS.createDirAll dir
  mirror (dir / "RereadCache.lean") (← IO.FS.readFile (src / "Cache.lean"))
  let input ← IO.FS.readFile (src / "Coverage.lean")
  mirror (dir / "Coverage.lean") (input.replace "import Cache" "import RereadCache")
  return Job.pure ()

lean_lib PhaseSixB where
  srcDir := "../../phase6/source/lean"
  roots := #[
    `Boolean, `Eight, `Explicit, `Frequency, `Margin, `Mix,
    `Ports, `Rates, `Seeds, `Segments, `Semantic, `Shift,
    `Signature, `Triangle, `Volume, `Windows, `Wring]

lean_lib PhaseSevenB where
  srcDir := "../../research/phase7b/lean"
  roots := #[
    `Address, `Allowance, `Arithmetic, `BudgetRates, `CacheExact, `CacheProgram,
    `Configurations, `Continuation, `Copies, `CopyCode, `CopyProjection, `CopyWalk,
    `Counted, `Decider, `Execution, `ExplicitPad, `Expressible, `Flat,
    `FoldLaws, `Growth, `Halves, `Hierarchy, `Linear, `LowerGuard,
    `Ordered, `OrderedCopy, `OrderedCut, `Packed, `PackedSyntax, `Phase7B,
    `Plateau, `Prices, `ProbeLoop, `ProbeNormal, `ProbePair, `ProbePath,
    `PullL, `Reachability, `Rescale, `SavedAddress, `Schedule, `Separation,
    `ShiftLayout, `ShiftSeries, `ShiftTest, `SourceTrace, `Stabilize, `TableBounds,
    `Tables, `Tabulate, `TapeCode, `TapeCompiler, `TapeDigits, `TapeMachine,
    `TapePack, `TapeReplay, `TapeSyntax, `Tests, `Trace, `Virtual,
    `Window, `WordBounds, `WordMachine]

lean_lib ArchiveImports where
  srcDir := ".lake/archive"
  needs := #[archiveImports]
  roots := #[`RereadCache, `Coverage]

@[default_target]
lean_lib FirstBatch
