import Phase7B
import FirstBatch.VI.BisectionRoots
import FirstBatch.VI.Constants
import FirstBatch.VI.DetLog
import FirstBatch.VI.DetOneTape
import FirstBatch.VI.Dyadic
import FirstBatch.VI.Footprint
import FirstBatch.VI.Halt
import FirstBatch.VI.InverseBarrier
import FirstBatch.VI.Overlap
import FirstBatch.VI.SweepSaturation
import FirstBatch.VI.SweepTimed
import FirstBatch.VI.SweepFirst
import FirstBatch.VI.SweepRational
import FirstBatch.VI.Threshold
import FirstBatch.VI.Serial
import FirstBatch.VI.CacheBits
import FirstBatch.VI.Coordinate
import FirstBatch.VI.TwoWayUnary
import FirstBatch.VI.ClockTrace

/-! # VI. Strict Constant-Factor Hierarchies for Reread Budgets in Nondeterministic Logspace -/

#print axioms Phase7B.Results.main
#print axioms FirstBatch.VI.Footprint.proposition35
#print axioms FirstBatch.VI.Footprint.budget_witness
#print axioms FirstBatch.VI.Sweep.reverse_compiler
#print axioms FirstBatch.VI.Sweep.totalize
#print axioms FirstBatch.VI.Sweep.proposition4
#print axioms FirstBatch.VI.Sweep.length_iff
#print axioms FirstBatch.VI.Sweep.theorem42
#print axioms FirstBatch.VI.Sweep.theorem45
#print axioms FirstBatch.VI.Sweep.theorem52
#print axioms FirstBatch.VI.Sweep.theorem61
#print axioms FirstBatch.VI.Sweep.theorem62
#print axioms FirstBatch.VI.Sweep.remark64
#print axioms FirstBatch.VI.Sweep.theorem65
#print axioms FirstBatch.VI.Sweep.corollary67
#print axioms FirstBatch.VI.Sweep.corollary68
#print axioms FirstBatch.VI.Sweep.sqrt_example
#print axioms FirstBatch.VI.OneTape.theorem72
#print axioms FirstBatch.VI.OneTape.theorem73
#print axioms FirstBatch.VI.OneTape.corollary74
#print axioms FirstBatch.VI.OneTape.corollary75
#print axioms FirstBatch.VI.Bisection.lemmaC1_tape
#print axioms FirstBatch.VI.theorem45
#print axioms FirstBatch.VI.theorem52
#print axioms FirstBatch.VI.theorem61
#print axioms FirstBatch.VI.theorem62
#print axioms FirstBatch.VI.theorem65
#print axioms FirstBatch.VI.corollary67
#print axioms FirstBatch.VI.corollary68
#print axioms FirstBatch.VI.logarithmic_prefix
#print axioms FirstBatch.VI.theoremA1
#print axioms FirstBatch.VI.propositionA2
#print axioms FirstBatch.VI.cor17_budget
#print axioms FirstBatch.VI.wide_finite
#print axioms FirstBatch.VI.bounds_threshold
