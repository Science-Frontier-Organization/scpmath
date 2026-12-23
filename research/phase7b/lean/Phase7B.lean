import TableBounds
import TapeCompiler
import PullL
import ExplicitPad
import Tests

/- Consolidated statements. The individual files contain stronger, separately
   auditable versions. Lean's division here is natural-number division. -/
namespace Phase7B.Results
open Phase7B.Uniform Phase6B.Boolean

theorem main (k : Nat → Nat) (h : ∃ N, ∀ n, N≤n → k n ≤ quota n) :
    L hard ∧ ¬ SmallWitness hard k ∧ ¬ TapeMachine.Class k hard ∧
    ¬ Limited k hard ∧ ¬ Sub L (Limited k) ∧ Proper (Limited k) NL ∧
    Proper (Limited k) Table.P := by
  have s := separation k h
  exact ⟨s.1,nonuniform_lower k h,TapeMachine.separation k h,
    s.2.1,s.2.2.1,s.2.2.2,outer _ to_P k h⟩

theorem requested :
    Proper RO NL ∧ ¬ Sub L RO ∧ Proper RO Table.P ∧
    ∃ d : Nat, 0<d ∧ Proper (RR d) NL ∧ ¬ Sub L (RR d) ∧ Proper (RR d) Table.P :=
  ⟨read_once.2,read_once.1,strict_P.1,den,den_pos,linear_rate.2.2,linear_rate.2.1,strict_P.2⟩

set_option exponentiation.threshold 512 in
theorem constant_value :
    den = 1024 * (degreeN*(4+degreeN*(Phase6B.Volume.block*64))+Phase6B.Volume.block*64) ∧
    degreeN = 2^200 ∧ Phase6B.Volume.block = (2*2^42-1)*(8*2^42) ∧
    2^503 < den ∧ den < 2^504 := by decide

theorem comparison (k : Nat → Nat) : Sub (Limited k) L ↔ L=NL :=
  Copy.limited_vs_L k

#print axioms main
#print axioms requested
#print axioms constant_value
#print axioms comparison
#print axioms Phase6B.Ports.all_lengths
#print axioms Phase7B.binary_coverage
#print axioms Phase7B.TapeMachine.Machine.compile
#print axioms Phase7B.TapeMachine.Machine.simulate
#print axioms Phase7B.Uniform.Program.exact_trace
#print axioms Phase7B.Probe.single_probe
#print axioms Phase7B.Rates.strict_witness
#print axioms Phase7B.Rates.hierarchy
#print axioms Phase7B.Rates.plateau
#print axioms Phase7B.Rates.examples
#print axioms Phase7B.Rates.sublinear_gap
#print axioms Phase7B.Copy.failure_of_closure
#print axioms Phase7B.Order.proper
end Phase7B.Results
