import FirstBatch.VI.SweepNetwork
import FirstBatch.I.Upper

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift


noncomputable section

/-- Paper I, Proposition 4 at the level of the finite transition tables
of Paper VI. Includes the short lengths where parity replaces H. -/
theorem proposition4 : TapeL I.f ∧ TapeAC I.f := by
  rw [tape_L, tape_AC]
  exact ⟨I.proposition4.1, Network.uniform (of_uniform I.proposition4.2)⟩

#print axioms proposition4
end
end FirstBatch.VI.Sweep
