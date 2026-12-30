import FirstBatch.VI.SweepFirst
import FirstBatch.VI.SweepTimed
import FirstBatch.VI.SerialForward

/-! # Proposition 4 with explicit finite tables

The first deterministic machine halts on every input. A second fixed
table takes the length and prints the entire AC⁰[2] circuit. The depth
bound, size bounds and decoding guarantee are part of Presentation. -/

namespace FirstBatch.I
open Phase7B Phase7B.TapeMachine
open FirstBatch.VI FirstBatch.VI.Sweep FirstBatch.VI.Serial

theorem proposition4_tables :
    (∃ A : Machine, AllHalt A ∧ Deterministic A ∧ A.family.language = f ∧
      ∀ n, (Footprint.bits A n : ℝ) ≤
        Footprint.coefficient A * Real.logb 2 ((n:ℝ)+2)) ∧
    ∃ d C T, Presentation f d C T := by
  obtain ⟨⟨A,hA,e⟩,ac⟩ := Sweep.proposition4
  obtain ⟨B,hB,g,t,_⟩ := totalize A
  exact ⟨⟨B,hB,g hA,t.trans e,Footprint.bits_bound B⟩,tapeAC_presentation ac⟩

#print axioms proposition4_tables
end FirstBatch.I
