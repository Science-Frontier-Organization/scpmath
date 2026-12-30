import FirstBatch.VI.HeadRun

/-!
# VI §8.2. A fixed arithmetic program for a two-way input machine

The source table can be partial or nondeterministic. If it is
deterministic the program has no guesses. The compilation preserves
acceptance, without imposing an extra time restriction on either side.
-/

namespace FirstBatch.VI.Textbook.TM
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift
open Classical
noncomputable section

open Arithmetic

variable {Q : Type} [Finite Q]

theorem compile_single (M : TM Q) :
    ∃ P : Program, Single P ∧ (M.Det → P.guesses = 0) ∧ P.language = M.language := by
  obtain ⟨u,hu⟩ := poly_capacity M
  obtain ⟨g,hg,hd⟩ := branches M
  obtain ⟨P,single,_,e,eq⟩ := write_program (fixed M) u g
  refine ⟨P, single, fun h => e.trans (hg h), ?_⟩
  funext n x
  apply propext
  rw [Success.language]
  have room : capacity M n ≤ (n+2)^(u+2) :=
    Nat.le_trans (hu n) (Nat.pow_le_pow_right (by omega) (by omega))
  simp only [counted, eq]
  exact (at_start M (C := fun n => (n+2)^(u+2)) (D := fun n => (n+2)^g)
    room (hd n) x).symm

theorem compile (M : TM Q) :
    ∃ P : Program, (M.Det → P.guesses = 0) ∧ P.language = M.language := by
  obtain ⟨P,_,h⟩ := compile_single M
  exact ⟨P,h⟩

#print axioms compile

end
end FirstBatch.VI.Textbook.TM
