import FirstBatch.VI.TwoWaySimulation
import FirstBatch.VI.TwoWaySpace
import FirstBatch.VI.HeadCompile
import FirstBatch.VI.DetOneTape

/-!
# VI, §8.2. Two-way input head and random access

The comparison is of accepted languages, without bounds on rereads.
Crossing an intermediate cell on a two-way tape costs no space, but
must not be conflated with an indexed query trace.
-/
namespace FirstBatch.VI.Textbook
open Phase7B Phase7B.Uniform Phase7B.TapeMachine

/-- Local insensitivity to the length bit removes the length track
entirely. Only the two input end flags and the work-tape boundaries remain. -/
def TM.NoLength {Q : Type} (M : TM Q) : Prop :=
  ∀ q v e a, M.delta q {v with cell := {v.cell with lengthBit := a}} e ↔ M.delta q v e

def PlainNL : ClassOf := fun f =>
  ∃ (Q : Type) (_ : Finite Q) (M : TM Q), M.NoLength ∧ M.language = f

def PlainL : ClassOf := fun f =>
  ∃ (Q : Type) (_ : Finite Q) (M : TM Q), M.NoLength ∧ M.Det ∧ M.language = f

theorem unbounded : HeadNL = OneTape.TapeNL := by
  funext f
  apply propext
  constructor
  · rintro ⟨Q,i,M,rfl⟩
    letI := i
    obtain ⟨P,_,e⟩ := M.compile
    obtain ⟨A,_,h,_⟩ := Sweep.reverse_compiler P
    exact ⟨A,h.trans e⟩
  · rintro ⟨A,rfl⟩
    obtain ⟨Q,i,M,_,_,h⟩ := Shuttle.simulate A
    exact ⟨Q,i,M,h⟩

theorem deterministic : HeadL = Sweep.TapeL := by
  funext f
  apply propext
  constructor
  · rintro ⟨Q,i,M,d,rfl⟩
    letI := i
    obtain ⟨P,g,e⟩ := M.compile
    obtain ⟨A,a,h,_⟩ := Sweep.reverse_compiler P
    exact ⟨A,a (g d),h.trans e⟩
  · rintro ⟨A,d,rfl⟩
    obtain ⟨Q,i,M,_,g,h⟩ := Shuttle.simulate A
    exact ⟨Q,i,M,g d,h⟩

theorem equivalence : HeadL = Uniform.L ∧ HeadNL = Uniform.NL :=
  ⟨deterministic.trans Sweep.tape_L,unbounded.trans Sweep.tape_NL⟩

/-- Neither inclusion for the unrestricted languages needs an indexed
input instruction or preloaded length in the two-way model. -/
theorem plain : PlainL = HeadL ∧ PlainNL = HeadNL := by
  constructor
  · funext f
    apply propext
    constructor
    · rintro ⟨Q,i,M,_,d,h⟩
      exact ⟨Q,i,M,d,h⟩
    · rw [deterministic]
      rintro ⟨A,d,rfl⟩
      exact ⟨Shuttle.Ctrl A,Shuttle.ctrl_finite A,Shuttle.table A,
        Shuttle.blind A,Shuttle.deterministic d,Shuttle.same_language A⟩
  · funext f
    apply propext
    constructor
    · rintro ⟨Q,i,M,_,h⟩
      exact ⟨Q,i,M,h⟩
    · rw [unbounded]
      rintro ⟨A,rfl⟩
      exact ⟨Shuttle.Ctrl A,Shuttle.ctrl_finite A,Shuttle.table A,
        Shuttle.blind A,Shuttle.same_language A⟩

theorem two_way : PlainL = Uniform.L ∧ PlainNL = Uniform.NL :=
  ⟨plain.1.trans equivalence.1,plain.2.trans equivalence.2⟩

theorem upper (k : ℕ → ℕ) : Phase7B.Sub (TapeMachine.Class k) HeadNL := by
  rw [unbounded]
  rintro f ⟨A,h,_⟩
  exact ⟨A,h⟩

theorem corollary75 (k : ℕ → ℕ) :
    Phase7B.Sub (TapeMachine.Class k) HeadL ↔ HeadL = HeadNL := by
  rw [deterministic,unbounded]
  exact OneTape.corollary75 k

theorem plain_corollary75 (k : ℕ → ℕ) :
    Phase7B.Sub (TapeMachine.Class k) PlainL ↔ PlainL = PlainNL := by
  rw [plain.1,plain.2]
  exact corollary75 k

#print axioms two_way
#print axioms equivalence
#print axioms corollary75

end FirstBatch.VI.Textbook
