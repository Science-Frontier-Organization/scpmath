import FirstBatch.VI.TwoWay

/-!
# VI, page 9. Output of a two-way machine on unary input

The output is the unsigned binary value of the final address track.
A run stops at a final configuration, including a final initial state.
-/

namespace FirstBatch.VI.Textbook
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine

def unary (n : ℕ) : Tape n := fun _ => true

lemma unary_read (n i : ℕ) : bits (unary n) i = decide (i < n) := by
  by_cases h : i < n <;> simp [bits, unary, h]

namespace TM

variable {Q : Type} {M : TM Q} {n k u v : ℕ}

inductive Outputs (M : TM Q) (n : ℕ) : M.State n → ℕ → Prop
  | done {s} : M.final s.ctrl → Outputs M n s (addressOf s.addr)
  | step {s t v} : M.Step (unary n) s t → Outputs M n t v → Outputs M n s v

theorem Outputs.unique {s : M.State n} (d : M.Det)
    (h : M.Outputs n s u) (w : M.Outputs n s v) : u = v := by
  induction h with
  | done e =>
    cases w with
    | done => rfl
    | step a _ => exact (a.1 e).elim
  | step a _ ih =>
    cases w with
    | done e => exact (a.1 e).elim
    | step b h =>
      obtain ⟨_,r,hr,rfl⟩ := a
      obtain ⟨_,t,ht,rfl⟩ := b
      have e := d _ _ r t hr ht
      subst t
      exact ih h

theorem Outputs.accepts {s : M.State n} (h : M.Outputs n s v) :
    ∃ k, M.Run (unary n) k s := by
  induction h with
  | done e => exact ⟨0,.done e⟩
  | step a _ ih =>
    obtain ⟨k,b⟩ := ih
    exact ⟨k+1,.step a b⟩

theorem Run.has_output {s : M.State n} (h : M.Run (unary n) k s) :
    ∃ v, M.Outputs n s v := by
  induction h with
  | done e => exact ⟨_,.done e⟩
  | step a _ ih =>
    obtain ⟨v,b⟩ := ih
    exact ⟨v,.step a b⟩

end TM
end FirstBatch.VI.Textbook
