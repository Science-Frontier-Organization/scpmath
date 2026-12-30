import FirstBatch.VI.SweepTable
import FirstBatch.VI.Length

/-! A length transducer has no input probe instructions. Its output is
the unsigned binary word on the address track at its accepting halt. -/
namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

def QueryFree (A : Machine) := ∀ r ∈ A.rules, r.answer = none

inductive Outputs (A : Machine) (n : ℕ) : A.Config n → ℕ → Prop
  | done {q} : A.accepts n q → Outputs A n q (addressOf q.2.2.2)
  | step {q r v} : A.goes n q none r → Outputs A n r v → Outputs A n q v

def TapeMap (K : ℕ → ℕ) :=
  ∃ A : Machine, Deterministic A ∧ QueryFree A ∧ ∀ n, Outputs A n (A.start n) (K n)

theorem Outputs.unique {A : Machine} {n u v} {p : A.Config n}
    (d : Deterministic A) (h : Outputs A n p u) (k : Outputs A n p v) : u = v := by
  induction h with
  | done e =>
    cases k with
    | done => rfl
    | step a _ => exact False.elim (a.1 e)
  | step a _ ih =>
    cases k with
    | done e => exact False.elim (a.1 e)
    | step b w =>
      obtain ⟨_,r,hr,s,i,g,rfl⟩ := a
      obtain ⟨_,t,ht,l,j,f,rfl⟩ := b
      have e := (d r hr t ht (s.trans l.symm) (i.trans j.symm)).2 (g.trans f.symm)
      subst t
      exact ih w

end FirstBatch.VI.Sweep
