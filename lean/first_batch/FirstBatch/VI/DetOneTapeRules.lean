import FirstBatch.VI.DetOneTapeModel

/-! # Encoding rows and selecting a transition by a bounded guess -/
namespace FirstBatch.VI.OneTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine

namespace Machine
variable {A : Machine} {R : Reader} {n i q v : ℕ} {s u : A.State n}
  {x : Tape n} {t w : List (Fin n)} {b : Bool} {r : Row A.controls}

def test (A : Machine) (n i : ℕ) (z : Raw) (b : Bool) (r : Row A.controls) : Prop :=
  A.work.valid n z r.rule ∧ r.flags n i ∧
    (r.rule.answer = none ∨ r.rule.answer = some b)

instance (A : Machine) (n i : ℕ) (z : Raw) (b : Bool) (r : Row A.controls) :
    Decidable (A.test n i z b r) := by unfold test; infer_instance

def useRow (A : Machine) (n i : ℕ) (z : Raw) (b : Bool) (r : Row A.controls) : ℕ × ℕ :=
  if A.test n i z b r then
    (A.work.enc n (z.step (A.work.radix n) r.rule),r.advance.toNat)
  else (2,0)

def select (A : Machine) (n i : ℕ) (z : Raw) (b : Bool) :
    List (Row A.controls) → ℕ → ℕ × ℕ
  | [], _ => (2,0)
  | r::rs, v => if v=0 then A.useRow n i z b r else A.select n i z b rs (v-1)

def dispatch (A : Machine) (e : Env) (b : Bool) : ℕ × ℕ :=
  if e.here=0 then (A.work.enc e.length ⟨0,1,0,0⟩,0)
  else A.select e.length (e.idx 0) (Raw.unpack (A.work.radix e.length) e.here)
    b A.rows e.choice

lemma test_iff (s : A.State n) (b : Bool) (r : Row A.controls) :
    A.test n s.1.val (A.work.raw n s.2) b r ↔
      A.matchesRow n s r ∧ (r.rule.answer = none ∨ r.rule.answer = some b) := by
  rw [test,A.work.match_view,matchesRow]
  simp only [and_assoc]

lemma choose {rs : List (Row A.controls)} (h : r ∈ rs) (n i : ℕ) (z : Raw) (b : Bool) :
    ∃ v, v < rs.length ∧ A.select n i z b rs v = A.useRow n i z b r := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rcases List.mem_cons.mp h with rfl|u
    · exact ⟨0,Nat.succ_pos _,by simp [select]⟩
    obtain ⟨v,l,e⟩ := ih u
    exact ⟨v+1,Nat.succ_lt_succ l,by simp [select,e]⟩

lemma selected (A : Machine) (rs : List (Row A.controls)) (n i : ℕ) (z : Raw) (b : Bool) (v : ℕ) :
    A.select n i z b rs v = (2,0) ∨
    ∃ r ∈ rs, A.select n i z b rs v = A.useRow n i z b r := by
  induction rs generalizing v with
  | nil => exact .inl rfl
  | cons r rs ih =>
    rw [select]
    split
    · exact .inr ⟨_,List.mem_cons_self,rfl⟩
    rcases ih (v-1) with no|⟨u,w,e⟩
    · exact .inl no
    · exact .inr ⟨_,List.mem_cons_of_mem _ w,e⟩

lemma allowed (s : A.State n) (h : A.test n s.1.val (A.work.raw n s.2) b r) :
    A.useRow n s.1.val (A.work.raw n s.2) b r =
      (A.work.code n (A.target n s r).2,r.advance.toNat) := by
  rw [useRow,if_pos h,A.work.raw_step]
  rfl

lemma ready (s : A.State n) (h : ¬ A.work.accepts n s.2) (v : ℕ) (b : Bool) :
    A.dispatch ((regs n (A.work.code n s.2) v).push s.1.val) b =
    A.select n s.1.val (A.work.raw n s.2) b A.rows v := by
  obtain ⟨a,e⟩ := A.work.code_live n s.2 h
  simp only [dispatch,regs,Env.push,if_neg (by omega : A.work.code n s.2 ≠ 0),e]

lemma begin_dispatch (A : Machine) (n v : ℕ) (b : Bool) :
    A.dispatch ((regs n 0 v).push 0) b = (A.work.code n (A.init n).2,0) := by
  simp only [dispatch,regs,Env.push,if_true,init,TapeMachine.Machine.code,
    TapeMachine.Machine.raw,TapeMachine.Machine.start,Nat.pow_zero,address_zero]

end Machine
end FirstBatch.VI.OneTape
