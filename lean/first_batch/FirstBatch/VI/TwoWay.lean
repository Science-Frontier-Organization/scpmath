import FirstBatch.VI.SweepTable
import TapeCompiler

/-!
# VI §§3.1, 8.2. A finite control with a two-way read-only input head

The input head can stay in place or move by one cell. Its positions are
0 through n, with first-cell and right-end flags. There is no indexed
read instruction. The work head moves independently on four binary
tracks and the read-only length track of Definition 3.1. All alphabets
and the state set are finite, and the transition relation is fixed once
for all lengths. Acceptance concerns finite paths, including in the
presence of nonterminating branches.
-/
namespace FirstBatch.VI.Textbook
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

structure Seen where
  cell : View
  mark : Bool
  count : Bool
  first : Bool
  last : Bool
  bit : Bool

structure Edit (Q : Type) where
  ctrl : Q
  work : Bool
  addr : Bool
  mark : Bool
  count : Bool
  motion : Motion
  input : Motion

structure TM (Q : Type) where
  multiplier : ℕ
  start : Q
  final : Q → Prop
  delta : Q → Seen → Edit Q → Prop

structure Cfg (Q : Type) (w n : ℕ) where
  ctrl : Q
  head : Fin w
  work : Bits w
  addr : Bits w
  mark : Bits w
  count : Bits w
  pos : Fin (n+1)

variable {Q : Type} {w n : ℕ}

def Cfg.see (s : Cfg Q w n) (x : Tape n) : Seen :=
  ⟨⟨s.work s.head, s.addr s.head, n.testBit s.head.val, decide (s.head.val = 0),
     decide (s.head.val+1 = w)⟩, s.mark s.head, s.count s.head,
    decide (s.pos.val = 0), decide (s.pos.val = n), bits x s.pos.val⟩

def Cfg.go (s : Cfg Q w n) (e : Edit Q) : Cfg Q w n :=
  ⟨e.ctrl, headStep s.head e.motion, write s.work s.head e.work, write s.addr s.head e.addr,
    write s.mark s.head e.mark, write s.count s.head e.count, headStep s.pos e.input⟩

namespace TM

variable (M : TM Q)

def Det : Prop := ∀ q v a b, M.delta q v a → M.delta q v b → a = b

abbrev State (n : ℕ) := Cfg Q (span M.multiplier n) n

def init (n : ℕ) : M.State n :=
  ⟨M.start, ⟨0,span_pos ..⟩, fun _ => false, fun _ => false, fun _ => false,
    fun _ => false, 0⟩

def Step (x : Tape n) (s t : M.State n) : Prop :=
  ¬ M.final s.ctrl ∧ ∃ e, M.delta s.ctrl (s.see x) e ∧ s.go e = t

inductive Run (x : Tape n) : ℕ → M.State n → Prop
  | done {s} : M.final s.ctrl → Run x 0 s
  | step {s t k} : M.Step x s t → Run x k t → Run x (k+1) s

def language : Language := fun n x => ∃ k, M.Run x k (M.init n)

end TM

def HeadNL : ClassOf := fun f => ∃ (Q : Type) (_ : Finite Q) (M : TM Q), M.language = f

def HeadL : ClassOf := fun f =>
  ∃ (Q : Type) (_ : Finite Q) (M : TM Q), M.Det ∧ M.language = f

end FirstBatch.VI.Textbook
