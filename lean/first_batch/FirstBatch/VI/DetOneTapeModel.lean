import FirstBatch.VI.DetOneWay
import TapeCompiler

/-!
# A fixed finite transition table with a one-way input head

The two writable binary tracks share a logarithmic-space work head and
have a separate read-only length track. The input head starts at zero
and can stay or advance. A row tests first-cell and endmarker flags,
can ignore the input bit or require a particular answer, and updates
the head independently of the work-head motion.
-/
namespace FirstBatch.VI.OneTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine

structure Row (c : ℕ) where
  rule : Rule c
  first : Bool
  atEnd : Bool
  advance : Bool

structure Machine where
  controls : ℕ
  multiplier : ℕ
  accepting : List (Fin (controls+1))
  rows : List (Row controls)

def Row.flags {c : ℕ} (r : Row c) (n i : ℕ) : Prop :=
  r.first = decide (i=0) ∧ r.atEnd = decide (i=n)

instance {c : ℕ} (r : Row c) (n i : ℕ) : Decidable (r.flags n i) := by
  unfold Row.flags
  infer_instance

def moved (n i : ℕ) (advance : Bool) : ℕ :=
  if advance.toNat = 0 then i else min n (i+1)

def next {n : ℕ} (i : Fin (n+1)) (advance : Bool) : Fin (n+1) :=
  ⟨moved n i.val advance,by unfold moved; split <;> omega⟩

lemma head_motion {n : ℕ} (i : Fin (n+1)) (b : Bool) :
    (next i b).val = i.val ∨ (next i b).val = i.val+1 := by
  simp only [next,moved]
  split <;> omega

namespace Machine

variable (A : Machine)

def work : TapeMachine.Machine :=
  ⟨A.controls,A.multiplier,A.rows.map Row.rule,A.accepting⟩

abbrev State (n : ℕ) := Fin (n+1) × A.work.Config n
def init (n : ℕ) : A.State n := (⟨0,Nat.succ_pos _⟩,A.work.start n)
def target (n : ℕ) (s : A.State n) (r : Row A.controls) : A.State n :=
  (next s.1 r.advance, A.work.applyRule n s.2 r.rule)

def matchesRow (n : ℕ) (s : A.State n) (r : Row A.controls) : Prop :=
  r.rule.source = s.2.1 ∧ r.rule.see = A.work.view n s.2 ∧ r.flags n s.1.val

def goes (n : ℕ) (s : A.State n) (ans : Option Bool) (u : A.State n) : Prop :=
  ¬A.work.accepts n s.2 ∧ ∃ r ∈ A.rows, A.matchesRow n s r ∧
    r.rule.answer = ans ∧ A.target n s r = u

def enabled (n : ℕ) (s : A.State n) (b : Bool) (u : A.State n) : Prop :=
  A.goes n s none u ∨ A.goes n s (some b) u

def system (n : ℕ) : System n (A.State n) where
  initial := A.init n
  final := fun s => A.work.accepts n s.2
  internal := fun s u => A.goes n s none u ∨ (s.1.val=n ∧ A.goes n s (some false) u)
  query := fun s i b u => s.1.val=i.val ∧ A.goes n s (some b) u

def pool (n : ℕ) := pairs (List.finRange (n+1)) (A.work.pool n)

lemma count (n : ℕ) :
    (A.pool n).length = (n+1) * (A.work.pool n).length := by
  rw [pool,pairs_len,List.length_finRange]

def family : Family where
  State := A.State
  system := A.system
  states := A.pool
  complete := fun n => pairs_full fins_full (A.work.complete n)
  small := ((Poly.size.add (Poly.konst 1)).mul A.work.small).mono
    (fun n => Nat.le_of_eq (A.count n))

end Machine
def OneNL : ClassOf := fun f => ∃ A : Machine, A.family.language = f

end FirstBatch.VI.OneTape
