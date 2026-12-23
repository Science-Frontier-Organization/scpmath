import Stabilize

/- A fixed deterministic program for polynomial time. State is a materialized
   finite list of bits. All cells of the next row refer to the previous row.
   A slot number is the state register. 'any' is exhaustive enumeration. -/
namespace Phase7B.Table
open Uniform

inductive Expr
  | atom (f : Formula)
  | old (index : Term)
  | join (op : Logic) (a b : Expr)
  | ite (f : Formula) (a b : Expr)
  | any (power : Nat) (body : Expr)

def fetch (s : List Bool) (j : Nat) := s[j]?.getD false

def choose (e : Env) (v : Nat) : Env := {e with choice := v}

def Expr.eval {n : Nat} (x : Tape n) (s : List Bool) (e : Env) : Expr → Bool
  | .atom f => f.eval x e
  | .old t => fetch s (t.eval e)
  | .join op a b => op (eval x s e a) (eval x s e b)
  | .ite f a b => if f.eval x e then eval x s e a else eval x s e b
  | .any g a => (List.finRange ((n+2)^g)).any fun v => eval x s (choose e v.val) a

structure Machine where
  spacePower : Nat
  timePower : Nat
  update : Expr

namespace Machine
variable (A : Machine) {n : Nat}
def cells (n : Nat) := (n+2)^A.spacePower
def rounds (n : Nat) := (n+2)^A.timePower
def slot (n i : Nat) : Env := ⟨n,i,0,fun _ => 0⟩
def row (x : Tape n) : Nat → List Bool
  | 0 => []
  | t+1 =>
    let prev := row x t
    List.ofFn fun i : Fin (A.cells n) => A.update.eval x prev (slot n i.val)
def run (x : Tape n) := fetch (A.row x (A.rounds n)) 0
def language : Language := fun _ x => A.run x=true

theorem update_eq (x : Tape n) (t : Nat) (i : Fin (A.cells n)) :
    fetch (A.row x (t+1)) i.val =
    A.update.eval x (A.row x t) (slot n i.val) := by
  simp only [fetch,row,List.getElem?_ofFn,dif_pos i.isLt]
  rfl

theorem materialized (x : Tape n) (t : Nat) :
    (A.row x (t+1)).length=A.cells n := by
  simp [row]

theorem size (x : Tape n) (t : Nat) : (A.row x t).length≤A.cells n := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t => exact Nat.le_of_eq (A.materialized x t)
end Machine

def P : ClassOf := fun f => ∃ A : Machine, A.language=f
end Phase7B.Table
