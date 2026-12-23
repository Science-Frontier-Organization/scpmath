import Execution

/- Guard traces in source syntax. Both operands of Boolean operations execute.
   Addresses outside [0,n) give false without a probe. -/
namespace Phase7B.Uniform

def ask (n a : Nat) : List (Fin n) := if h : a<n then [⟨a,h⟩] else []

def concat (n : Nat) (f : Nat → List (Fin n)) : Nat → List (Fin n)
  | 0 => []
  | k+1 => concat n f k ++ f k

def Formula.queries (n : Nat) (e : Env) : Formula → List (Fin n)
  | .literal _ | .lt _ _ => []
  | .read i => ask n (i.eval e)
  | .both _ a b => queries n e a ++ queries n e b
  | .fold _ _ t a => concat n (fun i => queries n (e.push i) a) (min n (t.eval e))

variable {n : Nat} {A B : Type}

@[simp] theorem no_ask (n : Nat) : ask n n=[] := by simp [ask]
@[simp] theorem no_bit (x : Tape n) : bits x n=false := by simp [bits]

theorem trace_cat (s r : Items n A) : trace (s++r)=trace s++trace r := by simp [trace]
theorem trace_left (B : Type) (s : Items n A) : trace (s.map (left B))=trace s := by
  induction s with
  | nil => rfl
  | cons w s ih => cases w <;> simp [trace,left,Tick.queries] at ih ⊢ <;> exact ih

theorem trace_right (A : Type) (s : Items n B) : trace (s.map (right A))=trace s := by
  induction s with
  | nil => rfl
  | cons w s ih => cases w <;> simp [trace,right,Tick.queries] at ih ⊢ <;> exact ih

theorem trace_repeat (e : Env) (op : Logic) (G : Chip) (k : Nat) :
    trace (batches (Chip.roundCode op G n e) k) =
      concat n (fun i => trace (G.emit n (e.push i))) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batches,trace_cat,ih,Chip.roundCode,trace_cat,trace_right,concat]
    simp only [trace, List.flatMap_cons,Tick.queries,List.flatMap_nil,List.append_nil]

theorem trace_compile (f : Formula) (n : Nat) (e : Env) :
    trace ((compile f).emit n e) = f.queries n e := by
  induction f generalizing e with
  | literal | lt => rfl
  | read i => by_cases h : i.eval e<n <;>
      simp [compile,Chip.bit,Chip.atom,ask,Formula.queries,h,trace,Tick.queries]
  | both op a b la lb =>
    simp only [compile,Chip.pair,trace_cat,trace_left,trace_right,Formula.queries,la,lb]
  | fold op z t a la =>
    simp only [compile,Chip.repeatChip,trace_repeat,Formula.queries,la]

theorem Program.trace_code (P : Program) (n : Nat) (q : P.Q n) (v : P.V n) :
    trace (P.code n q v) = P.guard.queries n (P.env n q v) := trace_compile _ _ _

#print axioms trace_compile
end Phase7B.Uniform
