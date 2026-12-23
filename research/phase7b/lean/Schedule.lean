import Arithmetic

/- Uniform Boolean guards compile to sequences of single probes and local
   operations with a finite control independent of n. No input oracle occurs
   in the generator. Subguards execute in order, with no short circuiting. -/
namespace Phase7B.Uniform

inductive Tick (n : Nat) (A : Type)
 | localOp (f : A → A)
 | query (i : Fin n) (f : Bool → A → A)

variable {n : Nat} {A B : Type}

def Tick.step (x : Tape n) (a : A) : Tick n A → A
  | .localOp f => f a
  | .query i f => f (x i) a

def Tick.queries : Tick n A → List (Fin n)
  | .localOp _ => []
  | .query i _ => [i]

abbrev Items (n : Nat) (A : Type) := List (Tick n A)

def execute (x : Tape n) (a : A) (s : Items n A) := s.foldl (Tick.step x) a
def trace (s : Items n A) := s.flatMap Tick.queries

theorem trace_bound (s : Items n A) : (trace s).length ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons e t ih =>
    cases e <;> simp [trace,Tick.queries] at * <;> omega

theorem exe_cat (x : Tape n) (a : A) (s t : Items n A) :
    execute x a (s++t) = execute x (execute x a s) t := List.foldl_append

def left (B : Type) : Tick n A → Tick n (A × B)
  | .localOp f => .localOp fun a => (f a.1,a.2)
  | .query i f => .query i fun b a => (f b a.1,a.2)

def right (A : Type) : Tick n B → Tick n (A × B)
  | .localOp f => .localOp fun a => (a.1,f a.2)
  | .query i f => .query i fun b a => (a.1,f b a.2)

theorem exe_left (x : Tape n) (a : A) (b : B) (s : Items n A) :
    execute x (a,b) (s.map (left B)) = (execute x a s,b) := by
  induction s generalizing a with
  | nil => rfl
  | cons e t ih =>
    cases e with
    | localOp f => exact ih (f a)
    | query i f => exact ih (f (x i) a)

theorem exe_right (x : Tape n) (a : A) (b : B) (s : Items n B) :
    execute x (a,b) (s.map (right A)) = (a,execute x b s) := by
  induction s generalizing b with
  | nil => rfl
  | cons e t ih =>
    cases e with
    | localOp f => exact ih (f b)
    | query i f => exact ih (f (x i) b)

def batches (s : Nat → Items n A) : Nat → Items n A
  | 0 => []
  | j+1 => batches s j ++ s j

theorem batch_len (s : Nat → Items n A) (k r : Nat) (h : ∀ i, (s i).length≤r) :
    (batches s k).length ≤ k*r := by
  induction k with
  | zero => simp [batches]
  | succ k ih =>
    rw [batches,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add ih (h k)

structure Chip where
  Ctrl : Type
  init : Ctrl
  out : Ctrl → Bool
  pool : List Ctrl
  full : ∀ a, a∈pool
  emit : (n : Nat) → Env → Items n Ctrl
  bound : Nat → Nat
  small : Poly bound
  count : ∀ n e, (emit n e).length ≤ bound n

namespace Chip

def result (M : Chip) (x : Tape n) (e : Env) := M.out (execute x M.init (M.emit n e))

def atom (f : (n : Nat) → Env → Tick n Bool) : Chip where
  Ctrl := Bool
  init := false
  out := id
  pool := [false,true]
  full := by intro a; cases a <;> simp
  emit := fun n e => [f n e]
  bound := fun _ => 1
  small := Poly.konst 1
  count := by intro; intro; exact Nat.le_refl _

def bit (i : Term) : Chip := atom fun n e =>
  if h : i.eval e < n then .query ⟨_,h⟩ (fun a _ => a)
  else .localOp (fun _ => false)

theorem bit_result (x : Tape n) (e : Env) (i : Term) :
    (bit i).result x e = bits x (i.eval e) := by
  by_cases h : i.eval e<n <;> simp [bit,result,bits,h,atom,execute,Tick.step]

def pair (op : Logic) (G H : Chip) : Chip where
  Ctrl := G.Ctrl × H.Ctrl
  init := (G.init,H.init)
  out := fun a => op (G.out a.1) (H.out a.2)
  pool := pairs G.pool H.pool
  full := pairs_full G.full H.full
  emit := fun n e => (G.emit n e).map (left H.Ctrl) ++ (H.emit n e).map (right G.Ctrl)
  bound := fun n => G.bound n + H.bound n
  small := G.small.add H.small
  count := by
    intro n e
    rw [List.length_append,List.length_map,List.length_map]
    exact Nat.add_le_add (G.count ..) (H.count ..)

theorem pair_result (x : Tape n) (e : Env) (op : Logic) (G H : Chip) :
    (pair op G H).result x e = op (G.result x e) (H.result x e) := by
  simp only [result,pair,exe_cat,exe_left,exe_right]

def roundCode (op : Logic) (G : Chip) (n : Nat) (e : Env) (i : Nat) :
    Items n (Bool × G.Ctrl) :=
  (G.emit n (e.push i)).map (right Bool) ++
     [.localOp (fun a => (op a.1 (G.out a.2),G.init))]

def repeatChip (op : Logic) (z : Bool) (bound : Term) (G : Chip) : Chip where
  Ctrl := Bool × G.Ctrl
  init := (z,G.init)
  out := Prod.fst
  pool := pairs [false,true] G.pool
  full := pairs_full (by intro a; cases a <;> simp) G.full
  emit := fun n e => batches (roundCode op G n e) (min n (bound.eval e))
  bound := fun n => n * (G.bound n + 1)
  small := Poly.size.mul (G.small.add (Poly.konst 1))
  count := by
    intro n e
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.min_le_left n (bound.eval e)))
    apply batch_len
    intro i
    rw [roundCode,List.length_append,List.length_map]
    exact Nat.add_le_add_right (G.count _ _) 1

theorem rounds (x : Tape n) (e : Env) (op : Logic) (z : Bool) (G : Chip) (k : Nat) :
    execute x (z,G.init) (batches (roundCode op G n e) k) =
     (foldBits op z (fun i => G.result x (e.push i)) k,G.init) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batches,exe_cat,ih,roundCode,exe_cat,exe_right]
    rfl

theorem repeat_result (x : Tape n) (e : Env) (op : Logic) (z : Bool)
    (count : Term) (G : Chip) :
    (repeatChip op z count G).result x e =
      foldBits op z (fun i => G.result x (e.push i)) (min n (count.eval e)) := by
  simp only [result,repeatChip,rounds]

end Chip

def compile : Formula → Chip
  | .literal b => Chip.atom (fun _ _ => .localOp (fun _ => b))
  | .lt a b => Chip.atom (fun _ e => .localOp (fun _ => decide (a.eval e < b.eval e)))
  | .read i => Chip.bit i
  | .both op a b => Chip.pair op (compile a) (compile b)
  | .fold op z count body => Chip.repeatChip op z count (compile body)

theorem compile_ok (f : Formula) (x : Tape n) (e : Env) :
    (compile f).result x e = f.eval x e := by
  induction f generalizing e with
  | literal => rfl
  | lt => rfl
  | read i => exact Chip.bit_result x e i
  | both op a b s t => rw [compile,Chip.pair_result,s,t]; rfl
  | fold op z count body ih =>
    rw [compile,Chip.repeat_result,Formula.eval]
    simp only [ih]

#print axioms trace_bound
#print axioms compile_ok
end Phase7B.Uniform
