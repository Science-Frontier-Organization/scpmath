import Configurations

/- Finite, input-independent numerical terms. Positions in a loop are
   de Bruijn indices. Constants are ordinary natural number literals. -/
namespace Phase7B.Uniform

structure Env where
  length : Nat
  here : Nat
  choice : Nat
  idx : Nat → Nat

def Env.push (e : Env) (i : Nat) : Env :=
  { e with idx := fun k => match k with | 0 => i | j+1 => e.idx j }

inductive Term
 | val (a : Nat)
 | len
 | state
 | guess
 | var (i : Nat)
 | add (a b : Term)
 | sub (a b : Term)
 | mul (a b : Term)
 | div (a b : Term)
 | mod (a b : Term)
 | high (a : Term)
 | cond (a b u v : Term)

namespace Term

def eval (e : Env) : Term → Nat
  | .val a => a
  | .len => e.length
  | .state => e.here
  | .guess => e.choice
  | .var i => e.idx i
  | .add a b => eval e a + eval e b
  | .sub a b => eval e a - eval e b
  | .mul a b => eval e a * eval e b
  | .div a b => eval e a / eval e b
  | .mod a b => eval e a % eval e b
  | .high a => 2^(eval e a).log2
  | .cond a b u v => if eval e a < eval e b then eval e u else eval e v

def up : Term → Term
  | .val a => .val a
  | .len => .len
  | .state => .state
  | .guess => .guess
  | .var i => .var (i+1)
  | .add a b => .add a.up b.up
  | .sub a b => .sub a.up b.up
  | .mul a b => .mul a.up b.up
  | .div a b => .div a.up b.up
  | .mod a b => .mod a.up b.up
  | .high a => .high a.up
  | .cond a b u v => .cond a.up b.up u.up v.up

@[simp] theorem lift (e : Env) (i : Nat) (a : Term) : a.up.eval (e.push i) = a.eval e := by
  induction a <;> simp only [eval,up, *] <;> rfl

/- Sum and product bounds for actual register values and every subterm.
   Division by zero is the total Nat convention. -/
def limit (b : Nat) : Term → Nat
  | .val a => a
  | .len | .state | .guess | .var _ => b
  | .add a c | .sub a c | .div a c | .mod a c => limit b a + limit b c
  | .mul a c => (limit b a+1)*(limit b c+1)
  | .high a => limit b a+1
  | .cond a c u v => limit b a+limit b c+limit b u+limit b v

theorem limit_poly {B : Nat → Nat} (p : Poly B) (t : Term) :
    Poly (fun n => t.limit (B n)) := by
  induction t with
  | val i => exact Poly.konst _
  | len | state | guess | var => exact p
  | add _ _ a b | sub _ _ a b | div _ _ a b | mod _ _ a b => exact a.add b
  | mul _ _ a b => exact (a.add (Poly.konst 1)).mul (b.add (Poly.konst 1))
  | high _ a => exact a.add (Poly.konst 1)
  | cond _ _ _ _ a b u v => exact ((a.add b).add u).add v

def Fits (e : Env) (b : Nat) :=
  e.length≤b ∧ e.here≤b ∧ e.choice≤b ∧ ∀ i, e.idx i≤b

theorem push_fits {e : Env} {b i : Nat} (h : Fits e b) (hi : i < e.length) :
    Fits (e.push i) b := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rintro (_|j)
  · exact Nat.le_trans (Nat.le_of_lt hi) h.1
  · exact h.2.2.2 j

theorem bounded {e : Env} {b : Nat} (h : Fits e b) (a : Term) :
    a.eval e ≤ a.limit b := by
  induction a with
  | val => exact Nat.le_refl _
  | len => exact h.1
  | state => exact h.2.1
  | guess => exact h.2.2.1
  | var i => exact h.2.2.2 i
  | add _ _ a c => exact Nat.add_le_add a c
  | sub _ _ a _ => exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans a (Nat.le_add_right ..))
  | div _ _ a _ => exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans a (Nat.le_add_right ..))
  | mod _ _ a _ => exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans a (Nat.le_add_right ..))
  | mul _ _ a c =>
    exact Nat.mul_le_mul (Nat.le_succ_of_le a) (Nat.le_succ_of_le c)
  | high t a =>
    by_cases eq : t.eval e=0
    · simp [eval,eq,limit]
    · exact Nat.le_trans (Nat.log2_self_le eq) (Nat.le_succ_of_le a)
  | cond _ _ _ _ _ _ u v =>
    rw [eval,limit]
    split <;> omega

end Term

abbrev Logic := Bool → Bool → Bool

def foldBits (op : Logic) (z : Bool) (f : Nat → Bool) : Nat → Bool
  | 0 => z
  | j+1 => op (foldBits op z f j) (f j)

inductive Formula
  | literal (b : Bool)
  | lt (a b : Term)
  | read (i : Term)
  | both (op : Logic) (a b : Formula)
  | fold (op : Logic) (z : Bool) (bound : Term) (body : Formula)

def Formula.eval {n : Nat} (x : Tape n) (e : Env) : Formula → Bool
  | .literal b => b
  | .lt a b => decide (a.eval e < b.eval e)
  | .read t => bits x (t.eval e)
  | .both op a b => op (a.eval x e) (b.eval x e)
  | .fold op z bound body =>
      foldBits op z (fun i => body.eval x (e.push i)) (min n (bound.eval e))

#print axioms Term.limit_poly
#print axioms Term.bounded
end Phase7B.Uniform
