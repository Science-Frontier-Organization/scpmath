import ShiftTest
import Rescale

/-!
Fixed arithmetic loop descriptions for parity circuits. Each constructor emits one
gate. The only gates of unbounded fan-in are AND and XOR. A binary truth table
is a constant-size bounded-fan-in gate. All indices are length terms, never oracles.
-/
namespace FirstBatch.Circuits
open Phase7B Phase7B.Uniform Phase7B.Probe

/-- Only the first `arity` children of a fan gate exist. -/
inductive Tree where
  | const (b : Bool)
  | input (i : Nat)
  | pair (op : Logic) (a b : Tree)
  | fan (parity : Bool) (arity : Nat) (child : Nat → Tree)

def Tree.eval {n} (x : Tape n) : Tree → Bool
  | .const b => b
  | .input i => bits x i
  | .pair op a b => op (a.eval x) (b.eval x)
  | .fan p k f => foldBits (if p then Bool.xor else and) (!p) (fun i => (f i).eval x) k

def Tree.gates : Tree → Nat
  | .const _ | .input _ => 1
  | .pair _ a b => a.gates + b.gates + 1
  | .fan _ k f => ((List.range k).map (fun i => (f i).gates)).sum + 1

def Tree.within (d n : Nat) : Tree → Prop
  | .const _ | .input _ => True
  | .pair _ a b => 0 < d ∧ a.within (d-1) n ∧ b.within (d-1) n
  | .fan _ k f => 0 < d ∧ k ≤ n ∧ ∀ i, i < k → (f i).within (d-1) n

private theorem sum_append_one (xs : List Nat) (a : Nat) : (xs ++ [a]).sum = xs.sum + a := by
  induction xs with
  | nil => simp
  | cons y ys ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

private theorem sum_bounded (f : Nat → Nat) (k b : Nat) (h : ∀ i, i < k → f i ≤ b) :
    ((List.range k).map f).sum ≤ k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,sum_append_one,Nat.succ_mul]
    simpa using Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem Tree.polynomial {d n} (t : Tree) (h : t.within d n) : t.gates ≤ (n+3)^d := by
  induction t generalizing d with
  | const | input => exact Nat.pow_pos (by omega)
  | pair op a b ia ib =>
    rw [within] at h
    obtain ⟨e,x,y⟩ := h
    cases d with
    | zero => omega
    | succ d =>
      have u : a.gates ≤ (n+3)^d := ia x
      have v : b.gates ≤ (n+3)^d := ib y
      have w : 0 < (n+3)^d := Nat.pow_pos (by omega)
      rw [gates,Nat.pow_succ,Nat.mul_add]
      omega
  | fan p k f ih =>
    rw [within] at h
    obtain ⟨e,le,y⟩ := h
    cases d with
    | zero => omega
    | succ d =>
      have u := sum_bounded (fun i => (f i).gates) k ((n+3)^d)
        (fun i hi => ih i (y i hi))
      have v := Nat.le_trans u (Nat.mul_le_mul_right _ le)
      have w : 0 < (n+3)^d := Nat.pow_pos (by omega)
      rw [gates,Nat.pow_succ,Nat.mul_comm _ (n+3),Nat.add_mul]
      omega

/-- Restriction of the word-machine guard syntax to parallel folds. -/
inductive Parallel : Formula → Prop
  | const (b) : Parallel (.literal b)
  | cmp (i j) : Parallel (.lt i j)
  | wire (i) : Parallel (.read i)
  | pair {a b} (op) : Parallel a → Parallel b → Parallel (.both op a b)
  | xor {a} (k) : Parallel a → Parallel (.fold Bool.xor false k a)
  | all {a} (k) : Parallel a → Parallel (.fold and true k a)

def depth : Formula → Nat
  | .literal _ | .lt .. | .read _ => 0
  | .both _ a b => max (depth a) (depth b) + 1
  | .fold _ _ _ a => depth a + 1

/-- The length `m` is the virtual input length. Out-of-window inputs are constants. -/
def emit (m : Nat) (e : Env) : Formula → Tree
  | .literal b => .const b
  | .lt i j => .const (decide (i.eval e < j.eval e))
  | .read i => if i.eval e < m then .input (i.eval e) else .const false
  | .both op a b => .pair op (emit m e a) (emit m e b)
  | .fold _ z k a => .fan (!z) (min m (k.eval e)) (fun i => emit m (e.push i) a)

theorem emit_eval {a} (ha : Parallel a) {n} (x : Tape n) (m : Nat) (e : Env) :
    (emit m e a).eval x = a.eval (window m x) e := by
  induction ha generalizing e with
  | const | cmp => rfl
  | wire i =>
    by_cases h : i.eval e < m <;> simp [emit, Tree.eval,Formula.eval,bits,h,window]
  | pair _ _ _ ia ib => rw [emit,Tree.eval,ia,ib,Formula.eval]
  | xor k _ ih | all k _ ih =>
    rw [emit,Tree.eval,Formula.eval]
    apply fold_eq
    exact fun i _ => ih (e.push i)

theorem emit_within (a : Formula) {m n d} (le : m ≤ n) (e : Env) (h : depth a ≤ d) :
    (emit m e a).within d n := by
  induction a generalizing e d with
  | literal | lt => trivial
  | read i => rw [emit]; split <;> trivial
  | both _ a b ia ib =>
    rw [depth] at h
    rw [emit,Tree.within]
    exact ⟨by omega,ia _ (by omega),ib _ (by omega)⟩
  | fold _ _ k a ih =>
    rw [depth] at h
    rw [emit,Tree.within]
    exact ⟨by omega,Nat.le_trans (Nat.min_le_left ..) le,fun i _ => ih _ (by omega)⟩

/-- Arithmetic work for a gate in the generator is bounded by a polynomial,
including every intermediate value via Term.limit. Nested loop counters are below n. -/
theorem gate_arithmetic (t : Term) :
    ∃ b, Poly b ∧ ∀ n e, Term.Fits e n → t.eval e ≤ b n :=
  ⟨_,Term.limit_poly Poly.size t,fun _ _ h => Term.bounded h t⟩

/-- A sufficient, fixed-syntax uniformity certificate. The program may ignore
a suffix of the input, with the prefix length computed by an arithmetic term. -/
def UniformAC (f : Language) : Prop :=
  ∃ (a : Formula) (K : Nat → Nat), Parallel a ∧ Length K ∧ (∀ n, K n ≤ n) ∧
    ∀ n x, a.eval (window (K n) x) (Program.initialEnv (K n)) = true ↔ f n x

theorem realize {f} (h : UniformAC f) :
    ∃ (d : Nat) (C : Nat → Tree), (∀ n, (C n).within d n) ∧
      Poly (fun n => (C n).gates) ∧ (∀ n x, (C n).eval x = true ↔ f n x) := by
  obtain ⟨a,K,pa,_,le,ok⟩ := h
  let C := fun n => emit (K n) (Program.initialEnv (K n)) a
  have sh (n) : (C n).within (depth a) n := emit_within a (le n) _ (Nat.le_refl _)
  refine ⟨depth a,C,sh,?_,?_⟩
  · refine ⟨2 * depth a,fun n => Nat.le_trans (Tree.polynomial _ (sh n)) ?_⟩
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    rw [Nat.pow_two,Nat.mul_add]
    omega
  · intro n x
    unfold C
    rw [emit_eval pa]
    exact ok n x

theorem window_comp {m l n : Nat} (h : m ≤ l) (x : Tape n) :
    window m (window l x) = window m x := by
  funext i
  have hi := Nat.lt_of_lt_of_le i.isLt h
  simp only [window,bits,dif_pos hi]

theorem compose_length {K U : Nat → Nat} (h : Length K) (v : Length U) :
    Length (fun n => K (U n)) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := (Well.regs v state guess).eval t
  exact ⟨s,fun e => (hs e).trans (ht _)⟩

/-- VI, Theorem 4.5(3) for the explicit arithmetic descriptions. -/
theorem prefix_closed {K f} (hk : Length K) (le : ∀ n, K n ≤ n)
    (h : UniformAC f) : UniformAC (changed K f) := by
  obtain ⟨a,U,p,u,v,c⟩ := h
  refine ⟨a,_,p,compose_length u hk,fun n => Nat.le_trans (v _) (le n),?_⟩
  intro n x
  rw [← window_comp (v (K n)) x]
  exact c _ _

theorem by_test {f} {a : Formula} (pa : Parallel a)
    (ok : ∀ n (x : Tape n), a.eval x (Program.initialEnv n) = true ↔ f n x) :
    L f ∧ UniformAC f := by
  refine ⟨⟨Program.test a,rfl,Verifier.realizes ok⟩,a,id,pa,len,fun _ => Nat.le_refl _,?_⟩
  intro n x
  rw [show id n = n from rfl,window_eq]
  exact ok n x

#print axioms realize
#print axioms prefix_closed
end FirstBatch.Circuits
