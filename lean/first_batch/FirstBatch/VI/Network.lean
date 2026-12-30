import FirstBatch.VI.Keys
import FirstBatch.I.Generator

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section


/-! Direct connections for arbitrary constant-depth layered circuits.
A slot may be used at many different ports of many gates. Missing slots
and children after the last layer denote a common zero. Levels can copy an
input or an earlier output by a unary identity gate. -/

namespace Network
open Circuits

inductive Query
  | field (q : Circuits.Field)
  | source

structure Net where
  inputs : ℕ
  slots : ℕ
  get : Query → ℕ → ℕ → ℕ → ℕ

namespace Net
variable {n m : ℕ}

/-- The truth table of a binary gate allows, in particular, projections
and negation. Kinds 4,5,6 have arbitrary fan-in up to the width cap. -/
def fire (N : Net) (x : Tape n) (k p : ℕ) (next : ℕ → Bool) : Bool :=
  let field := fun q => N.get (.field q) k p 0
  let wire := fun i => next (N.get .source k p i)
  let arity := min (field .arity) N.slots
  if p < N.slots then
    match field .kind with
    | 1 => decide (field (.value false false) = 1)
    | 2 => if field .wire < N.inputs then bits x (field .wire) else false
    | 3 => decide (field (.value (wire 0) (wire 1)) = 1)
    | 4 => foldBits Bool.xor false wire arity
    | 5 => foldBits and true wire arity
    | 6 => foldBits or false wire arity
    | _ => false
  else false

def eval (N : Net) (x : Tape n) : ℕ → ℕ → ℕ → Bool
  | 0, k, p => N.fire x k p (fun _ => false)
  | d+1, k, p => N.fire x k p (N.eval x d (k+1))

theorem fire_prefix (N : Net) (x : Tape n) (le : N.inputs ≤ m) (k p u) :
    N.fire (window m x) k p u = N.fire x k p u := by
  have b (i : ℕ) : (if i < N.inputs then bits (window m x) i else false) =
      (if i < N.inputs then bits x i else false) := by
    by_cases e : i < N.inputs
    · rw [if_pos e,if_pos e,bits,dif_pos (e.trans_le le)]
      rfl
    · simp [e]
  simp only [fire,b]

theorem eval_prefix (N : Net) (x : Tape n) (le : N.inputs ≤ m) (d k : ℕ) :
    N.eval (window m x) d k = N.eval x d k := by
  induction d generalizing k with
  | zero => funext p; rw [eval,eval,fire_prefix _ _ le]
  | succ d ih => funext p; rw [eval,eval,ih,fire_prefix _ _ le]

end Net

structure Generated (C : ℕ → Net) : Prop where
  inputs : LogMap (fun n => (C n).inputs)
  slots : LogMap (fun n => (C n).slots)
  direct : ∀ q, Keys.Direct (fun n => (C n).get q)
  fit : ∀ n, (C n).inputs ≤ n

/-- Allocating every slot at every depth, including unused ones, and
two extra ports per gate still yields a polynomial size bound. -/
theorem Generated.size {C} (h : Generated C) (d : ℕ) :
    Poly (fun n => (d+1)*(C n).slots) ∧
    Poly (fun n => ((d+1)*(C n).slots)*((C n).slots+2)) :=
  let g := (Poly.konst (d+1)).mul h.slots.poly
  ⟨g,g.mul (h.slots.poly.add (Poly.konst 2))⟩

def UniformAC (f : Language) :=
  ∃ d C, Generated C ∧ ∀ n x, (C n).eval x d 0 0 = true ↔ f n x

theorem Generated.prefix {C} (h : Generated C) {K} (u : LogMap K) (le : ∀ n, K n ≤ n) :
    Generated (fun n => C (K n)) :=
  ⟨h.inputs.comp u,h.slots.comp u,fun q => (h.direct q).prefix u,
   fun n => (h.fit (K n)).trans (le n)⟩

/-- Theorem 4.5(3) for arbitrary logspace direct connections.
Every gate and port of the length-K(n) DAG is reused unchanged. -/
theorem theorem45_three {K f} (u : LogMap K) (le : ∀ n, K n ≤ n)
    (w : UniformAC f) : UniformAC (changed K f) := by
  obtain ⟨d,C,g,h⟩ := w
  refine ⟨d,_,g.prefix u le,fun n x => ?_⟩
  rw [← Net.eval_prefix _ _ (g.fit (K n))]
  exact h _ _

#print axioms theorem45_three
end Network
end
end FirstBatch.VI
