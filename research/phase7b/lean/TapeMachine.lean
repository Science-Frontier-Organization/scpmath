import Configurations

/- A fixed finite transition table. Two binary writable tracks (work and
   address) share the head. A third, read-only track contains the binary length.
   The input bit is available only via an explicit probe rule. -/
namespace Phase7B.TapeMachine
open Phase6B.Seeds Phase6B.Semantic Phase6B.Segments Phase6B.Shift
open Phase6B.Eight

inductive Motion where
  | left | stay | right

structure View where
  work : Bool
  address : Bool
  lengthBit : Bool
  left : Bool
  right : Bool

structure Rule (c : Nat) where
  source : Fin (c+1)
  see : View
  answer : Option Bool
  dest : Fin (c+1)
  writeWork : Bool
  writeAddress : Bool
  move : Motion

structure Machine where
  controls : Nat
  multiplier : Nat
  rules : List (Rule controls)
  accepting : List (Fin (controls+1))

def span (a n : Nat) := (a+1)*(Nat.log2 (n+2)+1)

theorem span_pos (a n : Nat) : 0 < span a n :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem address_room (a n : Nat) : n < 2^(span a n) := by
  have le : Nat.log2 (n+2)+1 ≤ span a n :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h := (Nat.log2_lt (n:=n+2) (k:=span a n) (by omega)).mp le
  omega

theorem span_poly (a : Nat) : Poly (span a) := by
  apply (Poly.mul (Poly.konst (a+1)) (Poly.add (Poly.pow 1) (Poly.konst 1))).mono
  intro n
  apply Nat.mul_le_mul_left
  rw [Nat.pow_one]
  exact Nat.add_le_add_right (Nat.log2_le_self _) _

theorem bit_poly (a : Nat) : Poly (fun n => 2^(span a n)) := by
  refine ⟨2*(a+1),fun n => ?_⟩
  change 2^(span a n) ≤ _
  unfold span
  rw [Nat.mul_comm (a+1),Nat.pow_mul,Nat.pow_mul,Nat.pow_succ 2 (Nat.log2 (n+2)),Nat.pow_two]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.log2_self_le (by omega)) (by omega)) _

variable {w : Nat}
def headStep (i : Fin w) (d : Motion) : Fin w :=
  match d with
  | .stay => i
  | .left => ⟨i.val-1,by omega⟩
  | .right => ⟨min (i.val+1) (w-1),by omega⟩

def write (u : Bits w) (i : Fin w) (b : Bool) : Bits w := fun j => if j=i then b else u j
def addressOf (u : Bits w) :=
  (List.finRange w).foldr (fun i z => (u i).toNat+2*z) 0

namespace Machine
variable (A : Machine) (n : Nat)
abbrev W := span A.multiplier n
abbrev Config := Fin (A.controls+1) × Fin (A.W n) × Bits (A.W n) × Bits (A.W n)
def start : A.Config n :=
  (⟨0,Nat.succ_pos _⟩,⟨0,span_pos _ _⟩,fun _ => false,fun _ => false)
def view (q : A.Config n) : View :=
  let i := q.2.1
  ⟨q.2.2.1 i,q.2.2.2 i,n.testBit i.val,decide (i.val=0),decide (i.val+1=A.W n)⟩
def accepts (q : A.Config n) := q.1 ∈ A.accepting
def applyRule (q : A.Config n) (r : Rule A.controls) : A.Config n :=
  let i := q.2.1
  (r.dest,headStep i r.move,write q.2.2.1 i r.writeWork,write q.2.2.2 i r.writeAddress)
def goes (q : A.Config n) (ans : Option Bool) (v : A.Config n) :=
  ¬ A.accepts n q ∧ ∃ r∈A.rules,
    r.source=q.1 ∧ r.see=A.view n q ∧ r.answer=ans ∧ A.applyRule n q r=v

def system : System n (A.Config n) where
  initial := A.start n
  final := A.accepts n
  internal := fun q v => A.goes n q none v ∨
    (n ≤ addressOf q.2.2.2 ∧ A.goes n q (some false) v)
  query := fun q i b v => addressOf q.2.2.2=i.val ∧ A.goes n q (some b) v

def pool : List (A.Config n) :=
  pairs (List.finRange _) (pairs (List.finRange _) (pairs (allBits _) (allBits _)))

theorem complete : ∀ q, q∈A.pool n :=
  pairs_full fins_full (pairs_full fins_full (pairs_full bit_mem bit_mem))

theorem config_count :
    (A.pool n).length=(A.controls+1)*(A.W n*(2^(A.W n)*2^(A.W n))) := by
  simp only [pool,pairs_len,List.length_finRange,bit_len]

theorem small : Poly (fun n => (A.pool n).length) := by
  let b := bit_poly A.multiplier
  apply ((Poly.konst (A.controls+1)).mul ((span_poly A.multiplier).mul (b.mul b))).mono
  intro m
  exact Nat.le_of_eq (A.config_count m)

def family : Family where
  State := A.Config
  system := A.system
  states := A.pool
  complete := A.complete
  small := A.small

theorem compile :
    let M := A.system n
    (liftPool (A.pool n)).length=(A.controls+1)*(A.W n*(2^(A.W n)*2^(A.W n)))+1 ∧
    (∀ q, q∈liftPool (A.pool n)) ∧
    (∀ x t, M.Run x M.initial t ↔ Reads M.graph x M.graph.start t M.graph.finish) ∧
    ∀ x, M.Accepts x ↔ ∃ s, Walk M.graph x M.graph.start s M.graph.finish := by
  exact ⟨(pool_len _).trans (congrArg Nat.succ (A.config_count n)),
    pool_mem (A.complete n),fun x t => System.trace_iff _ x _ t,System.accepted_iff _⟩

end Machine

def Class (k : Nat → Nat) : ClassOf := fun f =>
  ∃ A : Machine, A.family.language=f ∧ A.family.Limited k

theorem separation (k : Nat → Nat) (h : ∃ N, ∀ n, N≤n → k n≤quota n) :
    ¬ Class k hard := by
  rintro ⟨A,e,b⟩
  exact A.family.excludes k b h e

#print axioms Machine.compile
#print axioms separation
end Phase7B.TapeMachine
