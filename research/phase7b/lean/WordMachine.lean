import Schedule

/- A fixed word machine. Each round chooses one bounded word, evaluates
   a fixed guard, and jumps to a computed state. All intermediate configurations
   are explicit. The program contains no per-length function argument. -/
namespace Phase7B

theorem System.first {n : Nat} {S : Type} (A : System n S) (x : Tape n) (q : S) (t) :
    A.Run x q t ↔
      (A.final q ∧ t=[]) ∨
      (∃ b, A.internal q b ∧ A.Run x b t) ∨
      (∃ i, ∃ b, A.query q i (x i) b ∧ ∃ r, t=i::r ∧ A.Run x b r) := by
  constructor
  · intro r
    cases r with
    | done h => exact .inl ⟨h,rfl⟩
    | silent h v => exact .inr (.inl ⟨_,h,v⟩)
    | probe h v => exact .inr (.inr ⟨_,_,h,_,rfl,v⟩)
  · rintro (⟨e,rfl⟩ | ⟨b,h,v⟩ | ⟨i,b,h,r,rfl,v⟩)
    · exact .done e
    · exact .silent h v
    · exact .probe h v

namespace Uniform

structure Program where
  power : Nat
  guesses : Nat
  guard : Formula
  yes : Term
  no : Term

namespace Program
variable (P : Program) (n : Nat)

def cap := (n+2)^(P.power+2)
def branching := (n+2)^P.guesses
theorem room : 2 < P.cap n := by
  have h := Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) (P.power+2)
  have e : 2^2 ≤ 2^(P.power+2) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.le_trans e h)

abbrev Q := Fin (P.cap n)
abbrev V := Fin (P.branching n)
def start : P.Q n := ⟨0,Nat.lt_trans (by decide) (P.room n)⟩
def yesState : P.Q n := ⟨1,Nat.lt_trans (by decide) (P.room n)⟩
def noState : P.Q n := ⟨2,P.room n⟩
def active (q : P.Q n) := q.val≠1 ∧ q.val≠2

def env (q : P.Q n) (v : P.V n) : Env := ⟨n,q.val,v.val,fun _ => 0⟩
abbrev C := compile P.guard
def code (q : P.Q n) (v : P.V n) := P.C.emit n (P.env n q v)
def next (q : P.Q n) (v : P.V n) (b : Bool) : P.Q n :=
  let d := (if b then P.yes else P.no).eval (P.env n q v)
  if h : d < P.cap n then ⟨d,h⟩ else P.noState n

abbrev PC := Fin (P.C.bound n+1)
abbrev Inner := P.Q n × P.V n × P.PC n × P.C.Ctrl
abbrev State := Sum (P.Q n) (P.Inner n)

def pc0 : P.PC n := ⟨0,Nat.succ_pos _⟩
def inc (j : P.PC n) : P.PC n :=
  ⟨min (j.val+1) (P.C.bound n),Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

def silent (s t : P.State n) : Prop :=
  match s with
  | .inl q => P.active n q ∧ ∃ v : P.V n, t=.inr (q,v,P.pc0 n,P.C.init)
  | .inr (q,v,j,a) =>
    match (P.code n q v)[j.val]? with
    | none => t=.inl (P.next n q v (P.C.out a))
    | some (.localOp f) => t=.inr (q,v,P.inc n j,f a)
    | some (.query _ _) => False

def probe (s : P.State n) (i : Fin n) (b : Bool) (t : P.State n) : Prop :=
  match s with
  | .inl _ => False
  | .inr (q,v,j,a) =>
    match (P.code n q v)[j.val]? with
    | some (.query k f) => i=k ∧ t=.inr (q,v,P.inc n j,f b a)
    | _ => False

def system : System n (P.State n) where
  initial := .inl (P.start n)
  final := fun s => s=.inl (P.yesState n)
  internal := P.silent n
  query := P.probe n

def inners : List (P.Inner n) :=
  pairs (List.finRange _) (pairs (List.finRange _) (pairs (List.finRange _) P.C.pool))
def states : List (P.State n) :=
  (List.finRange _).map Sum.inl ++ (P.inners n).map Sum.inr

theorem states_length : (P.states n).length =
    P.cap n + P.cap n * (P.branching n * ((P.C.bound n + 1)*P.C.pool.length)) := by
  simp only [states,inners,List.length_append,List.length_map,pairs_len,List.length_finRange]

theorem allStates (s : P.State n) : s ∈ P.states n := by
  apply List.mem_append.mpr
  cases s with
  | inl a => exact .inl (List.mem_map.mpr ⟨a,fins_full a,rfl⟩)
  | inr b =>
    have f : ∀ t, t ∈ P.inners n :=
      pairs_full fins_full (pairs_full fins_full (pairs_full fins_full P.C.full))
    exact .inr (List.mem_map.mpr ⟨b,f _,rfl⟩)

theorem poly : Poly (fun n => (P.states n).length) := by
  let a := Poly.pow (P.power+2)
  let b := Poly.pow P.guesses
  let c := (P.C.small.add (Poly.konst 1)).mul (Poly.konst P.C.pool.length)
  exact (a.add (a.mul (b.mul c))).mono (fun m => Nat.le_of_eq (P.states_length m))

def family : Family where
  State := P.State
  system := P.system
  states := P.states
  complete := P.allStates
  small := P.poly

def language := P.family.language

theorem env_bound (q : P.Q n) (v : P.V n) :
    Term.Fits (P.env n q v) (n+P.cap n+P.branching n) :=
  ⟨Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..),
    Nat.le_trans (Nat.le_of_lt q.isLt)
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)),
    Nat.le_trans (Nat.le_of_lt v.isLt) (Nat.le_add_left ..),fun _ => Nat.zero_le _⟩

theorem numbers (a : Term) :
    ∃ f : Nat → Nat, Poly f ∧ ∀ n (q : P.Q n) (v : P.V n), a.eval (P.env n q v) ≤ f n :=
  ⟨_,Term.limit_poly ((Poly.size.add (Poly.pow (P.power+2))).add (Poly.pow P.guesses)) a,
    fun m q v => Term.bounded (P.env_bound m q v) a⟩

#print axioms states_length
#print axioms poly
#print axioms numbers
end Program
end Uniform
end Phase7B
