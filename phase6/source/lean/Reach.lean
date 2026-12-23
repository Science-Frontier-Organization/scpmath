import Std

/- General least Horn closure.  No finiteness assumption is needed. -/
namespace Phase6B

inductive Gen {V : Type} (e : V → V → V → Prop) (s : V) : V → Prop where
  | root : Gen e s s
  | fire {i j k} : Gen e s i → Gen e s j → e i j k → Gen e s k

namespace Clone
variable {V D : Type}

inductive Big (V D : Type) where
  | atom : V → Big V D
  | left : V → D → Big V D
  | right : V → D → Big V D
  | out : V → D → Big V D
  | pad : Nat → Big V D

open Big
variable (y : V → V → V → D → D → D → Prop) (s : V)

def base (i j k : V) : Prop := ∃ p q r, y i j k p q r

inductive Edge : Big V D → Big V D → Big V D → Prop where
  | copyL (i p) : Edge (.atom i) (.atom i) (.left i p)
  | copyR (i p) : Edge (.atom i) (.atom i) (.right i p)
  | back (i p) : Edge (.out i p) (.out i p) (.atom i)
  | free {i j k p q r} : y i j k p q r → Edge (.left i p) (.right j q) (.out k r)

def inv : Big V D → Prop
  | .atom i | .left i _ | .right i _ | .out i _ => Gen (base y) s i
  | .pad _ => False

theorem lift_gen {i} (h : Gen (base y) s i) : Gen (Edge y) (.atom s) (.atom i) := by
  induction h with
  | root => exact .root
  | @fire i j k _ _ hij hi hj =>
    obtain ⟨p,q,r,he⟩ := hij
    have hp := Gen.fire hi hi (Edge.copyL i p)
    have hq := Gen.fire hj hj (Edge.copyR j q)
    have hr := Gen.fire hp hq (Edge.free he)
    exact .fire hr hr (.back k r)

theorem lower_gen {v} (h : Gen (Edge y) (.atom s) v) : inv y s v := by
  induction h with
  | root => exact Gen.root
  | fire _ _ e hi hj =>
    cases e with
    | copyL | copyR | back => exact hi
    | @free i j k p q r hy =>
      exact Gen.fire hi hj (show base y i j k from ⟨p,q,r,hy⟩)

theorem self_embedding (i : V) :
    Gen (Edge y) (.atom s) (.atom i) ↔ Gen (base y) s i :=
  ⟨lower_gen y s, lift_gen y s⟩

theorem pad_impossible (i : Nat) : ¬ Gen (Edge y) (.atom s) (.pad i) :=
  fun h => lower_gen y s h
end Clone

/- P1.  Fixed Horn rules can be cyclic.  The input nodes need not be distinct
   here.  The physical free positions include an input index, so are distinct. -/
namespace Pack
variable {V I P R : Type}
inductive Big (V I P R : Type) where
  | src : Big V I P R
  | l : P → Big V I P R
  | r : P → Big V I P R
  | slot : I → R → Big V I P R
  | node : V → Big V I P R
  | dst : Big V I P R
  | pad : Nat → Big V I P R

variable (g : V → V → V → Prop) (iota : I → V) (y : I → P → P → R → Prop) (o : V)

inductive Base : V → Prop where
  | input {i p q r} : y i p q r → Base (iota i)
  | step {i j k} : Base i → Base j → g i j k → Base k

inductive E : Big V I P R → Big V I P R → Big V I P R → Prop where
  | startL (p) : E .src .src (.l p)
  | startR (q) : E .src .src (.r q)
  | free {i p q r} : y i p q r → E (.l p) (.r q) (.slot i r)
  | load (i r) : E (.slot i r) (.slot i r) (.node (iota i))
  | gate {i j k} : g i j k → E (.node i) (.node j) (.node k)
  | accept : E (.node o) (.node o) .dst

def inv : Big V I P R → Prop
  | .src | .l _ | .r _ => True
  | .slot i r => ∃ p q, y i p q r
  | .node i => Base g iota y i
  | .dst => Base g iota y o
  | .pad _ => False

theorem lower {v} (h : Gen (E g iota y o) .src v) : inv g iota y o v := by
  induction h with
  | root => trivial
  | fire _ _ e ha hb =>
    cases e with
    | startL | startR => trivial
    | @free i p q r hy => exact ⟨p,q,hy⟩
    | load i r =>
      change ∃ p q, y i p q r at ha
      obtain ⟨_,_,he⟩ := ha
      exact Base.input he
    | gate he => exact Base.step ha hb he
    | accept => exact ha

theorem upper {v} (h : Base g iota y v) : Gen (E g iota y o) .src (.node v) := by
  induction h with
  | @input i p q r hy =>
    have hl : Gen (E g iota y o) .src (.l p) := .fire .root .root (.startL p)
    have hr : Gen (E g iota y o) .src (.r q) := .fire .root .root (.startR q)
    have hs := Gen.fire hl hr (E.free hy)
    exact .fire hs hs (.load i r)
  | step _ _ he ha hb => exact .fire ha hb (.gate he)

theorem pack_correct :
    Gen (E g iota y o) .src .dst ↔ Base g iota y o := by
  constructor
  · exact lower g iota y o
  · intro h
    have a := upper g iota y o h
    exact .fire a a .accept
end Pack

#print axioms Clone.self_embedding
#print axioms Clone.pad_impossible
#print axioms Pack.pack_correct
end Phase6B
