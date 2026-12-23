import SourceTrace

/- One address and two targets. A silent move submits the invalid address n.
   Bounds are checked along the whole finite computation. -/
namespace Phase7B.Probe
open Uniform

structure Action where
  atBit : Nat
  send : Bool → Nat

abbrev Task := Env → Nat → Action

def Action.map (h : Nat → Nat) (a : Action) : Action := ⟨a.atBit,fun b => h (a.send b)⟩
def Action.to {n : Nat} (x : Tape n) (a : Action) := a.send (bits x a.atBit)
def skip (n r : Nat) : Action := ⟨n,fun _ => r⟩
def finish (b : Bool) : Nat := if b then 1 else 2
abbrev live (r : Nat) := r≠1 ∧ r≠2
def answer (r : Nat) : Bool := decide (r=1)

theorem halt (b : Bool) : ¬live (finish b) := by cases b <;> simp [finish,live]
theorem output (b : Bool) : answer (finish b)=b := by cases b <;> rfl
theorem init_live : live 0 := ⟨by decide,by decide⟩
theorem later {r : Nat} (h : 3≤r) : live r := ⟨by omega,by omega⟩
theorem short (b : Bool) : finish b≤2 := by cases b <;> decide

variable {n : Nat}

inductive Path (x : Tape n) (f : Nat → Action) (L : Nat) :
    Nat → Nat → List (Fin n) → Prop
  | stop {r} : r≤L → Path x f L r r []
  | go {r s t} : r≤L → live r → Path x f L ((f r).to x) s t →
      Path x f L r s (ask n (f r).atBit ++ t)

namespace Path
variable {x : Tape n} {f g : Nat → Action} {L R a b c : Nat} {t u : List (Fin n)}

theorem last_le (p : Path x f L a b t) : b≤L := by
  induction p <;> assumption

theorem link (h : Path x f L a b t) (k : Path x f L b c u) :
    Path x f L a c (t++u) := by
  induction h with
  | stop => exact k
  | go le ok _ ih =>
    rw [List.append_assoc]
    exact .go le ok (ih k)

theorem jump (le : a≤L) (ok : live a) (e : f a=skip n b) (h : Path x f L b c t) :
    Path x f L a c t := by
  have step := Path.go (x:=x) (f:=f) (s:=c) (t:=t) le ok (by rw [e]; exact h)
  rw [e] at step
  simpa only [skip,no_ask,List.nil_append] using step

theorem lift (h : Path x f L a b t) (enc : Nat → Nat)
    (bound : ∀ r, r≤L → enc r≤R)
    (step : ∀ r, r≤L → live r → live (enc r) ∧ g (enc r) = (f r).map enc) :
    Path x g R (enc a) (enc b) t := by
  induction h with
  | stop le => exact .stop (bound _ le)
  | @go r s t le ok _ ih =>
    have k := step r le ok
    have p := Path.go (x:=x) (f:=g) (s:=enc s) (t:=t) (bound _ le) k.1 (by rw [k.2]; exact ih)
    rw [k.2] at p
    exact p

end Path

def Correct (f : Formula) (U : Task) (B : Nat → Nat) :=
  ∀ {n} (x : Tape n) (e : Env), e.length=n →
    Path x (U e) (B n) 0 (finish (f.eval x e)) (f.queries n e)

theorem atomic (f : Formula) (U : Task)
    (h : ∀ {n} (x : Tape n) (e : Env), e.length=n →
      (U e 0).to x = finish (f.eval x e) ∧ ask n (U e 0).atBit = f.queries n e) :
    Correct f U (fun _ => 2) := by
  intro m x e he
  obtain ⟨a,b⟩ := h x e he
  have p := Path.go (x:=x) (f:=U e) (s:=finish (f.eval x e)) (t:=[])
    (by decide : 0≤2) init_live (by rw [a]; exact .stop (short _))
  rwa [b,List.append_nil] at p

#print axioms Path.lift
end Phase7B.Probe
